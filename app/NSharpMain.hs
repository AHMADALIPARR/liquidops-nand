-- SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
-- Licensing: see LICENSES/LicenseRef-Sovereign-Leviathan-SL-AGPL3-001.txt; preserve existing contributor notices.

-- | NAND# driver: parses, evaluates, lowers, and executes NAND# programs,
-- checking EVAL(e) = EXECUTE(LOWER(e)) on the Haskell ISA VM, plus the
-- FSL refinement checks against the same runs. Writes each lowered binary
-- to tests/nsharp/<name>.bin for the C VM differential check.
module Main (main) where

import Data.Array ((!))
import Data.ByteString (ByteString)
import qualified Data.ByteString as BS
import Data.Word (Word32)
import System.Directory (createDirectoryIfMissing)
import System.Exit (exitFailure, exitSuccess)

import qualified LiquidOps.FSL as FSL
import qualified LiquidOps.ISA as ISA
import LiquidOps.NANDSharp

-- ---------------------------------------------------------------------------
-- Test cases
-- ---------------------------------------------------------------------------

data Expect = ExpectOk | ExpectTrap | ExpectError

data Case = Case
  { caseName :: String
  , caseSrc :: String
  , caseExpect :: Expect
  }

okCases :: [Case]
okCases =
  [ Case "nand-scalar" "let a = 1\nlet b = 0\nemit a nand b\n" ExpectOk
  , Case "not-and-or"
      "emit not 0\nemit and 1 1\nemit and 1 0\nemit or 0 0\nemit or 0 1\n"
      ExpectOk
  , Case "xor-mux"
      "emit xor 1 0\nemit xor 1 1\nemit mux 1 0 1\nemit mux 0 0 1\n"
      ExpectOk
  , Case "array-nand"
      "let xs = [1, 0, 1]\nlet ys = [1, 1, 0]\nemit xs nand ys\n"
      ExpectOk
  , Case "broadcast"
      "let xs = [1, 0]\nemit xs nand 1\n"
      ExpectOk
  , Case "reshape"
      "let xs = [1, 0, 1, 0]\nemit reshape xs (2, 2)\n"
      ExpectOk
  , Case "transpose"
      "let m = [1, 0, 1, 0]\nemit transpose reshape m (2, 2)\n"
      ExpectOk
  , Case "reduce"
      "emit reduce nand [1, 1, 1]\nemit reduce nand [1, 0, 1]\n"
      ExpectOk
  , Case "assert-pass" "assert 1\nemit 1\n" ExpectOk
  , Case "assert-array-pass" "assert [1, 1]\nemit 0\n" ExpectOk
  , Case "nested-and"
      "let a = [1, 0]\nlet b = [0, 1]\nemit and a b\n"
      ExpectOk
  , Case "precedence" "emit not 1 nand 1\n" ExpectOk
  , Case "reduce-reuse"
      "let xs = [1, 0, 1]\nemit reduce nand xs\nemit xs\n"
      ExpectOk
  , Case "paren-array" "emit ([1, 0] nand [0, 1])\n" ExpectOk
  , Case "assert-fail" "assert 0\nemit 1\n" ExpectTrap
  , Case "assert-array-fail" "assert [1, 0]\nemit 1\n" ExpectTrap
  ]

errorCases :: [Case]
errorCases =
  [ Case "err-int-literal" "emit 42\n" ExpectError
  , Case "err-shape-mismatch" "emit [1, 0] nand [1]\n" ExpectError
  , Case "err-reshape-count" "emit reshape [1, 0] (3)\n" ExpectError
  , Case "err-transpose-scalar" "emit transpose 1\n" ExpectError
  , Case "err-unbound" "emit unknown\n" ExpectError
  , Case "err-mux-selector" "emit mux [1] 0 1\n" ExpectError
  , Case "err-register-pressure"
      (unlines (["let a" ++ show i ++ " = 1" | i <- [0 .. 15 :: Int]] ++ ["emit a0"]))
      ExpectError
  , Case "err-and-arity" "emit and 1\n" ExpectError
  ]

-- ---------------------------------------------------------------------------
-- Evaluation of a whole program (expected outputs)
-- ---------------------------------------------------------------------------

flatOf :: NValue -> [Bool]
flatOf (VBool b) = [b]
flatOf (VArr bs _) = bs

evalProgram :: Program -> Either String [NValue]
evalProgram items = go [] items []
  where
    go _ [] outs = Right (reverse outs)
    go env (LetDef name e : rest) outs = do
      v <- evalExpr env e
      go ((name, v) : env) rest outs
    go env (Emit e : rest) outs = do
      v <- evalExpr env e
      go env rest (v : outs)
    go env (Assert e : rest) outs = do
      v <- evalExpr env e
      if and (flatOf v)
        then go env rest outs
        else Left ("assert failed in evaluation: " ++ show v)

-- ---------------------------------------------------------------------------
-- Running one case
-- ---------------------------------------------------------------------------

runCase :: Case -> IO (Bool, String)
runCase c = case caseExpect c of
  ExpectError -> case parseProgram (caseSrc c) of
    Left _ -> pure (True, "parse rejected as expected")
    Right prog -> case lowerProgram prog of
      Left _ -> pure (True, "lowering rejected as expected")
      Right _ -> case evalProgram prog of
        Left _ -> pure (True, "evaluation rejected as expected")
        Right _ -> pure (False, "expected rejection, but program was accepted")
  ExpectTrap -> case parseProgram (caseSrc c) of
    Left e -> pure (False, "parse failed: " ++ e)
    Right prog -> case lowerProgram prog of
      Left e -> pure (False, "lower failed: " ++ e)
      Right lowered -> do
        writeBinary c lowered
        let (m, _) = ISA.runBounded 10000 (ISA.loadProgram (map ISA.encode (lowInstrs lowered)))
        if ISA.trapOf m
          then do
            writeFile ("tests/nsharp/" ++ caseName c ++ ".expected") "trap=1\n"
            pure (True, "trapped as expected, " ++ show (length (lowInstrs lowered)) ++ " instrs")
          else pure (False, "expected a trap, ran to halt=" ++ show (ISA.haltedOf m))
  ExpectOk -> case parseProgram (caseSrc c) of
    Left e -> pure (False, "parse failed: " ++ e)
    Right prog -> case evalProgram prog of
      Left e -> pure (False, "eval failed: " ++ e)
      Right expected -> case lowerProgram prog of
        Left e -> pure (False, "lower failed: " ++ e)
        Right lowered -> do
          writeBinary c lowered
          let (m, steps) = ISA.runBounded 10000 (ISA.loadProgram (map ISA.encode (lowInstrs lowered)))
          if ISA.trapOf m
            then pure (False, "VM trapped unexpectedly")
            else if not (ISA.haltedOf m)
              then pure (False, "VM did not halt within 10000 steps")
              else do
                let got = map (\(_, _, p) -> readPlaced m p) (lowOutputs lowered)
                writeExpected c m lowered
                if got == expected
                  then pure (True, show (length (lowInstrs lowered)) ++ " instrs, " ++ show steps ++ " steps, outputs match EVAL")
                  else pure (False, "EVAL/EXECUTE mismatch: expected " ++ show expected ++ ", got " ++ show got)

writeBinary :: Case -> Lowered -> IO ()
writeBinary c lowered = do
  createDirectoryIfMissing True "tests/nsharp"
  let bytes :: ByteString
      bytes = BS.pack (ISA.toBytesLE (map ISA.encode (lowInstrs lowered)))
  BS.writeFile ("tests/nsharp/" ++ caseName c ++ ".bin") bytes

-- | Write the expected final state for the C differential check: one
-- "rN=b" line per output register (bit 0 only; the other bits of a NAND
-- result are unspecified by the language semantics).
writeExpected :: Case -> ISA.Machine -> Lowered -> IO ()
writeExpected c m lowered = do
  let regs = concatMap (\(_, _, p) -> case p of PReg r -> [r]; PArr rs _ -> rs) (lowOutputs lowered)
      line r = "r" ++ show r ++ "=" ++ (if boolBit (ISA.regsOf m ! r) then "1" else "0") ++ "\n"
  writeFile ("tests/nsharp/" ++ caseName c ++ ".expected") (concatMap line regs)

-- ---------------------------------------------------------------------------
-- FSL checks
-- ---------------------------------------------------------------------------

type FslCheck = (String, Bool, String)

fslChecks :: IO [FslCheck]
fslChecks = do
  -- Invariants over every step of the array-nand run.
  let invCheck = case parseProgram "let xs = [1, 0, 1]\nlet ys = [1, 1, 0]\nemit xs nand ys\n" of
        Left e -> ("fsl-invariants", False, "parse failed: " ++ e)
        Right prog -> case lowerProgram prog of
          Left e -> ("fsl-invariants", False, "lower failed: " ++ e)
          Right lowered ->
            let m0 = ISA.loadProgram (map ISA.encode (lowInstrs lowered))
                (violations, steps) = walkInvariants m0 0
            in if null violations
                 then ("fsl-invariants", True, "r0_zero, pc_in_bounds, mem_wellformed hold over " ++ show steps ++ " steps")
                 else ("fsl-invariants", False, "violations: " ++ show violations)
  -- addr_add samples, including the wrap.
  let addrSamples :: [(Word32, Int, Word32)]
      addrSamples = [(0, 0, 0), (100, 15, 115), (65530, 10, 4), (65535, 15, 14)]
      addrCheck = ("fsl-addr-add", all (\(b, i, w) -> FSL.fslAddrAdd b i == Right w) addrSamples,
                   "wrap cases incl. (65530,10)->4 and (65535,15)->14")
      addrBad = ("fsl-addr-add-precondition", FSL.fslAddrAdd 0 16 /= Right 0,
                 "imm=16 rejected by the requires clause")
  -- linear_index samples.
  let linOk = FSL.linearIndex 1000 [2, 3] [1, 2] == Right 1005
           && FSL.linearIndex 1000 [4] [3] == Right 1003
      linBad = case FSL.linearIndex 1000 [2, 3] [2, 0] of
        Left _ -> True
        Right _ -> False
      linCheck = ("fsl-linear-index", linOk && linBad, "base+sum(idxs*stride), bounds enforced")
  -- Load/Store field checks.
  let fieldCheck = ("fsl-load-store-fields",
                    FSL.checkLoadFields 2 3 15 == Right ()
                      && FSL.checkStoreFields 2 3 15 == Right ()
                      && (case FSL.checkLoadFields 16 3 15 of Left _ -> True; Right _ -> False)
                      && (case FSL.checkLoadFields 2 3 16 of Left _ -> True; Right _ -> False),
                    "RegId and imm<16 enforced, valid fields accepted")
  -- The wrap-vs-trap divergence, detected exactly (OPEN obligation).
  let conflictCheck = ("fsl-wrap-vs-trap-conflict",
                       FSL.addrAddConflict 65530 10 == Just 4
                         && FSL.addrAddConflict 100 5 == Nothing
                         && FSL.addrAddConflict 0xFFFFFFFF 0 == Just 65535,
                       "divergence detected: FSL wraps (65530,10)->4, VM traps; OPEN, needs Ahmad's call")
  pure [invCheck, addrCheck, addrBad, linCheck, fieldCheck, conflictCheck]
  where
    walkInvariants :: ISA.Machine -> Int -> ([FSL.FslViolation], Int)
    walkInvariants m n
      | ISA.haltedOf m = (FSL.checkInvariants m, n)
      | n >= 10000 = (FSL.checkInvariants m, n)
      | otherwise =
          let v = FSL.checkInvariants m
          in if null v then walkInvariants (ISA.step m) (n + 1) else (v, n)

-- ---------------------------------------------------------------------------
-- Main
-- ---------------------------------------------------------------------------

main :: IO ()
main = do
  putStrLn "nand-sharp-run: NAND# EVAL = EXECUTE(LOWER) checks"
  results <- mapM runOne (okCases ++ errorCases)
  fsl <- fslChecks
  mapM_ (\(name, ok, msg) -> putStrLn ("  " ++ (if ok then "PASS " else "FAIL ") ++ name ++ ": " ++ msg)) fsl
  let total = length results + length fsl
      passed = length (filter fst results) + length (filter (\(_, ok, _) -> ok) fsl)
  putStrLn ("nand-sharp-run: " ++ show passed ++ "/" ++ show total ++ " passed")
  if passed == total then exitSuccess else exitFailure
  where
    runOne :: Case -> IO (Bool, String)
    runOne c = do
      (ok, msg) <- runCase c
      putStrLn ("  " ++ (if ok then "PASS " else "FAIL ") ++ caseName c ++ ": " ++ msg)
      pure (ok, caseName c)
