-- SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
-- Licensing: see LICENSES/LicenseRef-Sovereign-Leviathan-SL-AGPL3-001.txt; preserve existing contributor notices.

-- PHASE 11.D conformance driver for LiquidOps.Symbolic.
-- Prints PASS/FAIL per check, exits non-zero on any failure.
module Main (main) where

import Data.Word (Word16)
import qualified LiquidOps.ISA as ISA
import LiquidOps.Symbolic
import System.Exit (exitFailure, exitSuccess)

type Check = (String, Bool)

runChecks :: [Check] -> IO ()
runChecks cs = do
  mapM_ (\(n, ok) -> putStrLn ((if ok then "PASS " else "FAIL ") ++ n)) cs
  let bad = [n | (n, ok) <- cs, not ok]
  putStrLn ("checks: " ++ show (length cs - length bad) ++ "/"
            ++ show (length cs) ++ " passed")
  if null bad then exitSuccess else exitFailure

-- Assemble program text with the canonical assembler; crash on bad input
-- in this driver (the text is ours, so a failure is a driver bug).
asm :: String -> [Word16]
asm src = case ISA.assemble src of
  Right ws -> ws
  Left e -> error e

-- Run a program symbolically with r1/r2 as 32-bit symbolic inputs.
runSym2 :: String -> (SymMachine, Int)
runSym2 src =
  case symLoad [(1, varBits32 "r1"), (2, varBits32 "r2")] (asm src) of
    Right m -> symRunBounded 1000 m
    Left e -> error e

-- Per-bit property: final register bit i equals the spec expression
-- over the input bits r1_bi / r2_bi.
bitProp :: SymMachine -> Int -> Int -> (SBool -> SBool -> SBool) -> Verdict
bitProp m reg i spec =
  verifyProp (sEq (regBits m reg !! i)
    (spec (SVar ("r1_b" ++ show i)) (SVar ("r2_b" ++ show i))))

main :: IO ()
main = do
  let (andM, _) = runSym2 "nand r3, r1, r2\nnand r3, r3, r3\nhalt\n"
      (orM, _) = runSym2
        "nand r3, r1, r1\nnand r4, r2, r2\nnand r3, r3, r4\nhalt\n"
      (xorM, _) = runSym2
        "nand r3, r1, r1\nnand r4, r2, r2\nnand r5, r1, r4\nnand r5, r5, r5\nnand r6, r3, r2\nnand r6, r6, r6\nnand r7, r5, r5\nnand r8, r6, r6\nnand r7, r7, r8\nhalt\n"
      (nandM, _) = runSym2 "nand r3, r1, r2\nhalt\n"
      (goldM, _) = case symLoad [] (asm "ldi r1, 1\nldi r2, 1\nnand r3, r1, r2\nhalt\n") of
        Right m -> symRunBounded 1000 m
        Left e -> error e
      (jzM, _) = case symLoad [(1, varBits32 "r1"), (2, constBits32 4)] (asm "jz r1, r2\nhalt\n") of
        Right m -> symRunBounded 1000 m
        Left e -> error e
      (jmpM, _) = case symLoad [(1, varBits32 "r1")] (asm "jmp r1\nhalt\n") of
        Right m -> symRunBounded 1000 m
        Left e -> error e
      (storeSymM, _) = case symLoad [(1, constBits32 5), (2, varBits32 "r2")] (asm "store r1, r2, 10\nhalt\n") of
        Right m -> symRunBounded 1000 m
        Left e -> error e
      (lsM, _) = case symLoad [] (asm "ldi r1, 5\nstore r1, r0, 10\nload r2, r0, 10\nhalt\n") of
        Right m -> symRunBounded 1000 m
        Left e -> error e
      andBits = [bitProp andM 3 i (\a b -> SAnd a b) | i <- [0 .. 31]]
      orBits = [bitProp orM 3 i (\a b -> SOr a b) | i <- [0 .. 31]]
      xorBits = [bitProp xorM 7 i (\a b -> SNot (sEq a b)) | i <- [0 .. 31]]
      -- SNot (sEq a b) is XOR at the spec level: a /= b.
      checks =
        [ ("derived NOT == spec NOT (2 vars)",
            verifyProp (sEq (dNot (SVar "a")) (SNot (SVar "a"))) == Proved)
        , ("derived AND == spec AND",
            verifyProp (sEq (dAnd (SVar "a") (SVar "b")) (SAnd (SVar "a") (SVar "b"))) == Proved)
        , ("derived OR == spec OR",
            verifyProp (sEq (dOr (SVar "a") (SVar "b")) (SOr (SVar "a") (SVar "b"))) == Proved)
        , ("derived NOR == spec NOT-OR",
            verifyProp (sEq (dNor (SVar "a") (SVar "b")) (SNot (SOr (SVar "a") (SVar "b")))) == Proved)
        , ("derived XOR == spec XOR",
            verifyProp (sEq (dXor (SVar "a") (SVar "b"))
              (SOr (SAnd (SVar "a") (SNot (SVar "b")))
                   (SAnd (SNot (SVar "a")) (SVar "b")))) == Proved)
        , ("derived MUX == spec MUX",
            verifyProp (sEq (dMux (SVar "s") (SVar "a") (SVar "b"))
              (SOr (SAnd (SNot (SVar "s")) (SVar "a"))
                   (SAnd (SVar "s") (SVar "b")))) == Proved)
        , ("AND program: 32/32 bits proved, halted, no trap, no unresolved",
            all (== Proved) andBits && symHalted andM
            && not (symTrap andM) && symUnresolved andM == Nothing)
        , ("OR program: 32/32 bits proved",
            all (== Proved) orBits && symHalted orM)
        , ("XOR program: 32/32 bits proved",
            all (== Proved) xorBits && symHalted xorM)
        , ("single NAND is NOT AND: refuted with counterexample",
            case bitProp nandM 3 0 (\a b -> SAnd a b) of
              Refuted _ -> True
              _ -> False)
        , ("golden 02 symbolic: r3 == 0xFFFFFFFE concrete",
            bitsToWord32 (regBits goldM 3) == Just 0xFFFFFFFE)
        , ("LOAD/STORE symbolic: r2 == 5 concrete",
            bitsToWord32 (regBits lsM 2) == Just 5)
        , ("symbolic JZ condition: unresolved, not proved",
            symUnresolved jzM == Just "symbolic JZ condition"
            && not (symHalted jzM))
        , ("symbolic JMP target: unresolved",
            symUnresolved jmpM == Just "symbolic JMP target")
        , ("symbolic STORE address: unresolved",
            symUnresolved storeSymM == Just "symbolic STORE address")
        , ("TooLarge: 21-var property returns TooLarge, not a verdict",
            verifyProp (foldr1 SAnd [SVar ("v" ++ show i) | i <- [1 .. 21 :: Int]])
              == TooLarge 21)
        , ("encoding unchanged: decode/encode round-trip on ISA samples",
            all (\i -> ISA.decode (ISA.encode i) == i)
              [ ISA.Nand 3 1 2, ISA.Halt, ISA.Load 2 0 10
              , ISA.Store 1 0 10, ISA.Ldi 1 171, ISA.Jmp 2, ISA.Jz 1 2 ])
        , ("no P-machine ops: op 7..15 decode Invalid, assembler rejects add",
            all (\w -> case ISA.decode w of ISA.Invalid _ _ _ _ -> True; _ -> False)
              [0x7000, 0x8000, 0xF000]
            && case ISA.assemble "add r1, r2, r3" of Left _ -> True; Right _ -> False)
        ]
  runChecks checks
