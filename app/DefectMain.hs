-- SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
-- nand-defect-run: evidence for PH11D-ISA-001 and PH11D-GF-002.
--   1. Nand(x, Not(x)) = true, proved symbolically (exhaustive, 1 var)
--      and by ANF canonical form (no enumeration at all).
--   2. AddWords (historical, as written in NandDag.cs) computes a+b+1:
--      exhaustive 4-bit check against a+b+1, counterexample AddWords(0,0)=1.
--   3. Corrected AddWords with explicit carry-in: cin=0 gives a+b,
--      cin=1 on (a, ~b) gives a-b (Sub preserved) -- exhaustive 4-bit.
--   4. PH11D-ISA-001: same word, historical 3-bit decode vs current
--      4-bit decode -- the table shows they disagree.
--   5. Historical VM: the 9-NAND full-adder ROM from NandAlu.cs,
--      all 8 (a, b, cin) combinations, sum and carry checked.
--   6. ANF full-adder proof: sum and carry of one FullAdder equal the
--      arithmetic spec, by ANF canonical form (no enumeration).
--   7. SymPath: symbolic JZ splits into two paths with explicit path
--      conditions; symbolic JMP / STORE address stop Unresolved.
module Main (main) where

import Data.Array ((!), (//))
import Data.Bits (complement, testBit, (.&.))
import Data.List (sort)
import Data.Word (Word16)
import qualified LiquidOps.Anf as Anf
import qualified LiquidOps.ISA as ISA
import qualified LiquidOps.NandDag as ND
import qualified LiquidOps.Symbolic as Sym
import qualified LiquidOps.SymPath as SP
import System.Exit (exitFailure, exitSuccess)

--------------------------------------------------------------------------------
-- Check harness
--------------------------------------------------------------------------------

newtype Ctx = Ctx { failures :: Int }

ok :: Ctx -> Bool -> String -> IO Ctx
ok ctx True what = putStrLn ("[ok  ] " ++ what) >> return ctx
ok ctx False what = putStrLn ("[FAIL] " ++ what) >> return ctx { failures = failures ctx + 1 }

section :: String -> IO ()
section s = putStrLn ("--- " ++ s)

valueOf :: [Bool] -> Int
valueOf bs = sum [if b then 2 ^ (i :: Int) else 0 | (b, i) <- zip bs [0 ..]]

--------------------------------------------------------------------------------
-- 1. PH11D-GF-002: Nand(x, Not(x)) = true
--------------------------------------------------------------------------------

checkGf002 :: Ctx -> IO Ctx
checkGf002 ctx = do
  section "PH11D-GF-002: Nand(x, Not(x)) = true, not false"
  let x = Sym.SVar "x"
      nandNotSelf = Sym.SNand x (Sym.dNot x)
  ctx1 <- ok ctx (Sym.verifyProp (Sym.sEq nandNotSelf (Sym.SConst True)) == Sym.Proved)
    "symbolic (exhaustive, 1 var): Nand(x, Not(x)) = true"
  ctx2 <- ok ctx1 (Anf.verifyAnfEq nandNotSelf (Sym.SConst True))
    "ANF (no enumeration): Nand(x, Not(x)) = true"
  ctx3 <- ok ctx2 (Anf.verifyAnfEq (Sym.dAnd x (Sym.dNot x)) (Sym.SConst False))
    "ANF (no enumeration): And(x, Not(x)) = false (corrected seed)"
  return ctx3

--------------------------------------------------------------------------------
-- 2-3. AddWords: buggy (a+b+1) and corrected (explicit carry-in)
--------------------------------------------------------------------------------

-- Build a 4-bit AddWords DAG once; inputs 0..3 are a-bits, 4..7 b-bits.
-- (Input 0 doubles as AddWords' internal in0, exactly as in NandDag.cs,
-- where Input(0) is the same interned node as the first a-bit.)
buildAddWords :: ([Int], Int, ND.Dag)
buildAddWords =
  let (res, dag) = ND.runB build ND.emptyDag
  in (fst res, snd res, dag)
  where
    build = do
      a <- mapM ND.inputB [0, 1, 2, 3]
      b <- mapM ND.inputB [4, 5, 6, 7]
      ND.addWordsB a b

buildAddWordsCin :: ([Int], Int, ND.Dag)
buildAddWordsCin =
  let (res, dag) = ND.runB build ND.emptyDag
  in (fst res, snd res, dag)
  where
    build = do
      a <- mapM ND.inputB [0, 1, 2, 3]
      b <- mapM ND.inputB [4, 5, 6, 7]
      cinRef <- ND.inputB 8
      ND.addWordsCinB a b cinRef
    -- cinRef is Input 8; the env below binds it to the chosen carry-in.

evalAddWords :: ND.Dag -> [Int] -> Int -> Int -> Int -> (Int, Bool)
evalAddWords dag outs coutRef a b =
  let env i
        | i < 4 = testBit a i
        | i < 8 = testBit b (i - 4)
        | i == 8 = False -- unused by the buggy build; bound by caller when needed
        | otherwise = False
      outBits = [ND.evalDag dag env r | r <- outs]
      cout = ND.evalDag dag env coutRef
  in (valueOf outBits, cout)

evalAddWordsCin :: ND.Dag -> [Int] -> Int -> Int -> Int -> Bool -> (Int, Bool)
evalAddWordsCin dag outs coutRef a b cin0 =
  let env i
        | i < 4 = testBit a i
        | i < 8 = testBit b (i - 4)
        | i == 8 = cin0
        | otherwise = False
      outBits = [ND.evalDag dag env r | r <- outs]
      cout = ND.evalDag dag env coutRef
  in (valueOf outBits, cout)

checkAddWords :: Ctx -> IO Ctx
checkAddWords ctx = do
  section "AddWords 4-bit: buggy seed computes a+b+1"
  let (outs, coutRef, dag) = buildAddWords
      pairs = [(a, b) | a <- [0 .. 15], b <- [0 .. 15]]
      -- Buggy value must equal (a+b+1) mod 16 with the right carry-out.
      buggyOk (a, b) =
        let (v, c) = evalAddWords dag outs coutRef a b
            total = a + b + 1
        in v == total `mod` 16 && c == (total >= 16)
      badAsAdder (a, b) =
        let (v, c) = evalAddWords dag outs coutRef a b
        in v == (a + b) `mod` 16 && c == (a + b >= 16)
      nBuggy = length (filter buggyOk pairs)
      nAdder = length (filter badAsAdder pairs)
  ctx1 <- ok ctx (nBuggy == 256)
    ("buggy AddWords == a+b+1 on all 256 pairs (" ++ show nBuggy ++ "/256)")
  ctx2 <- ok ctx1 (nAdder == 0)
    ("buggy AddWords == a+b on 0/256 pairs (it is NOT an adder)")
  let (v00, c00) = evalAddWords dag outs coutRef 0 0
  putStrLn ("  counterexample: AddWords(0, 0) = " ++ show v00
    ++ " cout=" ++ show c00 ++ " (expected 0)")
  ctx3 <- ok ctx2 (v00 == 1 && not c00) "counterexample AddWords(0,0) = 1"
  section "Corrected AddWords (explicit carry-in)"
  let (outsC, coutC, dagC) = buildAddWordsCin
      corrOk (a, b) =
        let (v, c) = evalAddWordsCin dagC outsC coutC a b False
        in v == (a + b) `mod` 16 && c == (a + b >= 16)
      nCorr = length (filter corrOk pairs)
  ctx4 <- ok ctx3 (nCorr == 256)
    ("corrected AddWords(cin=0) == a+b on all 256 pairs (" ++ show nCorr ++ "/256)")
  let subOk (a, b) =
        let (v, c) = evalAddWordsCin dagC outsC coutC a (complement b .&. 0xF) True
        in v == (a - b) `mod` 16 && c == (a >= b)
      nSub = length (filter subOk pairs)
  ctx5 <- ok ctx4 (nSub == 256)
    ("corrected AddWords(a, ~b, cin=1) == a-b on all 256 pairs (" ++ show nSub ++ "/256)")
  return ctx5

--------------------------------------------------------------------------------
-- 4. PH11D-ISA-001: historical 3-bit vs current 4-bit decode
--------------------------------------------------------------------------------

checkIsa001 :: Ctx -> IO Ctx
checkIsa001 ctx = do
  section "PH11D-ISA-001: historical 3-bit vs current 4-bit decode"
  let probes :: [Word16]
      probes = [0x0000, 0x0020, 0x0800, 0x1000, 0x2000, 0x6000, 0xE000, 0xFFFF]
      -- Raw field extraction on each side: hist (op3, dst, a, b5),
      -- current (op4, dst, a, b4). The layouts differ, so the same
      -- word yields different fields -- and different instructions.
      histFields w = ( fromIntegral ((w `div` 8192) `mod` 8) :: Int
                     , fromIntegral ((w `div` 512) `mod` 16) :: Int
                     , fromIntegral ((w `div` 32) `mod` 16) :: Int
                     , fromIntegral (w `mod` 32) :: Int )
      currFields w = ( fromIntegral ((w `div` 4096) `mod` 16) :: Int
                     , fromIntegral ((w `div` 256) `mod` 16) :: Int
                     , fromIntegral ((w `div` 16) `mod` 16) :: Int
                     , fromIntegral (w `mod` 16) :: Int )
      differ w = histFields w /= currFields w
      nDiffer = length (filter differ probes)
  mapM_ (\w -> putStrLn ("  0x" ++ hex4 w
    ++ "  hist=" ++ show (ND.histDecode w)
    ++ "  current=" ++ show (ISA.decode w)
    ++ if differ w then "  (DIFFER)" else "  (same fields)")) probes
  ok ctx (nDiffer == 7)
    ("7 of 8 probe words decode differently (only 0x0000 agrees: "
      ++ show nDiffer ++ "/8 differ)")
  where
    hex4 w = let s = showHex' (fromIntegral w :: Int)
             in replicate (4 - length s) '0' ++ s
    showHex' n = go n ""
      where
        go 0 acc = if null acc then "0" else acc
        go m acc = go (m `div` 16) ("0123456789abcdef" !! (m `mod` 16) : acc)

--------------------------------------------------------------------------------
-- 5. Historical VM: 9-NAND full adder ROM
--------------------------------------------------------------------------------

checkHistVm :: Ctx -> IO Ctx
checkHistVm ctx = do
  section "Historical VM: 9-NAND full-adder ROM (NandAlu.cs)"
  let rom = ND.buildFullAdderRom
      nandCount = length
        [() | i <- [0 .. 14]
            , case ND.histDecode (rom ! i) of ND.HINand _ _ _ -> True; _ -> False]
  ctx1 <- ok ctx (nandCount == 9) ("ROM holds 9 NAND instructions (" ++ show nandCount ++ ")")
  let combos = [(a, b, c) | a <- [False, True], b <- [False, True], c <- [False, True]]
      runOne (a, b, cin) =
        let m0 = ND.histInit
              { ND.hMem = ND.hMem ND.histInit // [(0, a), (1, b), (2, cin)] }
            (m1, _) = ND.histRun 100 m0 rom
            s = ND.hMem m1 ! 3
            co = ND.hMem m1 ! 4
            wantS = (a /= b) /= cin
            wantC = (a && b) || (a && cin) || (b && cin)
        in s == wantS && co == wantC && ND.hHalted m1 && not (ND.hTrap m1)
      nGood = length (filter runOne combos)
  ctx2 <- ok ctx1 (nGood == 8)
    ("full adder correct on all 8 (a,b,cin) combinations (" ++ show nGood ++ "/8)")
  return ctx2

--------------------------------------------------------------------------------
-- 6. ANF full-adder proof (no enumeration)
--------------------------------------------------------------------------------

checkAnfAdder :: Ctx -> IO Ctx
checkAnfAdder ctx = do
  section "ANF full-adder proof (no enumeration)"
  let (dag, (sumRef, coutRef)) = buildOneBit
      env i = Sym.SVar ("in" ++ show i)
      sBit = ND.evalSymDag dag env sumRef
      cBit = ND.evalSymDag dag env coutRef
      a = Sym.SVar "in0"
      b = Sym.SVar "in1"
      cin = Sym.SVar "in2"
      -- sum = a xor b xor cin; cout = (a&b) | (a&cin) | (b&cin)
      wantSum = Sym.dXor (Sym.dXor a b) cin
      wantCout = Sym.dOr (Sym.dOr (Sym.dAnd a b) (Sym.dAnd a cin)) (Sym.dAnd b cin)
  ctx1 <- ok ctx (Anf.verifyAnfEq sBit wantSum)
    "ANF: FullAdder sum = a xor b xor cin"
  ctx2 <- ok ctx1 (Anf.verifyAnfEq cBit wantCout)
    "ANF: FullAdder carry = majority(a, b, cin)"
  return ctx2
  where
    buildOneBit =
      let (res, dag) = ND.runB build ND.emptyDag
      in (dag, res)
    build = do
      -- Fresh inputs 0,1,2 are the adder inputs (no AddWords seed here).
      a <- ND.inputB 0
      b <- ND.inputB 1
      cin <- ND.inputB 2
      ND.fullAdderB a b cin

--------------------------------------------------------------------------------
-- 7. SymPath: symbolic JZ split, symbolic JMP/STORE unresolved
--------------------------------------------------------------------------------

checkSymPath :: Ctx -> IO Ctx
checkSymPath ctx = do
  section "SymPath: symbolic control flow"
  -- Program A: LDI r3,5; JZ r1,r3; LDI r2,1; HALT; HALT; LDI r2,2; HALT
  -- with r1 symbolic. Expect two halted paths: r2=1 (cond /= 0),
  -- r2=2 (cond == 0), with explicit path conditions.
  let progA = map ISA.encode
        [ ISA.Ldi 3 5, ISA.Jz 1 3, ISA.Ldi 2 1, ISA.Halt, ISA.Halt
        , ISA.Ldi 2 2, ISA.Halt ]
  case SP.pathLoad [(1, Sym.varBits32 "c")] progA of
    Left e -> ok ctx False ("pathLoad A failed: " ++ e)
    Right start -> do
      let paths = SP.pathRun 20 start
          halted = [p | p <- paths, SP.pStatus p == SP.Halted]
          r2of p = Sym.bitsToWord32 (Sym.regBits (SP.pMachine p) 2)
      ctx1 <- ok ctx (length halted == 2)
        ("symbolic JZ splits into 2 halted paths (" ++ show (length halted) ++ ")")
      ctx2 <- ok ctx1 (sort (map r2of halted) == [Just 1, Just 2])
        "split paths carry r2=1 and r2=2"
      mapM_ (\p -> putStrLn ("  path: " ++ show (SP.pStatus p)
        ++ " r2=" ++ show (r2of p) ++ " cond=" ++ show (SP.pCond p))) paths
      -- Program B: JMP r1 with r1 symbolic -> Unresolved.
      let progB = map ISA.encode [ISA.Jmp 1, ISA.Halt]
      ctx3 <- case SP.pathLoad [(1, Sym.varBits32 "t")] progB of
        Left e -> ok ctx2 False ("pathLoad B failed: " ++ e)
        Right startB -> do
          let pathsB = SP.pathRun 10 startB
          ok ctx2 (any (\p -> SP.pStatus p == SP.Unresolved "symbolic JMP target") pathsB)
            "symbolic JMP target stops Unresolved (not guessed)"
      -- Program C: STORE with symbolic base register -> Unresolved.
      let progC = map ISA.encode [ISA.Ldi 2 7, ISA.Store 2 1 0, ISA.Halt]
      case SP.pathLoad [(1, Sym.varBits32 "a")] progC of
        Left e -> ok ctx3 False ("pathLoad C failed: " ++ e)
        Right startC -> do
          let pathsC = SP.pathRun 10 startC
          ok ctx3 (any (\p -> SP.pStatus p == SP.Unresolved "symbolic STORE address") pathsC)
            "symbolic STORE address stops Unresolved (not guessed)"

--------------------------------------------------------------------------------
-- Main
--------------------------------------------------------------------------------

main :: IO ()
main = do
  putStrLn "nand-defect-run: PH11D-ISA-001 / PH11D-GF-002 evidence"
  let ctx0 = Ctx 0
  ctx1 <- checkGf002 ctx0
  ctx2 <- checkAddWords ctx1
  ctx3 <- checkIsa001 ctx2
  ctx4 <- checkHistVm ctx3
  ctx5 <- checkAnfAdder ctx4
  ctx6 <- checkSymPath ctx5
  putStrLn ("defect evidence: " ++ show (failures ctx6) ++ " failure(s)")
  if failures ctx6 == 0 then exitSuccess else exitFailure
