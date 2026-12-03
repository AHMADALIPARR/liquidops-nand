-- SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
-- Faithful Haskell model of the historical C# NAND ports in
-- sovereign-finance devflow-finance-twin-csharp:
--   NandVm.cs  -- port of he-binary-functor/nand-architecture/rust/src/lib.rs
--                (sha256 a4797e039f100c1b2b5b757949a42e8f81b024047ef0e7efd14d8b524a833688)
--   NandDag.cs -- port of he-binary-functor/gfnand/src/nand_lowering.rs
--                (sha256 883dda70491a6767ac8eedd15d721726763178c5ee285e8345cdf7502d81e063)
-- The Rust originals are not on disk; the sha256 records above are the
-- provenance as embedded in the C# file headers. The C# files were read
-- from sovereign-finance at origin/main 5e3e3ff (verified identical to
-- the phase-11b worktree copies) and are NOT edited here: the historical
-- sources are preserved as forensic evidence, and corrections live in
-- separate auditable implementations (addWordsCin below, Coq NandAddWords).
--
-- The historical machine is a 3-bit-opcode BOOLEAN machine, distinct
-- from the current 4-bit-opcode WORD machine (LiquidOps.ISA):
--   historical word: OP[15:13] DST[12:9] A[8:5] B[4:0] (5-bit B)
--   current word:    OP[15:12] DST[11:8] A[7:4] B[3:0]
--   historical state: Regs bool[16], Memory bool[65536], single bits
--   current state:    Regs Word32[16], Memory Word16[65536]
-- The two architectures must remain distinct (PH11D-ISA-001).
module LiquidOps.NandDag
  ( Gate(..)
  , Dag(..)
  , emptyDag
  , dagGateCount
  , B(..)
  , inputB
  , nandB
  , notB
  , andB
  , orB
  , xorB
  , halfAdderB
  , fullAdderB
  , addWordsB
  , addWordsCinB
  , evalDag
  , evalSymDag
  , HistInstr(..)
  , histEncode
  , histDecode
  , HistMachine(..)
  , histInit
  , histStep
  , histRun
  , buildFullAdderRom
  ) where

import Data.Array (Array, bounds, listArray, (!), (//))
import Data.Bits ((.&.))
import qualified Data.Map.Strict as Map
import Data.Word (Word16)
import qualified LiquidOps.Symbolic as Sym

--------------------------------------------------------------------------------
-- The DAG builder (mirrors NandDag.cs: hash-consed gates)
--------------------------------------------------------------------------------

data Gate
  = GInput Int
  | GNand Int Int
  deriving (Eq, Ord, Show)

data Dag = Dag
  { dGates :: [Gate]
  , dCache :: Map.Map Gate Int
  }

emptyDag :: Dag
emptyDag = Dag [] Map.empty

dagGateCount :: Dag -> Int
dagGateCount = length . dGates

-- Minimal state monad for building (no extra dependency).
newtype B a = B { runB :: Dag -> (a, Dag) }

instance Functor B where
  fmap f (B g) = B $ \d -> let (a, d') = g d in (f a, d')

instance Applicative B where
  pure a = B $ \d -> (a, d)
  B gf <*> B ga = B $ \d ->
    let (f, d') = gf d
        (a, d'') = ga d'
    in (f a, d'')

instance Monad B where
  B g >>= f = B $ \d -> let (a, d') = g d in runB (f a) d'

intern :: Gate -> B Int
intern g = B $ \d -> case Map.lookup g (dCache d) of
  Just r -> (r, d)
  Nothing ->
    let r = length (dGates d)
    in (r, Dag (dGates d ++ [g]) (Map.insert g r (dCache d)))

inputB :: Int -> B Int
inputB i = intern (GInput i)

nandB :: Int -> Int -> B Int
nandB a b = intern (GNand a b)

notB :: Int -> B Int
notB a = nandB a a

andB :: Int -> Int -> B Int
andB a b = nandB a b >>= notB

orB :: Int -> Int -> B Int
orB a b = do
  na <- notB a
  nb <- notB b
  nandB na nb

xorB :: Int -> Int -> B Int
xorB a b = do
  ab <- nandB a b
  x <- nandB a ab
  y <- nandB b ab
  nandB x y

halfAdderB :: Int -> Int -> B (Int, Int)
halfAdderB a b = do
  s <- xorB a b
  c <- andB a b
  return (s, c)

fullAdderB :: Int -> Int -> Int -> B (Int, Int)
fullAdderB a b cin = do
  (s1, c1) <- halfAdderB a b
  (s, c2) <- halfAdderB s1 cin
  c <- orB c1 c2
  return (s, c)

-- AddWords EXACTLY as in NandDag.cs, including the defective seed:
--   cin = Nand(in0, Not(in0))  -- comment claims "constant false"
-- Nand(x, Not(x)) = NOT(x AND NOT(x)) = NOT(false) = TRUE, so the
-- carry-in is 1, not 0: AddWords computes a + b + 1 (PH11D-GF-002).
addWordsB :: [Int] -> [Int] -> B ([Int], Int)
addWordsB a b
  | length a /= length b = error "word lengths must match"
  | otherwise = do
      in0 <- inputB 0
      n0 <- notB in0
      cin0 <- nandB in0 n0
      go cin0 a b
  where
    go cin [] [] = return ([], cin)
    go cin (x : xs) (y : ys) = do
      (s, cout) <- fullAdderB x y cin
      (rest, cfinal) <- go cout xs ys
      return (s : rest, cfinal)
    go _ _ _ = error "word lengths must match"

-- Corrected AddWords with an EXPLICIT carry-in (separate auditable
-- change; the historical source is not edited). Add uses cin = false
-- (constant false is And(x, Not(x))); Sub uses AddWords(a, ~b) with
-- cin = true, which is exactly a + ~b + 1 = a - b.
addWordsCinB :: [Int] -> [Int] -> Int -> B ([Int], Int)
addWordsCinB a b cin0
  | length a /= length b = error "word lengths must match"
  | otherwise = go cin0 a b
  where
    go cin [] [] = return ([], cin)
    go cin (x : xs) (y : ys) = do
      (s, cout) <- fullAdderB x y cin
      (rest, cfinal) <- go cout xs ys
      return (s : rest, cfinal)
    go _ _ _ = error "word lengths must match"

--------------------------------------------------------------------------------
-- Evaluation (lazy knot-tying: shared nodes evaluated once)
--------------------------------------------------------------------------------

evalDag :: Dag -> (Int -> Bool) -> Int -> Bool
evalDag dag env ref = vals ! ref
  where
    n = length (dGates dag)
    gates = listArray (0, n - 1) (dGates dag)
    vals = listArray (0, n - 1) [evalGate (gates ! i) | i <- [0 .. n - 1]]
    evalGate (GInput i) = env i
    evalGate (GNand a b) = not (vals ! a && vals ! b)

evalSymDag :: Dag -> (Int -> Sym.SBool) -> Int -> Sym.SBool
evalSymDag dag env ref = vals ! ref
  where
    n = length (dGates dag)
    gates = listArray (0, n - 1) (dGates dag)
    vals = listArray (0, n - 1) [evalGate (gates ! i) | i <- [0 .. n - 1]]
    evalGate (GInput i) = env i
    evalGate (GNand a b) = Sym.SNand (vals ! a) (vals ! b)

--------------------------------------------------------------------------------
-- Historical 3-bit-opcode Boolean VM (NandVm.cs)
--------------------------------------------------------------------------------

data HistInstr
  = HINand Int Int Int
  | HILoad Int Int
  | HIStore Int Int
  | HIJmpZ Int Int
  | HIHalt
  | HIInvalid Int
  deriving (Eq, Show)

histEncode :: HistInstr -> Word16
histEncode i = case i of
  HINand d a b -> enc 0 d a b
  HILoad d b -> enc 1 d 0 b
  HIStore a b -> enc 2 0 a b
  HIJmpZ a b -> enc 3 0 a b
  HIHalt -> enc 7 0 0 0
  HIInvalid op -> enc op 0 0 0
  where
    -- (ushort)(((ushort)Op << 13) | ((Dst & 0x0F) << 9)
    --        | ((SrcA & 0x0F) << 5) | (SrcB & 0x1F))
    enc :: Int -> Int -> Int -> Int -> Word16
    enc op d a b =
      fromIntegral ((op .&. 0x07) * 8192 + (d .&. 0x0F) * 512
        + (a .&. 0x0F) * 32 + (b .&. 0x1F))

histDecode :: Word16 -> HistInstr
histDecode w =
  let op = fromIntegral ((w `div` 8192) `mod` 8) :: Int
      d = fromIntegral ((w `div` 512) `mod` 16) :: Int
      a = fromIntegral ((w `div` 32) `mod` 16) :: Int
      b = fromIntegral (w `mod` 32) :: Int
  in case op of
    0 -> HINand d a b
    1 -> HILoad d b
    2 -> HIStore a b
    3 -> HIJmpZ a b
    7 -> HIHalt
    _ -> HIInvalid op

data HistMachine = HistMachine
  { hRegs :: Array Int Bool
  , hMem :: Array Int Bool
  , hPc :: !Int
  , hHalted :: !Bool
  , hTrap :: !Bool
  } deriving (Show)

histInit :: HistMachine
histInit = HistMachine
  { hRegs = listArray (0, 15) (replicate 16 False)
  , hMem = listArray (0, 65535) (replicate 65536 False)
  , hPc = 0
  , hHalted = False
  , hTrap = False
  }

readReg :: HistMachine -> Int -> Bool
readReg _ 0 = False
readReg m r = hRegs m ! r

writeReg :: HistMachine -> Int -> Bool -> HistMachine
writeReg m 0 _ = m
writeReg m d v = m { hRegs = hRegs m // [(d, v)] }

histStep :: HistMachine -> Array Int Word16 -> HistMachine
histStep m rom
  | hHalted m = m
  | hTrap m = m
  | hPc m < lo || hPc m > hi = m { hHalted = True }
  | otherwise =
      let w = rom ! hPc m
          m1 = m { hPc = hPc m + 1 }
      in histExec (histDecode w) m1
  where
    (lo, hi) = bounds rom

histExec :: HistInstr -> HistMachine -> HistMachine
histExec i m = case i of
  HINand d a b ->
    let res = not (readReg m a && readReg m (b `mod` 16))
    in writeReg m d res
  HILoad d b -> writeReg m d (hMem m ! b)
  HIStore a b -> m { hMem = hMem m // [(b, readReg m a)] }
  HIJmpZ a b -> if not (readReg m a) then m { hPc = b } else m
  HIHalt -> m { hHalted = True }
  HIInvalid _ -> m { hTrap = True, hHalted = True }

histRun :: Int -> HistMachine -> Array Int Word16 -> (HistMachine, Int)
histRun budget m rom = go budget m 0
  where
    go 0 cur n = (cur, n)
    go k cur n
      | hHalted cur = (cur, n)
      | otherwise = go (k - 1) (histStep cur rom) (n + 1)

-- The 9-NAND full adder ROM from NandAlu.BuildFullAdderRom.
-- Memory[0]=a, [1]=b, [2]=carry in; out [3]=sum, [4]=carry out.
buildFullAdderRom :: Array Int Word16
buildFullAdderRom = listArray (0, 14) (map histEncode prog)
  where
    prog =
      [ HILoad 1 0
      , HILoad 2 1
      , HILoad 3 2
      , HINand 4 1 2
      , HINand 5 1 4
      , HINand 6 2 4
      , HINand 7 5 6
      , HINand 8 7 3
      , HINand 9 7 8
      , HINand 10 3 8
      , HINand 11 9 10
      , HINand 12 4 8
      , HIStore 11 3
      , HIStore 12 4
      , HIHalt
      ]
