-- SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
-- Path-condition symbolic execution (PH11D item 3): the second
-- symbolic alternative to brute-force enumeration. A symbolic JZ
-- condition SPLITS the execution into two paths, each carrying its
-- explicit path condition (taken: condition-word == 0; not-taken:
-- condition-word /= 0). A symbolic JMP target, LOAD/STORE address, or
-- instruction word does not guess: that path stops Unresolved, with
-- its path condition recorded. Bounded exploration: a path that
-- exhausts the budget is reported OutOfFuel, never as a verdict. Any
-- incomplete exploration remains UNRESOLVED.
--
-- Step semantics mirror LiquidOps.Symbolic.symStep/symExec exactly
-- (pc increments before execute; R0 hard-wired zero; trap on
-- out-of-range access or invalid opcode); only the treatment of
-- symbolic control flow differs, and that difference is the point.
module LiquidOps.SymPath
  ( PathStatus(..)
  , SymPath(..)
  , pathLoad
  , pathStep
  , pathRun
  ) where

import Data.Array ((//))
import Data.Word (Word16)
import qualified LiquidOps.ISA as ISA
import qualified LiquidOps.Symbolic as Sym

data PathStatus
  = Running
  | Halted
  | Trapped
  | Unresolved String
  | OutOfFuel
  deriving (Eq, Show)

data SymPath = SymPath
  { pMachine :: Sym.SymMachine
  , pCond :: Sym.SBool
  , pStatus :: PathStatus
  }
-- No Show instance: SymMachine has none, and a path is reported by
-- its status, its path condition and its observable registers.

pathLoad :: [(Int, Sym.SymWord)] -> [Word16] -> Either String SymPath
pathLoad symRegs prog = case Sym.symLoad symRegs prog of
  Left e -> Left e
  Right m -> Right (SymPath m (Sym.SConst True) Running)

writeReg :: Int -> Sym.SymWord -> Sym.SymMachine -> Sym.SymMachine
writeReg 0 _ m = m
writeReg d v m = m { Sym.sRegs = Sym.sRegs m // [(d, v)] }

-- "register word == 0" as a symbolic boolean: NOR of all 32 bits.
isZeroWord :: Sym.SymWord -> Sym.SBool
isZeroWord bs = foldr Sym.SAnd (Sym.SConst True) (map Sym.SNot bs)

unresolved :: Sym.SymMachine -> Sym.SBool -> String -> SymPath
unresolved m c reason = SymPath m c (Unresolved reason)

-- One step; a symbolic JZ splits into two paths.
pathStep :: SymPath -> [SymPath]
pathStep p
  | pStatus p /= Running = [p]
  | otherwise =
      let m = pMachine p
          c = pCond p
      in case Sym.bitsToWord16 (Sym.memBits m (Sym.symPc m)) of
        Nothing -> [unresolved m c "symbolic instruction word"]
        Just w ->
          let m1 = m { Sym.sPc = Sym.symPc m + 1 }
          in pathExec (ISA.decode w) m1 c

pathExec :: ISA.Instr -> Sym.SymMachine -> Sym.SBool -> [SymPath]
pathExec i m c = case i of
  ISA.Nand d x y ->
    [SymPath (writeReg d (Sym.nandBits (Sym.regBits m x) (Sym.regBits m y)) m) c Running]
  ISA.Halt ->
    [SymPath m { Sym.sHalted = True } c Halted]
  ISA.Load d x im ->
    case Sym.bitsToWord32 (Sym.regBits m x) of
      Nothing -> [unresolved m c "symbolic LOAD address"]
      Just base ->
        let addr = fromIntegral base + im :: Int
        in if addr < 0 || addr > 65535
           then [SymPath m { Sym.sTrap = True, Sym.sHalted = True } c Trapped]
           else [SymPath (writeReg d
                     (Sym.memBits m (fromIntegral addr)
                       ++ replicate 16 (Sym.SConst False)) m) c Running]
  ISA.Store d x im ->
    case Sym.bitsToWord32 (Sym.regBits m x) of
      Nothing -> [unresolved m c "symbolic STORE address"]
      Just base ->
        let addr = fromIntegral base + im :: Int
        in if addr < 0 || addr > 65535
           then [SymPath m { Sym.sTrap = True, Sym.sHalted = True } c Trapped]
           else [SymPath m { Sym.sMem = Sym.sMem m
                      // [(fromIntegral addr, take 16 (Sym.regBits m d))] } c Running]
  ISA.Ldi d im ->
    [SymPath (writeReg d (Sym.constBits32 (fromIntegral im)) m) c Running]
  ISA.Jmp x ->
    case Sym.bitsToWord32 (Sym.regBits m x) of
      Nothing -> [unresolved m c "symbolic JMP target"]
      Just t -> [SymPath m { Sym.sPc = fromIntegral t } c Running]
  ISA.Jz d x ->
    case Sym.bitsToWord32 (Sym.regBits m d) of
      -- Concrete condition: single path, as in the reference engine.
      Just 0 -> case Sym.bitsToWord32 (Sym.regBits m x) of
        Nothing -> [unresolved m c "symbolic JZ target"]
        Just t -> [SymPath m { Sym.sPc = fromIntegral t } c Running]
      Just _ -> [SymPath m c Running]
      -- Symbolic condition: split. Taken path carries cond == 0,
      -- not-taken path carries cond /= 0. No guess either way.
      Nothing ->
        let zero = isZeroWord (Sym.regBits m d)
            taken = case Sym.bitsToWord32 (Sym.regBits m x) of
              Nothing -> [unresolved m (Sym.SAnd c zero) "symbolic JZ target"]
              Just t -> [SymPath m { Sym.sPc = fromIntegral t }
                           (Sym.SAnd c zero) Running]
            notTaken = [SymPath m (Sym.SAnd c (Sym.SNot zero)) Running]
        in taken ++ notTaken
  ISA.Invalid _ _ _ _ ->
    [SymPath m { Sym.sTrap = True, Sym.sHalted = True } c Trapped]

-- Bounded worklist exploration. The budget is total steps across all
-- paths; a path alive when it runs out is OutOfFuel.
pathRun :: Int -> SymPath -> [SymPath]
pathRun budget start = go budget [start]
  where
    go _ [] = []
    go k (p : rest)
      | pStatus p /= Running = p : go k rest
      | k <= 0 = p { pStatus = OutOfFuel } : go 0 rest
      | otherwise = go (k - 1) (pathStep p ++ rest)
