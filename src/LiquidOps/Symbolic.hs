-- SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
-- NaNd Sharp symbolic hardware verification engine, PHASE 11.D.
-- Canonical source: the user-supplied NAND Binary Format / NAND ISA.
-- No additional instructions are invented and no P-machine encoding is
-- used: every program word is decoded with LiquidOps.ISA.decode, and
-- only opcodes 0-6 execute; 7-F trap.
--
-- Method: registers are 32 symbolic bits (LSB first), memory cells 16
-- symbolic bits. The only primitive is SNand; the derived operators
-- (dNot/dAnd/dOr/dNor/dXor/dMux) are built from SNand exactly as in
-- ISA section 1. SNot/SAnd/SOr are specification nodes, evaluated
-- directly, so a derived formula is checked against an independent
-- specification, not against itself.
-- Properties are verified by exhaustive evaluation over their free
-- variables, capped at 20 variables. Anything wider returns TooLarge
-- instead of a verdict. A symbolic jump target, branch condition, or
-- memory address does not guess: execution stops Unresolved with a
-- reason. No verdict is claimed for unresolved runs.
module LiquidOps.Symbolic
  ( SBool(..)
  , Verdict(..)
  , SymWord
  , SymMachine(..)
  , evalS
  , varsS
  , verifyProp
  , dNot
  , dAnd
  , dOr
  , dNor
  , dXor
  , dMux
  , sEq
  , constBits32
  , constBits16
  , varBits32
  , zeroBits32
  , zeroBits16
  , bitsToWord32
  , bitsToWord16
  , nandBits
  , symInit
  , symLoad
  , symStep
  , symRunBounded
  , regBits
  , memBits
  , symHalted
  , symTrap
  , symUnresolved
  , symPc
  ) where

import Data.Array (Array, listArray, (!), (//))
import Data.Bits (testBit)
import Data.List (nub, sort)
import Data.Word (Word16, Word32)
import qualified LiquidOps.ISA as ISA

--------------------------------------------------------------------------------
-- Symbolic booleans
--------------------------------------------------------------------------------

data SBool
  = SConst Bool
  | SVar String
  | SNot SBool
  | SAnd SBool SBool
  | SOr SBool SBool
  | SNand SBool SBool
  deriving (Eq, Show)

evalS :: (String -> Bool) -> SBool -> Bool
evalS _ (SConst b) = b
evalS env (SVar v) = env v
evalS env (SNot x) = not (evalS env x)
evalS env (SAnd x y) = evalS env x && evalS env y
evalS env (SOr x y) = evalS env x || evalS env y
evalS env (SNand x y) = not (evalS env x && evalS env y)

varsS :: SBool -> [String]
varsS e = sort (nub (go e))
  where
    go (SConst _) = []
    go (SVar v) = [v]
    go (SNot x) = go x
    go (SAnd x y) = go x ++ go y
    go (SOr x y) = go x ++ go y
    go (SNand x y) = go x ++ go y

-- Derived operators, SNand only (ISA section 1).
dNot :: SBool -> SBool
dNot x = SNand x x

dAnd :: SBool -> SBool -> SBool
dAnd x y = dNot (SNand x y)

dOr :: SBool -> SBool -> SBool
dOr x y = SNand (dNot x) (dNot y)

dNor :: SBool -> SBool -> SBool
dNor x y = dNot (dOr x y)

dXor :: SBool -> SBool -> SBool
dXor x y = dOr (dAnd x (dNot y)) (dAnd (dNot x) y)

dMux :: SBool -> SBool -> SBool -> SBool
dMux s x y = dOr (dAnd (dNot s) x) (dAnd s y)

sEq :: SBool -> SBool -> SBool
sEq x y = SAnd (SOr (SNot x) y) (SOr (SNot y) x)

--------------------------------------------------------------------------------
-- Verification by exhaustive evaluation (cap 20 free variables)
--------------------------------------------------------------------------------

data Verdict
  = Proved
  | Refuted [(String, Bool)]
  | TooLarge Int
  deriving (Eq, Show)

verifyProp :: SBool -> Verdict
verifyProp prop =
  let vs = varsS prop
  in if length vs > 20
     then TooLarge (length vs)
     else case filter (not . evalWith prop) (assignments vs) of
       [] -> Proved
       (c : _) -> Refuted c
  where
    evalWith p asg = evalS (\v -> case lookup v asg of
      Just b -> b
      Nothing -> False) p
    assignments [] = [[]]
    assignments (v : rest) =
      [ (v, b) : asg | asg <- assignments rest, b <- [False, True] ]

--------------------------------------------------------------------------------
-- Symbolic words (LSB first)
--------------------------------------------------------------------------------

type SymWord = [SBool]

constBits32 :: Word32 -> SymWord
constBits32 w = [SConst (testBit w i) | i <- [0 .. 31]]

constBits16 :: Word16 -> SymWord
constBits16 w = [SConst (testBit w i) | i <- [0 .. 15]]

varBits32 :: String -> SymWord
varBits32 prefix = [SVar (prefix ++ "_b" ++ show i) | i <- [0 .. 31]]

zeroBits32 :: SymWord
zeroBits32 = replicate 32 (SConst False)

zeroBits16 :: SymWord
zeroBits16 = replicate 16 (SConst False)

-- Constant-fold a symbolic boolean; Nothing when it mentions a variable.
constEval :: SBool -> Maybe Bool
constEval (SConst b) = Just b
constEval (SVar _) = Nothing
constEval (SNot x) = not <$> constEval x
constEval (SAnd x y) = (&&) <$> constEval x <*> constEval y
constEval (SOr x y) = (||) <$> constEval x <*> constEval y
constEval (SNand x y) = (\a b -> not (a && b)) <$> constEval x <*> constEval y

bitsToWord32 :: SymWord -> Maybe Word32
bitsToWord32 bs
  | length bs /= 32 = Nothing
  | otherwise = go bs 0 (0 :: Int)
  where
    go [] acc _ = Just acc
    go (x : rest) acc i = case constEval x of
      Just b -> go rest (if b then acc + 2 ^ i else acc) (i + 1)
      Nothing -> Nothing

bitsToWord16 :: SymWord -> Maybe Word16
bitsToWord16 bs
  | length bs /= 16 = Nothing
  | otherwise = go bs 0 (0 :: Int)
  where
    go [] acc _ = Just acc
    go (x : rest) acc i = case constEval x of
      Just b -> go rest (if b then acc + 2 ^ i else acc) (i + 1)
      Nothing -> Nothing

nandBits :: SymWord -> SymWord -> SymWord
nandBits = zipWith SNand

--------------------------------------------------------------------------------
-- Symbolic machine
--------------------------------------------------------------------------------

data SymMachine = SymMachine
  { sRegs :: Array Int SymWord
  , sMem :: Array Word16 SymWord
  , sPc :: !Word16
  , sHalted :: !Bool
  , sTrap :: !Bool
  , sUnresolved :: Maybe String
  }

symInit :: SymMachine
symInit = SymMachine
  { sRegs = listArray (0, 15) (replicate 16 zeroBits32)
  , sMem = listArray (0, 65535) (replicate 65536 zeroBits16)
  , sPc = 0
  , sHalted = False
  , sTrap = False
  , sUnresolved = Nothing
  }

-- Load a concrete program; the given registers start symbolic.
symLoad :: [(Int, SymWord)] -> [Word16] -> Either String SymMachine
symLoad symRegs prog
  | length prog > 65536 = Left "program longer than 65536 words"
  | any (\(r, bs) -> r < 0 || r > 15 || length bs /= 32) symRegs =
      Left "symbolic register must be 0..15 with 32 bits"
  | otherwise = Right symInit
      { sRegs = sRegs symInit // symRegs
      , sMem = sMem symInit // zip [0 ..] (map constBits16 prog)
      }

regBits :: SymMachine -> Int -> SymWord
regBits m r = sRegs m ! r

memBits :: SymMachine -> Word16 -> SymWord
memBits m a = sMem m ! a

symHalted :: SymMachine -> Bool
symHalted = sHalted

symTrap :: SymMachine -> Bool
symTrap = sTrap

symUnresolved :: SymMachine -> Maybe String
symUnresolved = sUnresolved

symPc :: SymMachine -> Word16
symPc = sPc

writeSymReg :: Int -> SymWord -> Array Int SymWord -> Array Int SymWord
writeSymReg 0 _ rs = rs
writeSymReg d v rs = rs // [(d, v)]

symStep :: SymMachine -> SymMachine
symStep m
  | sHalted m = m
  | sUnresolved m /= Nothing = m
  | otherwise =
      case bitsToWord16 (sMem m ! sPc m) of
        Nothing -> m { sUnresolved = Just "symbolic instruction word" }
        Just w ->
          let m1 = m { sPc = sPc m + 1 }
          in symExec (ISA.decode w) m1

symExec :: ISA.Instr -> SymMachine -> SymMachine
symExec i m = case i of
  ISA.Nand d x y ->
    m { sRegs = writeSymReg d (nandBits (sRegs m ! x) (sRegs m ! y)) (sRegs m) }
  ISA.Halt ->
    m { sHalted = True }
  ISA.Load d x im ->
    case bitsToWord32 (sRegs m ! x) of
      Nothing -> m { sUnresolved = Just "symbolic LOAD address" }
      Just base ->
        let addr = fromIntegral base + im :: Int
        in if addr < 0 || addr > 65535
           then m { sTrap = True, sHalted = True }
           else m { sRegs = writeSymReg d
                      (sMem m ! fromIntegral addr ++ replicate 16 (SConst False))
                      (sRegs m) }
  ISA.Store d x im ->
    case bitsToWord32 (sRegs m ! x) of
      Nothing -> m { sUnresolved = Just "symbolic STORE address" }
      Just base ->
        let addr = fromIntegral base + im :: Int
        in if addr < 0 || addr > 65535
           then m { sTrap = True, sHalted = True }
           else m { sMem = sMem m // [(fromIntegral addr, take 16 (sRegs m ! d))] }
  ISA.Ldi d im ->
    m { sRegs = writeSymReg d (constBits32 (fromIntegral im)) (sRegs m) }
  ISA.Jmp x ->
    case bitsToWord32 (sRegs m ! x) of
      Nothing -> m { sUnresolved = Just "symbolic JMP target" }
      Just t -> m { sPc = fromIntegral t }
  ISA.Jz d x ->
    case bitsToWord32 (sRegs m ! d) of
      Nothing -> m { sUnresolved = Just "symbolic JZ condition" }
      Just 0 -> case bitsToWord32 (sRegs m ! x) of
        Nothing -> m { sUnresolved = Just "symbolic JZ target" }
        Just t -> m { sPc = fromIntegral t }
      Just _ -> m
  ISA.Invalid _ _ _ _ ->
    m { sTrap = True, sHalted = True }

symRunBounded :: Int -> SymMachine -> (SymMachine, Int)
symRunBounded budget m = go budget m 0
  where
    go 0 cur n = (cur, n)
    go k cur n
      | sHalted cur = (cur, n)
      | sUnresolved cur /= Nothing = (cur, n)
      | otherwise = go (k - 1) (symStep cur) (n + 1)
