-- SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
-- NAND ISA + binary format, implemented from the spec supplied in chat.
-- 16-bit instruction word: OP[15:12] DST[11:8] A[7:4] B[3:0].
-- Program: contiguous 16-bit little-endian words, loaded at address 0,
-- no header, no relocation, no magic.
-- Registers R[0..15] are 32-bit, R0 hard-wired 0 on write.
-- Memory M[0..65535] holds 16-bit cells. PC is 16-bit (wraps).
-- Opcodes: 0 NAND, 1 HALT, 2 LOAD, 3 STORE, 4 LDI, 5 JMP, 6 JZ, 7-F trap.
-- NAND on registers is bitwise: complement (a .&. b).
module LiquidOps.ISA
  ( Instr(..)
  , Machine(..)
  , initMachine
  , loadProgram
  , loadProgramChecked
  , regsOf
  , memOf
  , pcOf
  , haltedOf
  , trapOf
  , summary
  , encode
  , decode
  , disassemble
  , assemble
  , nandBit
  , notB
  , andB
  , orB
  , norB
  , xorB
  , muxB
  , nand32
  , step
  , runBounded
  , toBytesLE
  , fromBytesLE
  ) where

import Data.Array (Array, listArray, (!), (//))
import Data.Bits ((.&.), (.|.), complement, shiftL, shiftR)
import Data.Char (isSpace, toLower)
import Data.List (isPrefixOf)
import Data.Word (Word8, Word16, Word32)
import Numeric (readHex, showHex)

--------------------------------------------------------------------------------
-- Instructions
--------------------------------------------------------------------------------

data Instr
  = Nand { dst :: !Int, a :: !Int, b :: !Int }
  | Halt
  | Load { dst :: !Int, a :: !Int, imm :: !Int }
  | Store { dst :: !Int, a :: !Int, imm :: !Int }
  | Ldi { dst :: !Int, imm8 :: !Int }
  | Jmp { a :: !Int }
  | Jz { dst :: !Int, a :: !Int }
  | Invalid { op :: !Int, dst :: !Int, a :: !Int, b :: !Int }
  deriving (Eq, Show)

encode :: Instr -> Word16
encode i = case i of
  Nand d x y    -> field 0 d x y
  Halt          -> field 1 0 0 0
  Load d x im   -> field 2 d x im
  Store d x im  -> field 3 d x im
  Ldi d im      -> field 4 d (im `shiftR` 4) (im .&. 0xF)
  Jmp x         -> field 5 0 x 0
  Jz d x        -> field 6 d x 0
  Invalid o d x y -> field o d x y
  where
    field :: Int -> Int -> Int -> Int -> Word16
    field o d x y =
      fromIntegral ((o .&. 0xF) `shiftL` 12
        .|. (d .&. 0xF) `shiftL` 8
        .|. (x .&. 0xF) `shiftL` 4
        .|. (y .&. 0xF))

decode :: Word16 -> Instr
decode w =
  let op  = fromIntegral ((w `shiftR` 12) .&. 0xF) :: Int
      d   = fromIntegral ((w `shiftR` 8) .&. 0xF) :: Int
      x   = fromIntegral ((w `shiftR` 4) .&. 0xF) :: Int
      y   = fromIntegral (w .&. 0xF) :: Int
  in case op of
    0 -> Nand d x y
    1 -> Halt
    2 -> Load d x y
    3 -> Store d x y
    4 -> Ldi d ((x `shiftL` 4) .|. y)
    5 -> Jmp x
    6 -> Jz d x
    _ -> Invalid op d x y

disassemble :: Instr -> String
disassemble i = case i of
  Nand d x y   -> "nand r" ++ show d ++ ", r" ++ show x ++ ", r" ++ show y
  Halt         -> "halt"
  Load d x im  -> "load r" ++ show d ++ ", r" ++ show x ++ ", " ++ show im
  Store d x im -> "store r" ++ show d ++ ", r" ++ show x ++ ", " ++ show im
  Ldi d im     -> "ldi r" ++ show d ++ ", " ++ show im
  Jmp x        -> "jmp r" ++ show x
  Jz d x       -> "jz r" ++ show d ++ ", r" ++ show x
  Invalid o _ _ _ -> "invalid " ++ show o

--------------------------------------------------------------------------------
-- Boolean primitive and derived operators (spec section 1, Bool level)
--------------------------------------------------------------------------------

nandBit :: Bool -> Bool -> Bool
nandBit x y = not (x && y)

notB :: Bool -> Bool
notB x = nandBit x x

andB :: Bool -> Bool -> Bool
andB x y = notB (nandBit x y)

orB :: Bool -> Bool -> Bool
orB x y = nandBit (notB x) (notB y)

norB :: Bool -> Bool -> Bool
norB x y = notB (orB x y)

xorB :: Bool -> Bool -> Bool
xorB x y = orB (andB x (notB y)) (andB (notB x) y)

muxB :: Bool -> Bool -> Bool -> Bool
muxB s x y = orB (andB (notB s) x) (andB s y)

-- Bitwise NAND on 32-bit registers.
nand32 :: Word32 -> Word32 -> Word32
nand32 x y = complement (x .&. y)

--------------------------------------------------------------------------------
-- Machine state
--------------------------------------------------------------------------------

data Machine = Machine
  { regs   :: Array Int Word32
  , mem    :: Array Word16 Word16
  , pc     :: !Word16
  , halted :: !Bool
  , trap   :: !Bool
  }

regsOf :: Machine -> Array Int Word32
regsOf = regs

memOf :: Machine -> Array Word16 Word16
memOf = mem

pcOf :: Machine -> Word16
pcOf = pc

haltedOf :: Machine -> Bool
haltedOf = halted

trapOf :: Machine -> Bool
trapOf = trap

initMachine :: Machine
initMachine = Machine
  { regs = listArray (0, 15) (replicate 16 0)
  , mem = listArray (0, 65535) (replicate 65536 0)
  , pc = 0
  , halted = False
  , trap = False
  }

-- Load a program at address 0. Longer than memory: Left.
loadProgramChecked :: [Word16] -> Either String Machine
loadProgramChecked prog
  | length prog > 65536 = Left "program longer than 65536 words"
  | otherwise = Right initMachine
      { mem = mem initMachine // zip [0 ..] prog }

loadProgram :: [Word16] -> Machine
loadProgram prog = case loadProgramChecked prog of
  Right m -> m
  Left _  -> initMachine { trap = True, halted = True }

writeReg :: Int -> Word32 -> Array Int Word32 -> Array Int Word32
writeReg 0 _ rs = rs
writeReg d v rs = rs // [(d, v)]

summary :: Machine -> String
summary m =
  "pc=" ++ show (pc m)
  ++ " halted=" ++ show (halted m)
  ++ " trap=" ++ show (trap m)
  ++ " regs=" ++ show [ (i, regs m ! i) | i <- [0 .. 15], regs m ! i /= 0 ]

--------------------------------------------------------------------------------
-- Execution cycle (spec section 3)
--------------------------------------------------------------------------------

step :: Machine -> Machine
step m
  | halted m = m
  | otherwise =
      let w = mem m ! pc m
          pc1 = pc m + 1
          m1 = m { pc = pc1 }
      in exec (decode w) m1

exec :: Instr -> Machine -> Machine
exec i m = case i of
  Nand d x y ->
    m { regs = writeReg d (nand32 (regs m ! x) (regs m ! y)) (regs m) }
  Halt ->
    m { halted = True }
  Load d x im ->
    let addr = fromIntegral (regs m ! x) + im :: Int
    in if addr < 0 || addr > 65535
       then m { trap = True, halted = True }
       else m { regs = writeReg d (fromIntegral (mem m ! fromIntegral addr)) (regs m) }
  Store d x im ->
    let addr = fromIntegral (regs m ! x) + im :: Int
    in if addr < 0 || addr > 65535
       then m { trap = True, halted = True }
       else m { mem = mem m // [(fromIntegral addr, fromIntegral (regs m ! d))] }
  Ldi d im ->
    m { regs = writeReg d (fromIntegral im) (regs m) }
  Jmp x ->
    m { pc = fromIntegral (regs m ! x) }
  Jz d x ->
    if regs m ! d == 0
    then m { pc = fromIntegral (regs m ! x) }
    else m
  Invalid _ _ _ _ ->
    m { trap = True, halted = True }

-- Run until halted or the step budget is spent. Returns final machine
-- and the number of steps executed.
runBounded :: Int -> Machine -> (Machine, Int)
runBounded budget m = go budget m 0
  where
    go 0 cur n = (cur, n)
    go k cur n
      | halted cur = (cur, n)
      | otherwise = go (k - 1) (step cur) (n + 1)

--------------------------------------------------------------------------------
-- Binary format: little-endian words, no header
--------------------------------------------------------------------------------

toBytesLE :: [Word16] -> [Word8]
toBytesLE = concatMap (\w -> [fromIntegral w, fromIntegral (w `shiftR` 8)])

fromBytesLE :: [Word8] -> Either String [Word16]
fromBytesLE [] = Right []
fromBytesLE [_] = Left "odd byte count"
fromBytesLE (lo : hi : rest) =
  (fromIntegral lo .|. (fromIntegral hi `shiftL` 8) :) <$> fromBytesLE rest

--------------------------------------------------------------------------------
-- Assembler (text -> binary)
--------------------------------------------------------------------------------

assemble :: String -> Either String [Word16]
assemble src = go (zip [1 :: Int ..] (lines src)) [] []
  where
    go [] _ acc = Right (reverse acc)
    go ((ln, raw) : rest) labels acc =
      let line = trim (stripComment raw)
      in if null line
         then go rest labels acc
         else if last line == ':'
           then let name = trim (init line)
                in if null name
                   then Left ("line " ++ show ln ++ ": empty label")
                   else go rest ((name, length acc) : labels) acc
           else case parseInstr ln line of
             Left e -> Left e
             Right w -> go rest labels (w : acc)

stripComment :: String -> String
stripComment = takeWhile (\c -> c /= ';' && c /= '#')

trim :: String -> String
trim = reverse . dropWhile isSpace . reverse . dropWhile isSpace

parseInstr :: Int -> String -> Either String Word16
parseInstr ln line =
  let toks = words (map (\c -> if c == ',' then ' ' else c) line)
  in case toks of
    [] -> Left ("line " ++ show ln ++ ": empty instruction")
    (mn : args) -> case map toLower mn of
      "nand"  -> need3 ln args $ \d x y ->
        Nand <$> parseReg ln d <*> parseReg ln x <*> parseReg ln y
      "halt"  -> need0 ln args Halt
      "load"  -> need3 ln args $ \d x im ->
        Load <$> parseReg ln d <*> parseReg ln x <*> parseImm ln im 0 15
      "store" -> need3 ln args $ \d x im ->
        Store <$> parseReg ln d <*> parseReg ln x <*> parseImm ln im 0 15
      "ldi"   -> need2 ln args $ \d im ->
        Ldi <$> parseReg ln d <*> parseImm ln im 0 255
      "jmp"   -> need1 ln args $ \x ->
        Jmp <$> parseReg ln x
      "jz"    -> need2 ln args $ \d x ->
        Jz <$> parseReg ln d <*> parseReg ln x
      _       -> Left ("line " ++ show ln ++ ": unknown mnemonic " ++ mn)
  where
    need0 l as v = if null as then Right (encode v)
      else Left ("line " ++ show l ++ ": halt takes no operands")
    need1 l as f = case as of
      [x] -> encode <$> f x
      _   -> Left ("line " ++ show l ++ ": expected 1 operand")
    need2 l as f = case as of
      [x, y] -> encode <$> f x y
      _      -> Left ("line " ++ show l ++ ": expected 2 operands")
    need3 l as f = case as of
      [x, y, z] -> encode <$> f x y z
      _         -> Left ("line " ++ show l ++ ": expected 3 operands")

parseReg :: Int -> String -> Either String Int
parseReg ln s
  | map toLower s == "zero" = Right 0
  | "r" `isPrefixOf` map toLower s =
      case reads (drop 1 s) :: [(Int, String)] of
        [(n, "")] | n >= 0 && n <= 15 -> Right n
        _ -> Left ("line " ++ show ln ++ ": bad register " ++ s)
  | otherwise = Left ("line " ++ show ln ++ ": bad register " ++ s)

parseImm :: Int -> String -> Int -> Int -> Either String Int
parseImm ln s lo hi =
  let v = if "0x" `isPrefixOf` map toLower s
          then case readHex (drop 2 s) of
            [(n, "")] -> Just n
            _ -> Nothing
          else case reads s :: [(Int, String)] of
            [(n, "")] -> Just n
            _ -> Nothing
  in case v of
    Just n | n >= lo && n <= hi -> Right n
    _ -> Left ("line " ++ show ln ++ ": bad immediate " ++ s
               ++ " (expected " ++ show lo ++ ".." ++ show hi ++ ")")

-- Keep showHex referenced (used by golden-file tooling in tests).
_hex :: Word16 -> String
_hex w = showHex w ""
