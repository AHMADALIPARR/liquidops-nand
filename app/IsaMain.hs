-- SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
-- Licensing: see LICENSES/LicenseRef-Sovereign-Leviathan-SL-AGPL3-001.txt; preserve existing contributor notices.

-- Conformance driver for LiquidOps.ISA (not part of the spec).
-- Prints PASS/FAIL per check and exits non-zero on any failure.
module Main (main) where

import qualified Data.Array as A
import Data.Bits ((.|.), shiftL)
import qualified Data.ByteString as BS
import Data.Word (Word8, Word16, Word32)
import LiquidOps.ISA
import System.Exit (exitFailure, exitSuccess)

type Check = (String, Bool)

runChecks :: [Check] -> IO ()
runChecks cs = do
  mapM_ (\(n, ok) -> putStrLn ((if ok then "PASS " else "FAIL ") ++ n)) cs
  let bad = [n | (n, ok) <- cs, not ok]
  putStrLn ("checks: " ++ show (length cs - length bad) ++ "/"
            ++ show (length cs) ++ " passed")
  if null bad then exitSuccess else exitFailure

bools :: [Bool]
bools = [False, True]

main :: IO ()
main = do
  golden02 <- readGolden "tests/golden/02-ldi-nand-halt.bin"
  golden03 <- readGolden "tests/golden/03-not-zero.bin"
  golden04 <- readGolden "tests/golden/04-load-store.bin"
  golden05 <- readGolden "tests/golden/05-jz.bin"
  golden01 <- readGolden "tests/golden/01-halt.bin"
  let checks =
        [ ("nand truth table 00->1", nandBit False False)
        , ("nand truth table 01->1", nandBit False True)
        , ("nand truth table 10->1", nandBit True False)
        , ("nand truth table 11->0", not (nandBit True True))
        , ("derived NOT == not", all (\x -> notB x == not x) bools)
        , ("derived AND == (&&)", all (\(x, y) -> andB x y == (x && y)) pairs)
        , ("derived OR == (||)", all (\(x, y) -> orB x y == (x || y)) pairs)
        , ("derived NOR == not (||)", all (\(x, y) -> norB x y == not (x || y)) pairs)
        , ("derived XOR == (/=)", all (\(x, y) -> xorB x y == (x /= y)) pairs)
        , ("derived MUX", all (\(s, x, y) -> muxB s x y == (if s then y else x)) triples)
        , ("encode/decode round-trip, canonical words only (unused fields zero)",
            all (\w -> encode (decode w) == w) canonicalWords)
        , ("decode/encode round-trip defined ops",
            all (\i -> decode (encode i) == i) sampleInstrs)
        , ("disassemble/assemble round-trip",
            assemble (unlines (map disassemble sampleInstrs))
              == Right (map encode sampleInstrs))
        , ("binary LE round-trip", fromBytesLE (toBytesLE [0x4101, 0x0312, 0x1000])
            == Right [0x4101, 0x0312, 0x1000])
        , ("binary LE odd length rejected", case fromBytesLE [0x01] of
            Left _ -> True; Right _ -> False)
        , ("golden 01 bytes", golden01 == [0x00, 0x10])
        , ("golden 01 halt", runWords [0x1000] == (True, False, 1))
        , ("golden 02 bytes", golden02 == [0x01, 0x41, 0x01, 0x42, 0x12, 0x03, 0x00, 0x10])
        , ("golden 02 run r3=NAND(1,1)=0xFFFFFFFE",
            regAfter (bytesToWords golden02) 3 == 0xFFFFFFFE)
        , ("golden 03 bytes", golden03 == [0x00, 0x41, 0x11, 0x02, 0x00, 0x10])
        , ("golden 03 run r2=NAND(0,0)=0xFFFFFFFF",
            regAfter (bytesToWords golden03) 2 == 0xFFFFFFFF)
        , ("golden 04 bytes", golden04 == [0x05, 0x41, 0x0A, 0x31, 0x0A, 0x22, 0x00, 0x10])
        , ("golden 04 run r2=5 mem[10]=5",
            regAfter (bytesToWords golden04) 2 == 5
            && memAfter (bytesToWords golden04) 10 == 5)
        , ("golden 05 bytes", golden05 == [0x00, 0x41, 0x04, 0x42, 0x20, 0x61, 0x63, 0x43, 0x00, 0x10])
        , ("golden 05 jz skips ldi r3,99",
            regAfter (bytesToWords golden05) 3 == 0)
        , ("R0 hard-wired 0 after ldi r0,99",
            regAfter [0x4063, 0x1000] 0 == 0)
        , ("LDI imm8 concat 0xAB=171",
            regAfter [0x41AB, 0x1000] 1 == 171)
        , ("invalid opcode 0x7 traps",
            let (m, _) = runBounded 10 (loadProgram [0x7000])
            in trapOf m && haltedOf m)
        , ("assembler rejects bad register",
            case assemble "nand r16, r0, r0" of Left _ -> True; Right _ -> False)
        , ("assembler rejects imm4 16",
            case assemble "load r1, r0, 16" of Left _ -> True; Right _ -> False)
        ]
  runChecks checks
  where
    pairs = [(x, y) | x <- bools, y <- bools]
    triples = [(s, x, y) | s <- bools, x <- bools, y <- bools]
    sampleInstrs =
      [ Nand 3 1 2, Halt, Load 2 0 10, Store 1 0 10
      , Ldi 1 171, Jmp 2, Jz 1 2
      ]
    -- Canonical words: every field combination where unused fields are 0.
    -- Non-canonical words (e.g. HALT with junk in DST/A/B) decode to the
    -- same Instr per the spec decoder, so encode(decode(w)) == w holds
    -- only on canonical words, exactly as the spec states it.
    canonicalWords =
      [ fromIntegral ((o `shiftL` 12) .|. (d `shiftL` 8) .|. (x `shiftL` 4) .|. y)
      | o <- [0 .. 15] :: [Int], d <- [0 .. 15] :: [Int]
      , x <- [0 .. 15] :: [Int], y <- [0 .. 15] :: [Int]
      , canonical o d x y
      ] :: [Word16]
      where
        canonical o _ _ _ | o == 0 || o == 2 || o == 3 || o == 4 = True
        canonical 1 0 0 0 = True
        canonical 5 0 _ 0 = True
        canonical 6 _ _ 0 = True
        canonical o _ _ _ | o >= 7 = True
        canonical _ _ _ _ = False

readGolden :: FilePath -> IO [Word8]
readGolden p = BS.unpack <$> BS.readFile p

bytesToWords :: [Word8] -> [Word16]
bytesToWords bs = case fromBytesLE bs of
  Right ws -> ws
  Left e -> error e

runWords :: [Word16] -> (Bool, Bool, Int)
runWords ws =
  let (m, n) = runBounded 1000 (loadProgram ws)
  in (haltedOf m, trapOf m, n)

regAfter :: [Word16] -> Int -> Word32
regAfter ws r =
  let (m, _) = runBounded 1000 (loadProgram ws)
  in regsOf m A.! r

memAfter :: [Word16] -> Word16 -> Word16
memAfter ws addr =
  let (m, _) = runBounded 1000 (loadProgram ws)
  in memOf m A.! addr
