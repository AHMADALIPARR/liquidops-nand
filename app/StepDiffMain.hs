-- SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
-- nand-stepdiff-run: print the full machine state after every step,
-- in the exact format of native/nand_stepdiff.c, so the two transcripts
-- can be diffed byte for byte. Usage: nand-stepdiff-run <file.bin>
-- [max-steps]. One line per state, step 0 = after load:
--   step=<n> pc=<pc> halted=<0/1> trap=<0/1>
--   regs=<r0..r15, 8 lowercase hex each, comma-separated>
--   memhash=<16 lowercase hex, FNV-1a 64-bit over all 65536 cells,
--            low byte then high byte per cell, address order>
--   changed=<addr:value,... | ->  (cells differing from the previous
--            printed state; addr decimal, value 4 lowercase hex)
module Main (main) where

import Data.Array (Array, (!))
import Data.Bits (shiftR, xor, (.&.))
import qualified Data.ByteString as BS
import Data.List (intercalate)
import Data.Word (Word16, Word64)
import qualified LiquidOps.ISA as ISA
import Numeric (showHex)
import System.Environment (getArgs)
import System.Exit (die)

-- FNV-1a 64-bit: offset basis 14695981039346656037, prime 1099511628211.
-- Word64 arithmetic wraps mod 2^64, matching C uint64_t.
memhash :: Array Word16 Word16 -> Word64
memhash mem = foldl stepCell (14695981039346656037 :: Word64) ([0 .. 65535] :: [Int])
  where
    fnvPrime :: Word64
    fnvPrime = 1099511628211
    stepCell h i =
      let c = mem ! fromIntegral i :: Word16
          h1 = ((h `xor` fromIntegral (c .&. 0xFF)) * fnvPrime)
          h2 = ((h1 `xor` fromIntegral ((c `shiftR` 8) .&. 0xFF)) * fnvPrime)
      in h2

hexPad :: (Integral a) => Int -> a -> String
hexPad n v = let s = showHex v "" in replicate (n - length s) '0' ++ s

printState :: ISA.Machine -> Int -> Array Word16 Word16 -> IO ()
printState m step prev = do
  let regs = ISA.regsOf m
      mem = ISA.memOf m
      regStr = intercalate "," [hexPad 8 (regs ! r) | r <- [0 .. 15]]
      changed = [(i, mem ! fromIntegral i)
                | i <- ([0 .. 65535] :: [Int])
                , mem ! fromIntegral i /= prev ! fromIntegral i]
      changedStr = if null changed
        then "-"
        else intercalate "," [show i ++ ":" ++ hexPad 4 v | (i, v) <- changed]
  putStrLn ("step=" ++ show step
    ++ " pc=" ++ show (ISA.pcOf m)
    ++ " halted=" ++ (if ISA.haltedOf m then "1" else "0")
    ++ " trap=" ++ (if ISA.trapOf m then "1" else "0")
    ++ " regs=" ++ regStr
    ++ " memhash=" ++ hexPad 16 (memhash mem)
    ++ " changed=" ++ changedStr)

run :: ISA.Machine -> Array Word16 Word16 -> Int -> Int -> IO ()
run m prev step maxSteps = do
  printState m step prev
  if ISA.haltedOf m || step >= maxSteps
    then return ()
    else run (ISA.step m) (ISA.memOf m) (step + 1) maxSteps

main :: IO ()
main = do
  args <- getArgs
  case args of
    [] -> die "usage: nand-stepdiff-run <file.bin> [max-steps]"
    (path : rest) -> do
      let maxSteps = case rest of
            (s : _) -> read s
            [] -> 10000
      bytes <- BS.unpack <$> BS.readFile path
      words_ <- case ISA.fromBytesLE bytes of
        Left e -> die ("nand-stepdiff-run: " ++ e)
        Right ws -> return ws
      let m0 = ISA.loadProgram words_
          zeroMem = ISA.memOf ISA.initMachine
      run m0 zeroMem 0 maxSteps
