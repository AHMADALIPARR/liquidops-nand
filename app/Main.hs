-- SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
-- Licensing: see LICENSES/LicenseRef-Sovereign-Leviathan-SL-AGPL3-001.txt; preserve existing contributor notices.

-- Driver only (not part of the dropped kernel): exercises the
-- exported NAND surface and prints raw output.
-- Expr constructors are not exported by LiquidOps.NAND, so the
-- compileKernel/normalize path is exercised separately via GHCi
-- loading the module file directly (see run-ghci.txt).
module Main (main) where

import LiquidOps.NAND

main :: IO ()
main = do
  putStrLn "exampleNAND:"
  print exampleNAND
  putStrLn $ "nandSize exampleNAND = " ++ show (nandSize exampleNAND)
  putStrLn $ "walkNAND exampleNAND = " ++ show (walkNAND exampleNAND)
  putStrLn $ "nandTrue = " ++ show nandTrue
  putStrLn $ "nandFalse = " ++ show nandFalse
  putStrLn $ "nandNot (NInput (Reg 0)) = " ++ show (nandNot (NInput (Reg 0)))
  putStrLn $ "nandOr (NInput (Reg 0)) (NInput (Reg 1)) = " ++ show (nandOr (NInput (Reg 0)) (NInput (Reg 1)))
  putStrLn $ "nandImp (NInput (Reg 0)) (NInput (Reg 1)) = " ++ show (nandImp (NInput (Reg 0)) (NInput (Reg 1)))
  putStrLn $ "lowerNAND exampleNAND = " ++ show (lowerNAND exampleNAND (LowerState 0 0 []))
  putStrLn $ "exampleKernel needs an Expr (not exported) -- see GHCi run"
  putStrLn "DONE"
