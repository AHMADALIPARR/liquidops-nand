-- SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
-- Licensing: see LICENSES/LicenseRef-Sovereign-Leviathan-SL-AGPL3-001.txt; preserve existing contributor notices.

-- | Executable checks for the nandsharp-vm FSL refinement specification
-- (spec/nandsharp-vm.fsl, user-supplied). Each FSL declaration becomes a
-- pure predicate here, so the spec can be run against the real machines
-- instead of only read.
--
-- FSL declarations covered:
--
--   * constants MEM_SIZE = 65536, REG_COUNT = 16, WORD_BITS = 16
--   * RegId: 0 <= r < 16; Bit: v = 0 or 1; Addr: 0 <= a < 65536
--   * invariants r0_zero, pc_in_bounds, mem_wellformed
--   * addr_add(base, imm): requires 0 <= imm < 16;
--     ensures result = (base + imm) mod 65536
--   * Load: dst/a are RegId, imm < 16, assigns reg[dst],
--     (dst = 0) ==> reg[0] = 0
--   * Store: assigns mem[addr_add(reg[a], imm)]
--   * linear_index(base, shape, idxs): requires lengths equal, every
--     idx < shape[i], product(shape) > 0; returns
--     base + sum(idxs[i] * stride(shape, i)) and < base + product(shape)
--
-- KNOWN DIVERGENCE (registered, not silently resolved): FSL `addr_add`
-- WRAPS modulo 65536, while the ISA execution cycle (spec section 3) TRAPS
-- on an out-of-range memory access and leaves the target unchanged, and
-- both the Haskell and C VMs implement the trap. The ISA spec section 4
-- allows either choice ("wrap or trap (implementation chooses trap)"),
-- so the two supplied specs disagree on which choice this machine makes.
-- `addrAddConflict` detects exactly the cases where they differ. Which
-- one the machine admits is Ahmad's call; until then the VM keeps the
-- trap and the FSL layer keeps the wrap, and the conflict stays open.
module LiquidOps.FSL
  ( memSize
  , regCount
  , wordBits
  , isRegId
  , isBit
  , isAddr
  , fslAddrAdd
  , addrAddConflict
  , linearIndex
  , checkLoadFields
  , checkStoreFields
  , checkInvariants
  , FslViolation(..)
  ) where

import Data.Array (Array, (!), bounds)
import Data.Word (Word16, Word32)

import qualified LiquidOps.ISA as ISA

-- | FSL constants.
memSize :: Int
memSize = 65536

regCount :: Int
regCount = 16

wordBits :: Int
wordBits = 16

-- | RegId refinement: 0 <= r < REG_COUNT.
isRegId :: Int -> Bool
isRegId r = 0 <= r && r < regCount

-- | Bit refinement: v = 0 or 1.
isBit :: Word32 -> Bool
isBit v = v == 0 || v == 1

-- | Addr refinement: 0 <= a < MEM_SIZE.
isAddr :: Word32 -> Bool
isAddr a = a < fromIntegral memSize

-- | FSL addr_add: requires 0 <= imm < 16; ensures (base + imm) mod 65536.
-- Left when the precondition fails; Right with the wrapped address.
fslAddrAdd :: Word32 -> Int -> Either String Word32
fslAddrAdd base imm
  | imm < 0 || imm >= 16 = Left ("addr_add precondition failed: imm = " ++ show imm ++ " (requires 0 <= imm < 16)")
  | otherwise = Right ((base + fromIntegral imm) `mod` fromIntegral memSize)

-- | The wrap-vs-trap divergence, detected exactly. For a base register
-- value and an immediate, returns Just (wrapped address) when the FSL
-- wrap and the VM trap disagree (base + imm >= 65536), Nothing when they
-- agree (the address is in range either way).
addrAddConflict :: Word32 -> Int -> Maybe Word32
addrAddConflict base imm
  | imm < 0 || imm >= 16 = Nothing  -- precondition failure, not a divergence
  | base + fromIntegral imm >= fromIntegral memSize =
      Just ((base + fromIntegral imm) `mod` fromIntegral memSize)
  | otherwise = Nothing

-- | Row-major stride of axis i: product of the dimensions after i.
stride :: [Int] -> Int -> Int
stride shape i = product (drop (i + 1) shape)

-- | FSL linear_index. Left when a precondition fails; Right with the
-- address, which the ensures also bound below base + product(shape).
linearIndex :: Word32 -> [Int] -> [Int] -> Either String Word32
linearIndex base shape idxs
  | length idxs /= length shape =
      Left ("linear_index precondition failed: length(idxs) = " ++ show (length idxs) ++ " /= length(shape) = " ++ show (length shape))
  | any (<= 0) shape =
      Left "linear_index precondition failed: product(shape) must be > 0"
  | or (zipWith (>=) idxs shape) =
      Left "linear_index precondition failed: some idxs[i] >= shape[i]"
  | otherwise =
      let result = base + fromIntegral (sum (zipWith (*) idxs (map (stride shape) [0 .. length shape - 1])))
      in if result < base + fromIntegral (product shape)
           then Right result
           else Left "linear_index ensures failed: result >= base + product(shape)"

-- | Load field checks: dst and a are RegId, imm < 16.
checkLoadFields :: Int -> Int -> Int -> Either String ()
checkLoadFields dst a imm
  | not (isRegId dst) = Left ("Load field dst is not a RegId: " ++ show dst)
  | not (isRegId a)   = Left ("Load field a is not a RegId: " ++ show a)
  | imm < 0 || imm >= 16 = Left ("Load field imm out of range: " ++ show imm)
  | otherwise = Right ()

-- | Store field checks: dst and a are RegId, imm < 16.
checkStoreFields :: Int -> Int -> Int -> Either String ()
checkStoreFields dst a imm
  | not (isRegId dst) = Left ("Store field dst is not a RegId: " ++ show dst)
  | not (isRegId a)   = Left ("Store field a is not a RegId: " ++ show a)
  | imm < 0 || imm >= 16 = Left ("Store field imm out of range: " ++ show imm)
  | otherwise = Right ()

-- | An FSL invariant violation, named after the FSL declaration.
data FslViolation
  = R0Zero { violReg0 :: Word32 }
  | PcOutOfBounds { violPc :: Word16 }
  | MemNotWellformed { violAddr :: Int, violCell :: Word32 }
  deriving (Eq, Show)

-- | Check the three state invariants on one machine state:
-- r0_zero (reg[0] = 0), pc_in_bounds (0 <= pc < 65536), mem_wellformed
-- (every cell <= 0xFFFF). mem_wellformed is vacuous-by-type for Word16
-- cells; the check still runs over every cell and says so by returning
-- no violation.
checkInvariants :: ISA.Machine -> [FslViolation]
checkInvariants m =
  let r0v = if ISA.regsOf m ! 0 == 0 then [] else [R0Zero (ISA.regsOf m ! 0)]
      -- pc is Word16, so 0 <= pc < 65536 holds by type; keep the check
      -- explicit so a future wider pc cannot slip past it silently.
      pcv = if fromIntegral (ISA.pcOf m) < memSize then [] else [PcOutOfBounds (ISA.pcOf m)]
      mem :: Array Word16 Word16
      mem = ISA.memOf m
      (lo, hi) = bounds mem
      memv = [ MemNotWellformed (fromIntegral a) (fromIntegral (mem ! a))
             | a <- [lo .. hi], fromIntegral (mem ! a) > (0xFFFF :: Word32) ]
  in r0v ++ pcv ++ memv
