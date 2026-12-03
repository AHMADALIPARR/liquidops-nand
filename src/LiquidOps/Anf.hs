-- SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
-- Algebraic normal form over GF(2): the first symbolic alternative to
-- brute-force enumeration (PH11D item 3). A Boolean function is a
-- XOR-sum of monomials; each monomial is a set of variable indices
-- (AND of distinct variables, x^2 = x). The form is canonical, so
-- equality of two ANF values IS equivalence of the two functions --
-- no enumeration, no 20-variable ceiling. NAND(a, b) = 1 + a*b.
-- Blow-up is possible for some functions (ANF size can grow
-- exponentially); the form is exact wherever it is computed, and a
-- computation that cannot finish is reported, never approximated.
module LiquidOps.Anf
  ( Anf(..)
  , anfConst
  , anfVar
  , anfXor
  , anfAnd
  , anfNot
  , anfNand
  , anfOr
  , anfEval
  , anfVars
  , sboolToAnf
  , verifyAnfEq
  ) where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified LiquidOps.Symbolic as Sym

-- XOR-sum of monomials. The empty monomial is the constant 1.
newtype Anf = Anf (Set.Set (Set.Set Int))
  deriving (Eq, Show)

anfConst :: Bool -> Anf
anfConst False = Anf Set.empty
anfConst True = Anf (Set.singleton Set.empty)

anfVar :: Int -> Anf
anfVar i = Anf (Set.singleton (Set.singleton i))

-- XOR is symmetric difference of the monomial sets (x + x = 0).
anfXor :: Anf -> Anf -> Anf
anfXor (Anf a) (Anf b) =
  Anf (Set.union (a Set.\\ b) (b Set.\\ a))

-- AND is the distributive product: every pair of monomials multiplies
-- (union of variable sets, x^2 = x), like terms cancel (x + x = 0).
anfAnd :: Anf -> Anf -> Anf
anfAnd (Anf a) (Anf b) =
  foldr toggle (Anf Set.empty)
    [Set.union m1 m2 | m1 <- Set.toList a, m2 <- Set.toList b]
  where
    toggle m (Anf s)
      | m `Set.member` s = Anf (Set.delete m s)
      | otherwise = Anf (Set.insert m s)

anfNot :: Anf -> Anf
anfNot x = anfXor (anfConst True) x

anfNand :: Anf -> Anf -> Anf
anfNand a b = anfNot (anfAnd a b)

anfOr :: Anf -> Anf -> Anf
anfOr a b = anfNand (anfNot a) (anfNot b)

anfEval :: (Int -> Bool) -> Anf -> Bool
anfEval env (Anf ms) =
  foldr (/=) False
    [foldr (&&) True [env i | i <- Set.toList m] | m <- Set.toList ms]

anfVars :: Anf -> [Int]
anfVars (Anf ms) = Set.toList (Set.unions (Set.toList ms))

-- Convert a symbolic boolean to ANF under a shared variable map.
-- SOr uses a | b = a + b + a*b; SNand uses nand(a, b) = 1 + a*b.
sboolToAnf :: Sym.SBool -> Map.Map String Int -> Anf
sboolToAnf e varMap = case e of
  Sym.SConst b -> anfConst b
  Sym.SVar v -> case Map.lookup v varMap of
    Just i -> anfVar i
    Nothing -> error "sboolToAnf: unmapped variable"
  Sym.SNot x -> anfNot (sboolToAnf x varMap)
  Sym.SAnd x y -> anfAnd (sboolToAnf x varMap) (sboolToAnf y varMap)
  Sym.SOr x y ->
    let a = sboolToAnf x varMap
        b = sboolToAnf y varMap
    in anfXor a (anfXor b (anfAnd a b))
  Sym.SNand x y -> anfNand (sboolToAnf x varMap) (sboolToAnf y varMap)

-- Exact equivalence of two symbolic booleans by ANF canonical form.
-- No enumeration: the 20-variable ceiling does not apply.
verifyAnfEq :: Sym.SBool -> Sym.SBool -> Bool
verifyAnfEq x y =
  let vs = Sym.varsS x ++ Sym.varsS y
      varMap = Map.fromList (zip vs [0 ..])
  in sboolToAnf x varMap == sboolToAnf y varMap
