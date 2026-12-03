-- SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
-- Licensing: see LICENSES/LicenseRef-Sovereign-Leviathan-SL-AGPL3-001.txt; preserve existing contributor notices.

-- | NAND# language: parser, type checker, evaluator, and lowering to the
-- NAND ISA, per spec/nandsharp-language.txt (user-supplied grammar).
--
-- Design rule: every NAND# expression in the bounded subset reduces through
-- finite pure transformations to a finite NAND ISA sequence, and
-- EVAL(e) = EXECUTE(LOWER(e)).
--
-- Conventions fixed by this module (the grammar leaves them open):
--
--   * Bool values ride on bit 0 of a 32-bit register. The machine NAND is
--     bitwise, so bit 0 of NAND(a,b) is the language NAND of bit 0 of a and
--     bit 0 of b; all other bits are unspecified. Reading a result back
--     therefore reads bit 0 only. `assert` normalises its check to 0/1
--     (AND with 1) before JZ, because JZ tests the whole register.
--   * Prefix operators take their arguments as `parseUnary` (the next
--     operand, itself possibly a prefix application); the infix `nand`
--     chains left-associatively at the outer level. Parentheses disambiguate
--     everything else.
--   * `reduce nand e` is a left fold of NAND over the row-major leaves.
--   * An integer literal is a Bool only for 0 and 1. Any other number in
--     expression position is a type error (the type system has no Int).
--   * Lowered values are register-resident: scalars in one register,
--     arrays element-wise in registers, row-major. `emit` leaves the result
--     in its registers; the final machine register state IS the output.
--     Load/Store are not emitted by this bounded lowering (no memory-backed
--     arrays yet: addresses need NAND-built address registers; that is a
--     future extension, not a silent omission).
--   * Register allocation is linear-scan-like over the expression tree:
--     let-bound registers are pinned live to the end of the program,
--     temporaries are freed after their parent's last use. r0 is reserved
--     (hard-wired 0); r1..r15 are the pool. Exceeding it is a lowering
--     error, never a silent spill.
--   * `assert e` lowers to: AND-reduce e to a scalar, normalise to 0/1,
--     LDI the trap address, JZ to the trap word (0x7000, invalid opcode)
--     when the check is 0. The trap word is appended after Halt. The trap
--     address must fit in an LDI imm8, so assert-bearing programs must be
--     under 256 words.
module LiquidOps.NANDSharp
  ( Token(..)
  , lexNSharp
  , Expr(..)
  , Item(..)
  , Program
  , parseProgram
  , NType(..)
  , NValue(..)
  , shapeOfType
  , numElemsType
  , typeOfValue
  , typeOfExpr
  , evalExpr
  , Placed(..)
  , Lowered(..)
  , lowerProgram
  , readPlaced
  , boolBit
  ) where

import Data.Array ((!))
import Data.Bits ((.&.))
import Data.Char (isAlpha, isAlphaNum, isDigit, isSpace)
import Data.List (foldl')
import Data.Word (Word32)

import qualified LiquidOps.ISA as ISA

-- ---------------------------------------------------------------------------
-- Lexer
-- ---------------------------------------------------------------------------

data Token
  = TLet | TEmit | TAssert
  | TNot | TAnd | TOr | TXor | TMux | TReshape | TTranspose | TReduce | TNand
  | TIdent String
  | TNum Integer
  | TEq | TLParen | TRParen | TLBracket | TRBracket | TComma
  deriving (Eq, Show)

type TokPos = (Token, Int)

-- | Lex NAND# source. Left on the first bad character.
lexNSharp :: String -> Either String [TokPos]
lexNSharp = go 1
  where
    go _ [] = Right []
    go ln (c:cs)
      | isSpace c = go (if c == '\n' then ln + 1 else ln) cs
      | isAlpha c =
          let (w, rest) = span (\x -> isAlphaNum x || x == '_') (c:cs)
              tok = case w of
                "let"       -> TLet
                "emit"      -> TEmit
                "assert"    -> TAssert
                "not"       -> TNot
                "and"       -> TAnd
                "or"        -> TOr
                "xor"       -> TXor
                "mux"       -> TMux
                "reshape"   -> TReshape
                "transpose" -> TTranspose
                "reduce"    -> TReduce
                "nand"      -> TNand
                _           -> TIdent w
          in ((tok, ln) :) <$> go ln rest
      | isDigit c =
          let (ds, rest) = span isDigit (c:cs)
          in ((TNum (read ds), ln) :) <$> go ln rest
      | c == '='  = ((TEq, ln) :) <$> go ln cs
      | c == '('  = ((TLParen, ln) :) <$> go ln cs
      | c == ')'  = ((TRParen, ln) :) <$> go ln cs
      | c == '['  = ((TLBracket, ln) :) <$> go ln cs
      | c == ']'  = ((TRBracket, ln) :) <$> go ln cs
      | c == ','  = ((TComma, ln) :) <$> go ln cs
      | otherwise = Left ("lexer: unexpected character '" ++ [c] ++ "' at line " ++ show ln)

-- ---------------------------------------------------------------------------
-- AST and parser
-- ---------------------------------------------------------------------------

data Expr
  = ELit Integer
  | EVar String
  | EArray [Expr]
  | ENand Expr Expr
  | ENot Expr
  | EAnd Expr Expr
  | EOr Expr Expr
  | EXor Expr Expr
  | EMux Expr Expr Expr
  | EReshape Expr [Int]
  | ETranspose Expr
  | EReduce Expr
  deriving (Eq, Show)

data Item
  = LetDef String Expr
  | Emit Expr
  | Assert Expr
  deriving (Eq, Show)

type Program = [Item]

newtype Parser a = Parser { runParser :: [TokPos] -> Either String (a, [TokPos]) }

instance Functor Parser where
  fmap f (Parser p) = Parser $ \ts -> case p ts of
    Left e        -> Left e
    Right (a, r)  -> Right (f a, r)

instance Applicative Parser where
  pure a = Parser $ \ts -> Right (a, ts)
  Parser pf <*> Parser pa = Parser $ \ts -> case pf ts of
    Left e       -> Left e
    Right (f, r) -> case pa r of
      Left e        -> Left e
      Right (a, r') -> Right (f a, r')

instance Monad Parser where
  Parser p >>= f = Parser $ \ts -> case p ts of
    Left e       -> Left e
    Right (a, r) -> runParser (f a) r

pFail :: String -> Parser a
pFail msg = Parser $ \ts ->
  Left (msg ++ " (near " ++ near ts ++ ")")
  where
    near []          = "end of input"
    near ((t, ln):_) = show t ++ " at line " ++ show ln

peekTok :: Parser (Maybe TokPos)
peekTok = Parser $ \ts -> Right (case ts of [] -> Nothing; (t:_) -> Just t, ts)

expect :: Token -> Parser TokPos
expect want = Parser $ \ts -> case ts of
  ((t, ln):rest) | t == want -> Right ((t, ln), rest)
  _ -> Left ("expected " ++ show want ++ " (near " ++ near ts ++ ")")
  where
    near []          = "end of input"
    near ((t, ln):_) = show t ++ " at line " ++ show ln

-- | Parse a whole program. Left on the first syntax error.
parseProgram :: String -> Either String Program
parseProgram src = do
  toks <- lexNSharp src
  (items, rest) <- runParser parseItems toks
  case rest of
    [] -> Right items
    ((t, ln):_) -> Left ("trailing input: " ++ show t ++ " at line " ++ show ln)
  where
    parseItems :: Parser Program
    parseItems = do
      mt <- peekTok
      case mt of
        Nothing -> pure []
        Just (TLet, _) -> do
          _ <- expect TLet
          name <- expectIdent
          _ <- expect TEq
          e <- parseExpr
          rest <- parseItems
          pure (LetDef name e : rest)
        Just (TEmit, _) -> do
          _ <- expect TEmit
          e <- parseExpr
          rest <- parseItems
          pure (Emit e : rest)
        Just (TAssert, _) -> do
          _ <- expect TAssert
          e <- parseExpr
          rest <- parseItems
          pure (Assert e : rest)
        Just (t, ln) -> pFail ("expected 'let', 'emit' or 'assert', got " ++ show t ++ " at line " ++ show ln)

    expectIdent :: Parser String
    expectIdent = Parser $ \ts -> case ts of
      ((TIdent n, _):rest) -> Right (n, rest)
      ((t, ln):_) -> Left ("expected identifier, got " ++ show t ++ " at line " ++ show ln)
      [] -> Left "expected identifier, got end of input"

-- | expr ::= unary { "nand" unary }  (left-associative)
parseExpr :: Parser Expr
parseExpr = do
  e0 <- parseUnary
  go e0
  where
    go acc = do
      mt <- peekTok
      case mt of
        Just (TNand, _) -> do
          _ <- expect TNand
          rhs <- parseUnary
          go (ENand acc rhs)
        _ -> pure acc

-- | Prefix operators and primaries.
parseUnary :: Parser Expr
parseUnary = do
  mt <- peekTok
  case mt of
    Just (TNot, _) -> expect TNot >> (ENot <$> parseUnary)
    Just (TAnd, _) -> expect TAnd >> (EAnd <$> parseUnary <*> parseUnary)
    Just (TOr, _) -> expect TOr >> (EOr <$> parseUnary <*> parseUnary)
    Just (TXor, _) -> expect TXor >> (EXor <$> parseUnary <*> parseUnary)
    Just (TMux, _) -> expect TMux >> (EMux <$> parseUnary <*> parseUnary <*> parseUnary)
    Just (TReshape, _) -> do
      _ <- expect TReshape
      e <- parseUnary
      sh <- parseShape
      pure (EReshape e sh)
    Just (TTranspose, _) -> expect TTranspose >> (ETranspose <$> parseUnary)
    Just (TReduce, _) -> do
      _ <- expect TReduce
      _ <- expect TNand
      EReduce <$> parseUnary
    _ -> parsePrimary

parseShape :: Parser [Int]
parseShape = do
  _ <- expect TLParen
  n0 <- expectNum
  ns <- goNums
  _ <- expect TRParen
  pure (n0 : ns)
  where
    goNums = do
      mt <- peekTok
      case mt of
        Just (TComma, _) -> do
          _ <- expect TComma
          n <- expectNum
          rest <- goNums
          pure (n : rest)
        _ -> pure []
    expectNum = Parser $ \ts -> case ts of
      ((TNum n, ln):rest)
        | n >= 0 && n <= fromIntegral (maxBound :: Int) -> Right (fromInteger n, rest)
        | otherwise -> Left ("shape dimension out of range: " ++ show n ++ " at line " ++ show ln)
      ((t, ln):_) -> Left ("expected number in shape, got " ++ show t ++ " at line " ++ show ln)
      [] -> Left "expected number in shape, got end of input"

parsePrimary :: Parser Expr
parsePrimary = do
  mt <- peekTok
  case mt of
    Just (TIdent n, _) -> expect (TIdent n) >> pure (EVar n)
    Just (TNum n, _) -> expect (TNum n) >> pure (ELit n)
    Just (TLParen, _) -> do
      _ <- expect TLParen
      e <- parseExpr
      _ <- expect TRParen
      pure e
    Just (TLBracket, _) -> do
      _ <- expect TLBracket
      e0 <- parseExpr
      es <- goElems
      _ <- expect TRBracket
      pure (EArray (e0 : es))
    Just (t, ln) -> pFail ("expected expression, got " ++ show t ++ " at line " ++ show ln)
    Nothing -> pFail "expected expression, got end of input"
  where
    goElems = do
      mt <- peekTok
      case mt of
        Just (TComma, _) -> do
          _ <- expect TComma
          e <- parseExpr
          rest <- goElems
          pure (e : rest)
        _ -> pure []

-- ---------------------------------------------------------------------------
-- Types and values
-- ---------------------------------------------------------------------------

data NType
  = TBool
  | TArray NType [Int]
  deriving (Eq, Show)

-- | Full shape (all dimensions, outermost first). Scalar = [].
shapeOfType :: NType -> [Int]
shapeOfType TBool = []
shapeOfType (TArray t s) = s ++ shapeOfType t

-- | Number of Bool leaves. Scalar = 1 (product [] = 1).
numElemsType :: NType -> Int
numElemsType = product . shapeOfType

-- | Flat Bool leaves, row-major, plus shape. All values are Bool-leaved.
data NValue
  = VBool Bool
  | VArr [Bool] [Int]
  deriving (Eq, Show)

typeOfValue :: NValue -> NType
typeOfValue (VBool _) = TBool
typeOfValue (VArr _ s) = TArray TBool s

flatBools :: NValue -> [Bool]
flatBools (VBool b) = [b]
flatBools (VArr bs _) = bs

shapeOfValue :: NValue -> [Int]
shapeOfValue (VBool _) = []
shapeOfValue (VArr _ s) = s

-- | Binary-op type rule: identical types, or rank-0 broadcast.
unifyBin :: NType -> NType -> Either String NType
unifyBin t1 t2
  | t1 == t2  = Right t1
  | t1 == TBool = Right t2
  | t2 == TBool = Right t1
  | otherwise = Left ("shape mismatch: " ++ show t1 ++ " vs " ++ show t2)

-- | Static type of an expression. Checks the shape rules; does not run it.
typeOfExpr :: [(String, NType)] -> Expr -> Either String NType
typeOfExpr env expr = case expr of
  ELit n
    | n == 0 || n == 1 -> Right TBool
    | otherwise -> Left ("integer literal " ++ show n ++ " is not a Bool (only 0 and 1 are)")
  EVar x -> case lookup x env of
    Just t  -> Right t
    Nothing -> Left ("unbound identifier: " ++ x)
  EArray [] -> Left "empty array literal"
  EArray (e:es) -> do
    t0 <- typeOfExpr env e
    mapM_ (\e' -> do t' <- typeOfExpr env e'; if t' == t0 then Right () else Left "array literal elements must have identical types") es
    Right (TArray t0 [length (e:es)])
  ENand a b -> do
    ta <- typeOfExpr env a
    tb <- typeOfExpr env b
    unifyBin ta tb
  ENot a -> typeOfExpr env a
  EAnd a b -> do
    ta <- typeOfExpr env a
    tb <- typeOfExpr env b
    unifyBin ta tb
  EOr a b -> do
    ta <- typeOfExpr env a
    tb <- typeOfExpr env b
    unifyBin ta tb
  EXor a b -> do
    ta <- typeOfExpr env a
    tb <- typeOfExpr env b
    unifyBin ta tb
  EMux s a b -> do
    ts <- typeOfExpr env s
    if ts /= TBool
      then Left "mux selector must be a scalar Bool"
      else do
        ta <- typeOfExpr env a
        tb <- typeOfExpr env b
        unifyBin ta tb
  EReshape e sh
    | any (<= 0) sh -> Left "reshape dimensions must all be > 0"
    | otherwise -> do
        t <- typeOfExpr env e
        if numElemsType t == product sh
          then Right (TArray TBool sh)
          else Left ("reshape element count mismatch: " ++ show (numElemsType t) ++ " vs " ++ show (product sh))
  ETranspose e -> do
    t <- typeOfExpr env e
    let sh = shapeOfType t
    if null sh then Left "transpose requires rank >= 1" else Right (TArray TBool (reverse sh))
  EReduce _ -> Right TBool

-- | Direct evaluation per the semantic rules.
evalExpr :: [(String, NValue)] -> Expr -> Either String NValue
evalExpr env expr = case expr of
  ELit n
    | n == 0 -> Right (VBool False)
    | n == 1 -> Right (VBool True)
    | otherwise -> Left ("integer literal " ++ show n ++ " is not a Bool (only 0 and 1 are)")
  EVar x -> case lookup x env of
    Just v  -> Right v
    Nothing -> Left ("unbound identifier: " ++ x)
  EArray [] -> Left "empty array literal"
  EArray (e:es) -> do
    v0 <- evalExpr env e
    vs <- mapM (evalExpr env) es
    let sh0 = shapeOfValue v0
    mapM_ (\v -> if shapeOfValue v == sh0 then Right () else Left "array literal elements must have identical shapes") vs
    Right (VArr (concatMap flatBools (v0:vs)) (length (v0:vs) : sh0))
  ENand a b -> do
    va <- evalExpr env a
    vb <- evalExpr env b
    map2Bin (\x y -> not (x && y)) va vb
  ENot a -> do
    v <- evalExpr env a
    Right (mkVal (shapeOfValue v) (map not (flatBools v)))
  EAnd a b -> do
    va <- evalExpr env a
    vb <- evalExpr env b
    map2Bin (&&) va vb
  EOr a b -> do
    va <- evalExpr env a
    vb <- evalExpr env b
    map2Bin (||) va vb
  EXor a b -> do
    va <- evalExpr env a
    vb <- evalExpr env b
    map2Bin (/=) va vb
  EMux s a b -> do
    vs <- evalExpr env s
    case vs of
      VBool sel -> do
        va <- evalExpr env a
        vb <- evalExpr env b
        let pick x y = if sel then y else x
        case (va, vb) of
          _ | shapeOfValue va == shapeOfValue vb ->
                Right (mkVal (shapeOfValue va) (zipWith pick (flatBools va) (flatBools vb)))
            | null (shapeOfValue va) ->
                Right (mkVal (shapeOfValue vb) (map (pick (head (flatBools va))) (flatBools vb)))
            | null (shapeOfValue vb) ->
                Right (mkVal (shapeOfValue va) (map (\x -> pick x (head (flatBools vb))) (flatBools va)))
            | otherwise -> Left "mux branches must have identical shapes (or broadcast of rank-0)"
      _ -> Left "mux selector must be a scalar Bool"
  EReshape e sh -> do
    v <- evalExpr env e
    let bs = flatBools v
    if length bs == product sh
      then Right (mkVal sh bs)
      else Left ("reshape element count mismatch: " ++ show (length bs) ++ " vs " ++ show (product sh))
  ETranspose e -> do
    v <- evalExpr env e
    let sh = shapeOfValue v
    if null sh then Left "transpose requires rank >= 1"
      else Right (VArr (transposeFlat sh (flatBools v)) (reverse sh))
  EReduce e -> do
    v <- evalExpr env e
    case flatBools v of
      [] -> Left "reduce of an empty value"
      (b:bs) -> Right (VBool (foldl' (\acc x -> not (acc && x)) b bs))

-- | Build a value from a shape and flat leaves. [] shape = scalar.
mkVal :: [Int] -> [Bool] -> NValue
mkVal [] [b] = VBool b
mkVal [] bs  = VArr bs []
mkVal sh bs  = VArr bs sh

-- | Element-wise binary op with rank-0 broadcast.
map2Bin :: (Bool -> Bool -> Bool) -> NValue -> NValue -> Either String NValue
map2Bin f (VBool a) (VBool b) = Right (VBool (f a b))
map2Bin f (VBool a) (VArr bs sh) = Right (VArr (map (f a) bs) sh)
map2Bin f (VArr bs sh) (VBool b) = Right (VArr (map (`f` b) bs) sh)
map2Bin f (VArr as sh1) (VArr bs sh2)
  | sh1 == sh2 = Right (VArr (zipWith f as bs) sh1)
  | otherwise  = Left ("shape mismatch: " ++ show sh1 ++ " vs " ++ show sh2)

-- | Row-major multi-index helpers.
strides :: [Int] -> [Int]
strides sh = [ product (drop (i + 1) sh) | i <- [0 .. length sh - 1] ]

toMulti :: [Int] -> Int -> [Int]
toMulti sh j = go sh j
  where
    go [] _ = []
    go (d:ds) x = let s = product ds in (x `div` s) : go ds (x `mod` s)

fromMulti :: [Int] -> [Int] -> Int
fromMulti sh idx = sum (zipWith (*) idx (strides sh))

-- | Transpose a flat row-major array: reverse the axes.
transposeFlat :: [Int] -> [Bool] -> [Bool]
transposeFlat sh bs =
  let n = product sh
      sh' = reverse sh
  in [ bs !! fromMulti sh (reverse (toMulti sh' j)) | j <- [0 .. n - 1] ]

-- ---------------------------------------------------------------------------
-- Lowering: AST -> typed IR -> scalar NAND graph -> linear-scan regs -> ISA
-- ---------------------------------------------------------------------------

-- | A lowered value: a scalar in one register, or an array element-wise in
-- registers, row-major, with its shape.
data Placed
  = PReg Int
  | PArr [Int] [Int]
  deriving (Eq, Show)

-- | A fully lowered program: ISA instructions, the emit outputs in order,
-- and whether an assert trap block was appended.
data Lowered = Lowered
  { lowInstrs :: [ISA.Instr]
  , lowOutputs :: [(String, NType, Placed)]
  , lowTrapUsed :: Bool
  } deriving (Eq, Show)

-- | Lowering state, threaded explicitly.
data LS = LS
  { lsInstrs :: [ISA.Instr]
  , lsFree :: [Int]      -- free registers, r1..r15
  , lsPinned :: [Int]    -- let-bound registers, never freed
  , lsFixups :: [Int]    -- indices of LDI placeholders holding the trap address
  , lsOutputs :: [(String, NType, Placed)]
  , lsEmitCount :: Int
  }

initLS :: LS
initLS = LS [] [1..15] [] [] [] 0

-- | Allocate one register. Left when the 15-register pool is exhausted.
allocReg :: LS -> Either String (Int, LS)
allocReg ls = case lsFree ls of
  []     -> Left "register pressure exceeds 16 registers (r0 reserved, r1..r15 pool exhausted)"
  (r:rs) -> Right (r, ls { lsFree = rs })

-- | Free a temporary register. Pinned (let-bound) registers and registers
-- already free are left alone, so a double free can never duplicate a
-- register into the pool.
freeReg :: Int -> LS -> LS
freeReg r ls
  | r == 0 = ls
  | r `elem` lsPinned ls = ls
  | r `elem` lsFree ls = ls
  | otherwise = ls { lsFree = r : lsFree ls }

freePlaced :: Placed -> LS -> LS
freePlaced (PReg r) ls = freeReg r ls
freePlaced (PArr rs _) ls = foldr freeReg ls rs

pinPlaced :: Placed -> LS -> LS
pinPlaced (PReg r) ls = ls { lsPinned = r : lsPinned ls }
pinPlaced (PArr rs _) ls = ls { lsPinned = rs ++ lsPinned ls }

emitInstr :: ISA.Instr -> LS -> LS
emitInstr i ls = ls { lsInstrs = lsInstrs ls ++ [i] }

-- | Emit one NAND into a fresh register. Returns the destination register.
nandInto :: Int -> Int -> LS -> Either String (Int, LS)
nandInto ra rb ls = do
  (rd, ls1) <- allocReg ls
  Right (rd, emitInstr (ISA.Nand rd ra rb) ls1)

-- | Emit one NAND reusing `ra` as the destination (reads happen before the
-- write in one instruction). Used by the reduce fold.
nandReuse :: Int -> Int -> LS -> LS
nandReuse ra rb ls = emitInstr (ISA.Nand ra ra rb) ls

-- | Flat registers and shape of a placed value.
flatRegs :: Placed -> ([Int], [Int])
flatRegs (PReg r) = ([r], [])
flatRegs (PArr rs sh) = (rs, sh)

placedType :: Placed -> NType
placedType (PReg _) = TBool
placedType (PArr _ sh) = TArray TBool sh

-- | Lower one expression to a placed value.
lowerExpr :: [(String, Placed)] -> Expr -> LS -> Either String (Placed, LS)
lowerExpr env expr ls = case expr of
  ELit n
    | n == 0 || n == 1 -> do
        (r, ls1) <- allocReg ls
        Right (PReg r, emitInstr (ISA.Ldi r (fromInteger n)) ls1)
    | otherwise -> Left ("integer literal " ++ show n ++ " is not a Bool (only 0 and 1 are)")
  EVar x -> case lookup x env of
    Just p  -> Right (p, ls)
    Nothing -> Left ("unbound identifier: " ++ x)
  EArray [] -> Left "empty array literal"
  EArray (e:es) -> do
    (p0, ls1) <- lowerExpr env e ls
    (ps, ls2) <- lowerMany env es ls1
    let (r0, sh0) = flatRegs p0
        allRegs = r0 ++ concatMap (fst . flatRegs) ps
    if all (\p -> snd (flatRegs p) == sh0) ps
      then Right (PArr allRegs (length (p0:ps) : sh0), ls2)
      else Left "array literal elements must have identical shapes"
  ENand a b -> lowerBin nandElem env a b ls
  EAnd a b -> lowerBin andElem env a b ls
  EOr a b -> lowerBin orElem env a b ls
  EXor a b -> lowerBin xorElem env a b ls
  ENot a -> do
    (p, ls1) <- lowerExpr env a ls
    let (rs, sh) = flatRegs p
    (outs, ls2) <- lowerElems (\r l -> do (t, l1) <- nandInto r r l; Right (t, l1)) rs ls1
    Right (mkPlaced outs sh, freePlaced p ls2)
  EMux s a b -> do
    (ps, ls1) <- lowerExpr env s ls
    case ps of
      PReg rs -> do
        (pa, ls2) <- lowerExpr env a ls1
        (pb, ls3) <- lowerExpr env b ls2
        let (raList, shA) = flatRegs pa
            (rbList, shB) = flatRegs pb
        (raList', rbList') <- broadcastRegs raList shA rbList shB
        (ns, ls4) <- nandInto rs rs ls3
        (outs, ls5) <- lowerElems2 (muxElem rs ns) (zip raList' rbList') ls4
        let ls6 = freeReg ns (freePlaced pa (freePlaced pb ls5))
        Right (mkPlaced outs shA, ls6)
      _ -> Left "mux selector must be a scalar Bool"
  EReshape e sh -> do
    (p, ls1) <- lowerExpr env e ls
    let (rs, _) = flatRegs p
    if length rs == product sh
      then Right (mkPlaced rs sh, ls1)
      else Left ("reshape element count mismatch: " ++ show (length rs) ++ " vs " ++ show (product sh))
  ETranspose e -> do
    (p, ls1) <- lowerExpr env e ls
    let (rs, sh) = flatRegs p
    if null sh then Left "transpose requires rank >= 1"
      else Right (PArr (transposeFlatRegs sh rs) (reverse sh), ls1)
  EReduce e -> do
    (p, ls1) <- lowerExpr env e ls
    let (rs, _) = flatRegs p
    case rs of
      [] -> Left "reduce of an empty value"
      [r] -> Right (PReg r, ls1)
      (r0:rest) -> do
        -- Copy the first element: the fold mutates its accumulator, and
        -- r0 may be a pinned let-bound register that must survive.
        (acc, ls2) <- copyReg r0 ls1
        let ls3 = foldl' (\l r -> freeReg r (nandReuse acc r l)) ls2 rest
        Right (PReg acc, freePlaced p ls3)
  where
    lowerMany :: [(String, Placed)] -> [Expr] -> LS -> Either String ([Placed], LS)
    lowerMany _ [] l = Right ([], l)
    lowerMany e (x:xs) l = do
      (p, l1) <- lowerExpr e x l
      (ps, l2) <- lowerMany e xs l1
      Right (p : ps, l2)

    -- | Lower a list of elements, one output register per element.
    lowerElems :: (Int -> LS -> Either String (Int, LS))
               -> [Int] -> LS -> Either String ([Int], LS)
    lowerElems _ [] l = Right ([], l)
    lowerElems f (r:rs) l = do
      (o, l1) <- f r l
      (os, l2) <- lowerElems f rs l1
      Right (o : os, l2)

    -- | Same, over register pairs (mux branches).
    lowerElems2 :: ((Int, Int) -> LS -> Either String (Int, LS))
                -> [(Int, Int)] -> LS -> Either String ([Int], LS)
    lowerElems2 _ [] l = Right ([], l)
    lowerElems2 f (p:ps) l = do
      (o, l1) <- f p l
      (os, l2) <- lowerElems2 f ps l1
      Right (o : os, l2)

-- | Copy a register's value into a fresh register (double NOT).
copyReg :: Int -> LS -> Either String (Int, LS)
copyReg r ls = do
  (t, ls1) <- nandInto r r ls
  (c, ls2) <- nandInto t t ls1
  Right (c, freeReg t ls2)

-- | Per-element NAND expansions. Each takes input registers and returns the
-- output register, freeing its intermediates. Top level so both the
-- expression lowering and the assert AND-reduction can use them.
nandElem :: Int -> Int -> LS -> Either String (Int, LS)
nandElem ra rb l = nandInto ra rb l

andElem :: Int -> Int -> LS -> Either String (Int, LS)
andElem ra rb l = do
  (t, l1) <- nandInto ra rb l
  nandInto t t (freeReg t l1)

orElem :: Int -> Int -> LS -> Either String (Int, LS)
orElem ra rb l = do
  (na, l1) <- nandInto ra ra l
  (nb, l2) <- nandInto rb rb l1
  (o, l3) <- nandInto na nb l2
  Right (o, freeReg na (freeReg nb l3))

xorElem :: Int -> Int -> LS -> Either String (Int, LS)
xorElem ra rb l = do
  (na, l1) <- nandInto ra ra l
  (nb, l2) <- nandInto rb rb l1
  (t1, l3) <- nandInto ra nb l2
  (u1, l4) <- nandInto t1 t1 (freeReg t1 l3)
  (t2, l5) <- nandInto na rb l4
  (u2, l6) <- nandInto t2 t2 (freeReg t2 l5)
  (nu1, l7) <- nandInto u1 u1 l6
  (nu2, l8) <- nandInto u2 u2 l7
  (o, l9) <- nandInto nu1 nu2 l8
  Right (o, foldr freeReg l9 [na, nb, u1, u2, nu1, nu2])

-- | mux(s, a, b) = OR(AND(NOT s, a), AND(s, b)); ns = NOT s, precomputed.
muxElem :: Int -> Int -> (Int, Int) -> LS -> Either String (Int, LS)
muxElem rs ns (ra, rb) l = do
  (t1, l1) <- nandInto ns ra l
  (u1, l2) <- nandInto t1 t1 (freeReg t1 l1)
  (t2, l3) <- nandInto rs rb l2   -- AND(s, b): NAND(s, b) then NOT.
  (u2, l4) <- nandInto t2 t2 (freeReg t2 l3)
  (nu1, l5) <- nandInto u1 u1 l4
  (nu2, l6) <- nandInto u2 u2 l5
  (o, l7) <- nandInto nu1 nu2 l6
  Right (o, foldr freeReg l7 [u1, u2, nu1, nu2])

-- | Lower a binary element-wise operation: lower both operands once, then
-- apply the per-element NAND expansion, then free the operand temporaries.
lowerBin :: (Int -> Int -> LS -> Either String (Int, LS))
         -> [(String, Placed)] -> Expr -> Expr -> LS
         -> Either String (Placed, LS)
lowerBin elemFn env a b ls = do
  (pa, ls1) <- lowerExpr env a ls
  (pb, ls2) <- lowerExpr env b ls1
  let (raList, shA) = flatRegs pa
      (rbList, shB) = flatRegs pb
  (raList', rbList') <- broadcastRegs raList shA rbList shB
  let shOut = if null shA then shB else shA
  (outs, ls3) <- lowerElems' elemFn (zip raList' rbList') ls2
  Right (mkPlaced outs shOut, freePlaced pa (freePlaced pb ls3))
  where
    lowerElems' :: (Int -> Int -> LS -> Either String (Int, LS))
                -> [(Int, Int)] -> LS -> Either String ([Int], LS)
    lowerElems' _ [] l = Right ([], l)
    lowerElems' f ((x, y):rest) l = do
      (o, l1) <- f x y l
      (os, l2) <- lowerElems' f rest l1
      Right (o : os, l2)

-- | Broadcast a rank-0 (single-register) operand over an array operand.
-- Both scalar -> ([r1], [r2]) unchanged. Mismatched non-scalar shapes -> error.
broadcastRegs :: [Int] -> [Int] -> [Int] -> [Int]
              -> Either String ([Int], [Int])
broadcastRegs xs sx ys sy
  | sx == sy = Right (xs, ys)
  | null sx && not (null sy) = case xs of
      [x] -> Right (replicate (length ys) x, ys)
      _ -> Left "internal: scalar placed value has more than one register"
  | null sy && not (null sx) = case ys of
      [y] -> Right (xs, replicate (length xs) y)
      _ -> Left "internal: scalar placed value has more than one register"
  | otherwise = Left ("shape mismatch: " ++ show sx ++ " vs " ++ show sy)

-- | Build a placed value from flat registers and a shape. [] = scalar.
mkPlaced :: [Int] -> [Int] -> Placed
mkPlaced [r] [] = PReg r
mkPlaced rs sh = PArr rs sh

-- | Transpose flat row-major registers: reverse the axes.
transposeFlatRegs :: [Int] -> [Int] -> [Int]
transposeFlatRegs sh rs =
  let n = product sh
      sh' = reverse sh
  in [ rs !! fromMulti sh (reverse (toMulti sh' j)) | j <- [0 .. n - 1] ]

-- ---------------------------------------------------------------------------
-- Whole-program lowering
-- ---------------------------------------------------------------------------

-- | Lower a parsed program. Runs the type checker first, then lowers items
-- in order, appends Halt, and (when any assert was lowered) appends the
-- trap word and patches the LDI trap-address placeholders.
lowerProgram :: Program -> Either String Lowered
lowerProgram items = do
  -- Type-check pass: lets extend the type environment in order.
  _ <- checkItems [] items
  -- Lowering pass.
  (_, ls1) <- lowerItems [] items initLS
  let bodyLen = length (lsInstrs ls1)
      hasTrap = not (null (lsFixups ls1))
      -- Halt goes at bodyLen; the trap word (if any) at bodyLen + 1.
      trapAddr = bodyLen + 1
  if hasTrap && trapAddr > 255
    then Left "program too large for assert trap address (trap must be under 256 words)"
    else do
      let withHalt = ls1 { lsInstrs = lsInstrs ls1 ++ [ISA.Halt] }
          withTrap = if hasTrap
            then withHalt { lsInstrs = lsInstrs withHalt ++ [ISA.Invalid 0x7 0 0 0] }
            else withHalt
          patched = foldl' (patchFixup trapAddr) (lsInstrs withTrap) (lsFixups ls1)
      Right (Lowered patched (lsOutputs ls1) hasTrap)
  where
    checkItems :: [(String, NType)] -> [Item] -> Either String [(String, NType)]
    checkItems env [] = Right env
    checkItems env (LetDef name e : rest) = do
      t <- typeOfExpr env e
      checkItems ((name, t) : env) rest
    checkItems env (Emit e : rest) = typeOfExpr env e >> checkItems env rest
    checkItems env (Assert e : rest) = typeOfExpr env e >> checkItems env rest

    lowerItems :: [(String, Placed)] -> [Item] -> LS
               -> Either String ([(String, Placed)], LS)
    lowerItems env [] ls = Right (env, ls)
    lowerItems env (LetDef name e : rest) ls = do
      (p, ls1) <- lowerExpr env e ls
      lowerItems ((name, p) : env) rest (pinPlaced p ls1)
    lowerItems env (Emit e : rest) ls = do
      (p, ls1) <- lowerExpr env e ls
      let k = lsEmitCount ls1 + 1
          out = ("emit#" ++ show k, placedType p, p)
          ls2 = ls1 { lsOutputs = lsOutputs ls1 ++ [out], lsEmitCount = k }
      lowerItems env rest ls2
    lowerItems env (Assert e : rest) ls = do
      (p, ls1) <- lowerExpr env e ls
      -- AND-reduce the value to a scalar check register.
      (rc, ls2) <- reduceToScalar p ls1
      -- Normalise to 0/1 (AND with 1): JZ tests the whole register.
      (one, ls3) <- allocReg ls2
      let ls4 = emitInstr (ISA.Ldi one 1) ls3
      (t, ls5) <- nandInto rc one ls4
      (norm, ls6) <- nandInto t t (freeReg t ls5)
      let ls7 = freeReg one (freePlaced p ls6)
      -- LDI the trap address (placeholder, patched after the program
      -- length is known), then JZ to the trap word when the check is 0.
      (rt, ls8) <- allocReg ls7
      let trapIdx = length (lsInstrs ls8)
          ls9 = emitInstr (ISA.Ldi rt 0) ls8
          ls10 = ls9 { lsFixups = lsFixups ls9 ++ [trapIdx] }
          ls11 = emitInstr (ISA.Jz norm rt) ls10
          ls12 = freeReg rt (freeReg norm ls11)
      lowerItems env rest ls12

    -- | AND-reduce a placed value to a scalar register holding 0/1.
    reduceToScalar :: Placed -> LS -> Either String (Int, LS)
    reduceToScalar (PReg r) ls = Right (r, ls)
    reduceToScalar (PArr rs _) ls = case rs of
      [] -> Left "assert of an empty value"
      [r] -> Right (r, ls)
      (r0:rest) -> do
        (acc, ls1) <- copyReg r0 ls
        (acc', ls2) <- foldAnd acc rest ls1
        Right (acc', freePlaced (PArr rs []) ls2)
      where
        foldAnd :: Int -> [Int] -> LS -> Either String (Int, LS)
        foldAnd acc [] l = Right (acc, l)
        foldAnd acc (r:rs') l = do
          (acc', l1) <- andElem acc r l
          foldAnd acc' rs' (freeReg acc (freeReg r l1))

    -- | Patch one LDI placeholder's imm8 to the trap address.
    patchFixup :: Int -> [ISA.Instr] -> Int -> [ISA.Instr]
    patchFixup addr instrs idx =
      let (before, ISA.Ldi r _ : after) = splitAt idx instrs
      in before ++ (ISA.Ldi r (fromIntegral addr) : after)

-- ---------------------------------------------------------------------------
-- Reading results back: EVAL(e) = EXECUTE(LOWER(e))
-- ---------------------------------------------------------------------------

-- | Bit 0 of a 32-bit register word: the language-level Bool.
boolBit :: Word32 -> Bool
boolBit w = (w .&. 1) == 1

-- | Read a placed value back out of a machine state, via bit 0.
readPlaced :: ISA.Machine -> Placed -> NValue
readPlaced m (PReg r) = VBool (boolBit (regsOf m ! r))
  where
    regsOf = ISA.regsOf
readPlaced m (PArr rs sh) = mkVal sh (map (\r -> boolBit (ISA.regsOf m ! r)) rs)
