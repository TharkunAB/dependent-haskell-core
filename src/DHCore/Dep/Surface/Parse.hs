{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | In-kernel 100%-total LL(1) lexer and parser for Surface Dependent Haskell (@.dhs@).

This module operates directly on raw bytes represented as @List Binary@ (each
byte @0..255@ encoded in bijective base two from "DHCore.Dep.Prim"). Host tools
perform only a 1-to-1 @Word8 -> Binary@ conversion and hand the byte list to
the kernel, leaving zero host parser code in the trusted computing base.

The concrete syntax is explicit-delimiter Haskell-like syntax with no offside
rule and no user-defined fixity: blocks use explicit @{ ... ; ... }@, top-level
declarations and bindings are @;@-separated, application is left-associative,
and keywords disambiguate every form with 1-to-2 token lookahead.

See Note [Fuel-indexed total LL(1) parsing] and Note [Explicit-delimiter .dhs grammar].
-}
module DHCore.Dep.Surface.Parse (
    -- * Lexical tokens and parse diagnostics
    Token (..),
    ParseError (..),
    ParseResult (..),

    -- * Pure byte-level comparison helpers
    OrdBin (..),
    cmpBin (..),
    lexBytes (..),

    -- * Top-level parsing entry points
    parseTokensProgram (..),
    parseTokensModule (..),
    parseProgram (..),
    parseModule (..),
) where

import DHCore.Dep.Prim (Binary (..))
import DHCore.Dep.Surface.AST
import DHCore.Dep.Syntax (ExistsFlag (..), MatchFlag (..), RetVis (..))
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

{- Note [Fuel-indexed total LL(1) parsing]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A recursive-descent parser passes a token stream @List Token@ and returns the
remaining suffix after each sub-expression. Because the returned suffix comes
through a result constructor, GHC's size-change termination (SCT) checker
cannot track that the suffix is structurally shorter than the input stream.

Both the lexer loop and the parser therefore take an explicit Peano 'Nat' fuel
parameter as argument 0, initialized to a linear bound in the input length
(@Succ (lenBytes bs)@ for lexing; @mul8 (Succ (lenTokens toks))@ for parsing).
Every recursive call in the parser SCC strictly decrements argument 0, which
guarantees 100% GHC-SCT totality with small size-change graphs and zero
@too-many-graphs@ failures.
-}

{- Note [Explicit-delimiter .dhs grammar]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Top-level programs consist of @;@-separated declarations (@data@, @newtype@),
definitions (@def@, @fun@ / @transparent@, @assume@), and a final @main = e;@
(or @entry = e;@) entry point:

  * @data D (a :: K) ... where { C :: slots -> D ...; ... };@
  * @newtype N (a :: K) ... = MkN Ty;@
  * @def f :: Ty = Expr;@
  * @transparent f [eq_f] :: Ty = Expr;@ (or @fun f [eq_f] :: Ty = Expr;@)
  * @assume f :: Ty;@
  * @main = Expr;@

Case expressions carry explicit scrutinee and result types and named arms in
any order:

  * @case (e :: ScrutTy) returning ResTy of { Con x y -> body; ... }@
  * @caseR (e :: ScrutTy) returning ResTy of { Con x [c] -> body; ... }@

Constructor applications list leading datatype type arguments with @\@T@,
followed by telescope-ordered arguments: @{\@T}@ (existential type),
@{~co}@ (nominal coercion), @{~R rco}@ (representational coercion), and
ordinary atomic expressions. Term-in-type indices use @[e]@ inside types.
-}

--------------------------------------------------------------------------------
-- Pure algebraic byte ordering and ASCII constants
--------------------------------------------------------------------------------

-- | Ordering of two bijective base-2 magnitudes.
data OrdBin = BLT | BEQ | BGT
    deriving (Eq, Show)

-- | Total structural comparison on bijective base-2 'Binary' numbers.
cmpBin :: Binary -> Binary -> OrdBin
cmpBin BZero BZero = BEQ
cmpBin BZero (B1 _) = BLT
cmpBin BZero (B2 _) = BLT
cmpBin (B1 _) BZero = BGT
cmpBin (B2 _) BZero = BGT
cmpBin (B1 a) (B1 b) = cmpBin a b
cmpBin (B2 a) (B2 b) = cmpBin a b
cmpBin (B1 a) (B2 b) = case cmpBin a b of
    BGT -> BGT
    _ -> BLT
cmpBin (B2 a) (B1 b) = case cmpBin a b of
    BLT -> BLT
    _ -> BGT

inRangeBin :: Binary -> Binary -> Binary -> Bool
inRangeBin lo hi b = case cmpBin b lo of
    BLT -> False
    _ -> case cmpBin b hi of
        BGT -> False
        _ -> True

bTab, bNL, bCR, bSpace :: Binary
bTab = B1 (B2 (B1 BZero))
bNL = B2 (B2 (B1 BZero))
bCR = B1 (B2 (B2 BZero))
bSpace = B2 (B1 (B1 (B1 (B1 BZero))))

bQuote, bLParen, bRParen, bComma, bDash, bDot, bSlash :: Binary
bQuote = B1 (B1 (B1 (B2 (B1 BZero))))
bLParen = B2 (B1 (B1 (B2 (B1 BZero))))
bRParen = B1 (B2 (B1 (B2 (B1 BZero))))
bComma = B2 (B1 (B2 (B2 (B1 BZero))))
bDash = B1 (B2 (B2 (B2 (B1 BZero))))
bDot = B2 (B2 (B2 (B2 (B1 BZero))))
bSlash = B1 (B1 (B1 (B1 (B2 BZero))))

b0, b1, b2, b3, b4, b5, b6, b7, b8, b9 :: Binary
b0 = B2 (B1 (B1 (B1 (B2 BZero))))
b1 = B1 (B2 (B1 (B1 (B2 BZero))))
b2 = B2 (B2 (B1 (B1 (B2 BZero))))
b3 = B1 (B1 (B2 (B1 (B2 BZero))))
b4 = B2 (B1 (B2 (B1 (B2 BZero))))
b5 = B1 (B2 (B2 (B1 (B2 BZero))))
b6 = B2 (B2 (B2 (B1 (B2 BZero))))
b7 = B1 (B1 (B1 (B2 (B2 BZero))))
b8 = B2 (B1 (B1 (B2 (B2 BZero))))
b9 = B1 (B2 (B1 (B2 (B2 BZero))))

bColon, bSemi, bEq, bGt, bAt :: Binary
bColon = B2 (B2 (B1 (B2 (B2 BZero))))
bSemi = B1 (B1 (B2 (B2 (B2 BZero))))
bEq = B1 (B2 (B2 (B2 (B2 BZero))))
bGt = B2 (B2 (B2 (B2 (B2 BZero))))
bAt = B2 (B1 (B1 (B1 (B1 (B1 BZero)))))

bA, bM, bR, bT, bU, bZ :: Binary
bA = B1 (B2 (B1 (B1 (B1 (B1 BZero)))))
bM = B1 (B2 (B2 (B2 (B1 (B1 BZero)))))
bR = B2 (B2 (B1 (B1 (B2 (B1 BZero)))))
bT = B2 (B1 (B2 (B1 (B2 (B1 BZero)))))
bU = B1 (B2 (B2 (B1 (B2 (B1 BZero)))))
bZ = B2 (B2 (B1 (B2 (B2 (B1 BZero)))))

bLBrack, bBSlash, bRBrack, bUnder :: Binary
bLBrack = B1 (B1 (B2 (B2 (B2 (B1 BZero)))))
bBSlash = B2 (B1 (B2 (B2 (B2 (B1 BZero)))))
bRBrack = B1 (B2 (B2 (B2 (B2 (B1 BZero)))))
bUnder = B1 (B1 (B1 (B1 (B1 (B2 BZero)))))

ba, bb, bc, bd, be, bf, bg, bh, bi, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, by, bz :: Binary
ba = B1 (B2 (B1 (B1 (B1 (B2 BZero)))))
bb = B2 (B2 (B1 (B1 (B1 (B2 BZero)))))
bc = B1 (B1 (B2 (B1 (B1 (B2 BZero)))))
bd = B2 (B1 (B2 (B1 (B1 (B2 BZero)))))
be = B1 (B2 (B2 (B1 (B1 (B2 BZero)))))
bf = B2 (B2 (B2 (B1 (B1 (B2 BZero)))))
bg = B1 (B1 (B1 (B2 (B1 (B2 BZero)))))
bh = B2 (B1 (B1 (B2 (B1 (B2 BZero)))))
bi = B1 (B2 (B1 (B2 (B1 (B2 BZero)))))
bk = B1 (B1 (B2 (B2 (B1 (B2 BZero)))))
bl = B2 (B1 (B2 (B2 (B1 (B2 BZero)))))
bm = B1 (B2 (B2 (B2 (B1 (B2 BZero)))))
bn = B2 (B2 (B2 (B2 (B1 (B2 BZero)))))
bo = B1 (B1 (B1 (B1 (B2 (B2 BZero)))))
bp = B2 (B1 (B1 (B1 (B2 (B2 BZero)))))
bq = B1 (B2 (B1 (B1 (B2 (B2 BZero)))))
br = B2 (B2 (B1 (B1 (B2 (B2 BZero)))))
bs = B1 (B1 (B2 (B1 (B2 (B2 BZero)))))
bt = B2 (B1 (B2 (B1 (B2 (B2 BZero)))))
bu = B1 (B2 (B2 (B1 (B2 (B2 BZero)))))
bv = B2 (B2 (B2 (B1 (B2 (B2 BZero)))))
bw = B1 (B1 (B1 (B2 (B2 (B2 BZero)))))
bx = B2 (B1 (B1 (B2 (B2 (B2 BZero)))))
by = B1 (B2 (B1 (B2 (B2 (B2 BZero)))))
bz = B2 (B2 (B1 (B2 (B2 (B2 BZero)))))

bLBrace, bPipe, bRBrace, bTilde :: Binary
bLBrace = B1 (B1 (B2 (B2 (B2 (B2 BZero)))))
bPipe = B2 (B1 (B2 (B2 (B2 (B2 BZero)))))
bRBrace = B1 (B2 (B2 (B2 (B2 (B2 BZero)))))
bTilde = B2 (B2 (B2 (B2 (B2 (B2 BZero)))))

isSpaceByte :: Binary -> Bool
isSpaceByte b =
    case sameBin b bSpace of
        True -> True
        False -> case sameBin b bNL of
            True -> True
            False -> case sameBin b bTab of
                True -> True
                False -> sameBin b bCR

isUpperByte :: Binary -> Bool
isUpperByte b = inRangeBin bA bZ b

isLowerByte :: Binary -> Bool
isLowerByte b = case inRangeBin ba bz b of
    True -> True
    False -> sameBin b bUnder

isDigitByte :: Binary -> Bool
isDigitByte b = inRangeBin b0 b9 b

isIdentContByte :: Binary -> Bool
isIdentContByte b = case isUpperByte b of
    True -> True
    False -> case isLowerByte b of
        True -> True
        False -> case isDigitByte b of
            True -> True
            False -> sameBin b bQuote

digitToNat :: Binary -> Maybe Nat
digitToNat b
    | sameBin b b0 = Just Zero
    | sameBin b b1 = Just (Succ Zero)
    | sameBin b b2 = Just (Succ (Succ Zero))
    | sameBin b b3 = Just (Succ (Succ (Succ Zero)))
    | sameBin b b4 = Just (Succ (Succ (Succ (Succ Zero))))
    | sameBin b b5 = Just (Succ (Succ (Succ (Succ (Succ Zero)))))
    | sameBin b b6 = Just (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
    | sameBin b b7 = Just (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
    | sameBin b b8 = Just (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
    | sameBin b b9 = Just (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
    | otherwise = Nothing

--------------------------------------------------------------------------------
-- Tokens and diagnostics
--------------------------------------------------------------------------------

-- | Lexical tokens of the explicit-delimiter @.dhs@ language.
data Token
    = TokLBrace
    | TokRBrace
    | TokLParen
    | TokRParen
    | TokLBrack
    | TokRBrack
    | TokSemi
    | TokComma
    | TokDot
    | TokEq
    | TokColonColon
    | TokArrow
    | TokArrowM
    | TokFatArrow
    | TokTilde
    | TokTildeR
    | TokLam
    | TokTyLam
    | TokAt
    | TokQuote
    | TokCast
    | TokCastR
    | TokUnder
    | -- | Uppercase identifier (type or data constructor).
      TokUpper Name
    | -- | Lowercase identifier (variable or definition name).
      TokLower Name
    | -- | Nonnegative Peano numeral literal.
      TokNat Nat
    | -- | Built-in keywords.
      TokKwData
    | TokKwNewtype
    | TokKwWhere
    | TokKwDef
    | TokKwFun
    | TokKwTransparent
    | TokKwAssume
    | TokKwMain
    | TokKwType
    | TokKwMatchability
    | TokKwMatchable
    | TokKwUnmatchable
    | TokKwForall
    | TokKwForeach
    | TokKwExists
    | TokKwCase
    | TokKwCaseR
    | TokKwReturning
    | TokKwOf
    | TokKwLet
    | TokKwIn
    | TokKwFix
    | TokKwPack
    | TokKwUnpack
    | TokKwAbsurd
    | TokKwCast
    | TokKwCastR
    | TokKwWrap
    | TokKwUnwrap
    deriving (Eq, Show)

-- | Structured lexer or parser diagnostic.
data ParseError
    = ErrLexByte Binary
    | ErrUnexpectedEof
    | ErrUnexpectedTok Token
    | ErrExpectedTok Token
    | ErrBadConResult Name
    | ErrTrailingTokens
    | ErrParseFuel
    deriving (Eq, Show)

-- | Pure algebraic outcome of lexing or parsing.
data ParseResult a
    = ParseErr ParseError
    | ParseOk a
    deriving (Eq, Show)

--------------------------------------------------------------------------------
-- Lexer (100% total, fuel-indexed on input byte length)
--------------------------------------------------------------------------------

lenBytes :: List Binary -> Nat
lenBytes [] = Zero
lenBytes (_ : bs) = Succ (lenBytes bs)

addNatP :: Nat -> Nat -> Nat
addNatP Zero n = n
addNatP (Succ m) n = Succ (addNatP m n)

mul10 :: Nat -> Nat
mul10 n =
    let n2 = addNatP n n
        n4 = addNatP n2 n2
        n8 = addNatP n4 n4
     in addNatP n8 n2

skipLineComment :: List Binary -> List Binary
skipLineComment [] = []
skipLineComment (b : rest) = case sameBin b bNL of
    True -> rest
    False -> skipLineComment rest

data SpanIdent = MkSpanIdent (List Binary) (List Binary)

spanIdent :: List Binary -> SpanIdent
spanIdent [] = MkSpanIdent [] []
spanIdent (b : rest) = case isIdentContByte b of
    True -> case spanIdent rest of
        MkSpanIdent xs tailBs -> MkSpanIdent (b : xs) tailBs
    False -> MkSpanIdent [] (b : rest)

data SpanNat = MkSpanNat Nat (List Binary)

spanNatAcc :: Nat -> List Binary -> SpanNat
spanNatAcc acc [] = MkSpanNat acc []
spanNatAcc acc (b : rest) = case digitToNat b of
    Just d -> spanNatAcc (addNatP (mul10 acc) d) rest
    Nothing -> MkSpanNat acc (b : rest)

classifyLower :: List Binary -> Token
classifyLower chars
    | sameBinList chars (bUnder : []) = TokUnder
    | sameBinList chars (bd : ba : bt : ba : []) = TokKwData
    | sameBinList chars (bn : be : bw : bt : by : bp : be : []) = TokKwNewtype
    | sameBinList chars (bw : bh : be : br : be : []) = TokKwWhere
    | sameBinList chars (bd : be : bf : []) = TokKwDef
    | sameBinList chars (bf : bu : bn : []) = TokKwFun
    | sameBinList chars (bt : br : ba : bn : bs : bp : ba : br : be : bn : bt : []) = TokKwTransparent
    | sameBinList chars (ba : bs : bs : bu : bm : be : []) = TokKwAssume
    | sameBinList chars (bm : ba : bi : bn : []) = TokKwMain
    | sameBinList chars (be : bn : bt : br : by : []) = TokKwMain
    | sameBinList chars (bf : bo : br : ba : bl : bl : []) = TokKwForall
    | sameBinList chars (bf : bo : br : be : ba : bc : bh : []) = TokKwForeach
    | sameBinList chars (be : bx : bi : bs : bt : bs : []) = TokKwExists
    | sameBinList chars (bc : ba : bs : be : []) = TokKwCase
    | sameBinList chars (bc : ba : bs : be : bR : []) = TokKwCaseR
    | sameBinList chars (br : be : bt : bu : br : bn : bi : bn : bg : []) = TokKwReturning
    | sameBinList chars (bo : bf : []) = TokKwOf
    | sameBinList chars (bl : be : bt : []) = TokKwLet
    | sameBinList chars (bi : bn : []) = TokKwIn
    | sameBinList chars (bf : bi : bx : []) = TokKwFix
    | sameBinList chars (bp : ba : bc : bk : []) = TokKwPack
    | sameBinList chars (bu : bn : bp : ba : bc : bk : []) = TokKwUnpack
    | sameBinList chars (ba : bb : bs : bu : br : bd : []) = TokKwAbsurd
    | sameBinList chars (bc : ba : bs : bt : []) = TokKwCast
    | sameBinList chars (bc : ba : bs : bt : bR : []) = TokKwCastR
    | sameBinList chars (bw : br : ba : bp : []) = TokKwWrap
    | sameBinList chars (bu : bn : bw : br : ba : bp : []) = TokKwUnwrap
    | otherwise = TokLower (MkName chars)

classifyUpper :: List Binary -> Token
classifyUpper chars
    | sameBinList chars (bT : by : bp : be : []) = TokKwType
    | sameBinList chars (bM : ba : bt : bc : bh : ba : bb : bi : bl : bi : bt : by : []) = TokKwMatchability
    | sameBinList chars (bM : ba : bt : bc : bh : ba : bb : bl : be : []) = TokKwMatchable
    | sameBinList chars (bU : bn : bm : ba : bt : bc : bh : ba : bb : bl : be : []) = TokKwUnmatchable
    | otherwise = TokUpper (MkName chars)

lexStep :: Nat -> List Binary -> ParseResult (List Token)
lexStep Zero _ = ParseErr ErrParseFuel
lexStep (Succ fuel) [] = ParseOk []
lexStep (Succ fuel) (b : rest)
    | isSpaceByte b = lexStep fuel rest
    | sameBin b bLBrace = consTok TokLBrace (lexStep fuel rest)
    | sameBin b bRBrace = consTok TokRBrace (lexStep fuel rest)
    | sameBin b bLParen = consTok TokLParen (lexStep fuel rest)
    | sameBin b bRParen = consTok TokRParen (lexStep fuel rest)
    | sameBin b bLBrack = consTok TokLBrack (lexStep fuel rest)
    | sameBin b bRBrack = consTok TokRBrack (lexStep fuel rest)
    | sameBin b bSemi = consTok TokSemi (lexStep fuel rest)
    | sameBin b bComma = consTok TokComma (lexStep fuel rest)
    | sameBin b bDot = consTok TokDot (lexStep fuel rest)
    | sameBin b bAt = consTok TokAt (lexStep fuel rest)
    | sameBin b bQuote = consTok TokQuote (lexStep fuel rest)
    | sameBin b bColon = case rest of
        b2 : rest2 -> case sameBin b2 bColon of
            True -> consTok TokColonColon (lexStep fuel rest2)
            False -> ParseErr (ErrLexByte b)
        [] -> ParseErr (ErrLexByte b)
    | sameBin b bEq = case rest of
        b2 : rest2 -> case sameBin b2 bGt of
            True -> consTok TokFatArrow (lexStep fuel rest2)
            False -> consTok TokEq (lexStep fuel rest)
        [] -> consTok TokEq (lexStep fuel rest)
    | sameBin b bDash = case rest of
        b2 : rest2 -> case sameBin b2 bDash of
            True -> lexStep fuel (skipLineComment rest2)
            False -> case sameBin b2 bGt of
                True -> case rest2 of
                    b3 : rest3 -> case sameBin b3 bM of
                        True -> consTok TokArrowM (lexStep fuel rest3)
                        False -> consTok TokArrow (lexStep fuel rest2)
                    [] -> consTok TokArrow (lexStep fuel rest2)
                False -> ParseErr (ErrLexByte b)
        [] -> ParseErr (ErrLexByte b)
    | sameBin b bTilde = case rest of
        b2 : rest2 -> case sameBin b2 bR of
            True -> consTok TokTildeR (lexStep fuel rest2)
            False -> consTok TokTilde (lexStep fuel rest)
        [] -> consTok TokTilde (lexStep fuel rest)
    | sameBin b bBSlash = case rest of
        b2 : rest2 -> case sameBin b2 bBSlash of
            True -> consTok TokTyLam (lexStep fuel rest2)
            False -> consTok TokLam (lexStep fuel rest)
        [] -> consTok TokLam (lexStep fuel rest)
    | sameBin b bSlash = case rest of
        b2 : rest2 -> case sameBin b2 bBSlash of
            True -> consTok TokTyLam (lexStep fuel rest2)
            False -> ParseErr (ErrLexByte b)
        [] -> ParseErr (ErrLexByte b)
    | sameBin b bPipe = case rest of
        b2 : rest2 -> case sameBin b2 bGt of
            True -> case rest2 of
                b3 : rest3 -> case sameBin b3 bR of
                    True -> consTok TokCastR (lexStep fuel rest3)
                    False -> consTok TokCast (lexStep fuel rest2)
                [] -> consTok TokCast (lexStep fuel rest2)
            False -> ParseErr (ErrLexByte b)
        [] -> ParseErr (ErrLexByte b)
    | isUpperByte b = case spanIdent rest of
        MkSpanIdent xs tailBs -> consTok (classifyUpper (b : xs)) (lexStep fuel tailBs)
    | isLowerByte b = case spanIdent rest of
        MkSpanIdent xs tailBs -> consTok (classifyLower (b : xs)) (lexStep fuel tailBs)
    | isDigitByte b = case digitToNat b of
        Just d -> case spanNatAcc d rest of
            MkSpanNat n tailBs -> consTok (TokNat n) (lexStep fuel tailBs)
        Nothing -> ParseErr (ErrLexByte b)
    | otherwise = ParseErr (ErrLexByte b)

consTok :: Token -> ParseResult (List Token) -> ParseResult (List Token)
consTok _ (ParseErr err) = ParseErr err
consTok tok (ParseOk ts) = ParseOk (tok : ts)

-- | Lex raw bytes into a token stream.
lexBytes :: List Binary -> ParseResult (List Token)
lexBytes bs = lexStep (Succ (lenBytes bs)) bs

--------------------------------------------------------------------------------
-- Coercion keyword recognition (contextual inside coercion positions)
--------------------------------------------------------------------------------

isKw :: List Binary -> Name -> Bool
isKw kw (MkName bs) = sameBinList kw bs

kwRefl, kwSym, kwTrans, kwCon, kwPro, kwApp, kwAppL, kwAppR, kwNth, kwStep, kwCall :: List Binary
kwRefl = br : be : bf : bl : []
kwSym = bs : by : bm : []
kwTrans = bt : br : ba : bn : bs : []
kwCon = bc : bo : bn : []
kwPro = bp : br : bo : []
kwApp = ba : bp : bp : []
kwAppL = ba : bp : bp : bl : []
kwAppR = ba : bp : bp : br : []
kwNth = bn : bt : bh : []
kwStep = bs : bt : be : bp : []
kwCall = bc : ba : bl : bl : []

kwUnfold, kwEval, kwDom, kwCod, kwPiDom, kwInst, kwInstR, kwCoInst, kwGRefl :: List Binary
kwUnfold = bu : bn : bf : bo : bl : bd : []
kwEval = be : bv : ba : bl : []
kwDom = bd : bo : bm : []
kwCod = bc : bo : bd : []
kwPiDom = bp : bi : bd : bo : bm : []
kwInst = bi : bn : bs : bt : []
kwInstR = bi : bn : bs : bt : bR : []
kwCoInst = bc : bo : bi : bn : bs : bt : []
kwGRefl = bg : br : be : bf : bl : []

kwArr, kwSub, kwNew, kwNom, kwRep, kwPhant :: List Binary
kwArr = ba : br : br : []
kwSub = bs : bu : bb : []
kwNew = bn : be : bw : []
kwNom = bn : bo : bm : []
kwRep = br : be : bp : []
kwPhant = bp : bh : ba : bn : bt : []

-- | Default nominal equation name @eq_<name>@ when @[eq]@ is omitted on @fun@ / @transparent@.
defaultEqName :: Name -> Name
defaultEqName (MkName bs) = MkName (be : bq : bUnder : bs)

--------------------------------------------------------------------------------
-- Fuel-indexed recursive-descent parser (100% total, single fuel-decreasing SCC)
--------------------------------------------------------------------------------

-- | Successful parse of a value together with the remaining token stream.
data Step a = MkStep a (List Token)

lenTokens :: List Token -> Nat
lenTokens [] = Zero
lenTokens (_ : ts) = Succ (lenTokens ts)

mul8 :: Nat -> Nat
mul8 n =
    let n2 = addNatP n n
        n4 = addNatP n2 n2
     in addNatP n4 n4

expectTok :: Token -> List Token -> ParseResult (List Token)
expectTok want [] = ParseErr ErrUnexpectedEof
expectTok want (t : ts) = case sameTok want t of
    True -> ParseOk ts
    False -> ParseErr (ErrExpectedTok want)

sameTok :: Token -> Token -> Bool
sameTok TokLBrace TokLBrace = True
sameTok TokRBrace TokRBrace = True
sameTok TokLParen TokLParen = True
sameTok TokRParen TokRParen = True
sameTok TokLBrack TokLBrack = True
sameTok TokRBrack TokRBrack = True
sameTok TokSemi TokSemi = True
sameTok TokComma TokComma = True
sameTok TokDot TokDot = True
sameTok TokEq TokEq = True
sameTok TokColonColon TokColonColon = True
sameTok TokArrow TokArrow = True
sameTok TokArrowM TokArrowM = True
sameTok TokFatArrow TokFatArrow = True
sameTok TokTilde TokTilde = True
sameTok TokTildeR TokTildeR = True
sameTok TokLam TokLam = True
sameTok TokTyLam TokTyLam = True
sameTok TokAt TokAt = True
sameTok TokQuote TokQuote = True
sameTok TokCast TokCast = True
sameTok TokCastR TokCastR = True
sameTok TokUnder TokUnder = True
sameTok TokKwData TokKwData = True
sameTok TokKwNewtype TokKwNewtype = True
sameTok TokKwWhere TokKwWhere = True
sameTok TokKwDef TokKwDef = True
sameTok TokKwFun TokKwFun = True
sameTok TokKwTransparent TokKwTransparent = True
sameTok TokKwAssume TokKwAssume = True
sameTok TokKwMain TokKwMain = True
sameTok TokKwType TokKwType = True
sameTok TokKwMatchability TokKwMatchability = True
sameTok TokKwMatchable TokKwMatchable = True
sameTok TokKwUnmatchable TokKwUnmatchable = True
sameTok TokKwForall TokKwForall = True
sameTok TokKwForeach TokKwForeach = True
sameTok TokKwExists TokKwExists = True
sameTok TokKwCase TokKwCase = True
sameTok TokKwCaseR TokKwCaseR = True
sameTok TokKwReturning TokKwReturning = True
sameTok TokKwOf TokKwOf = True
sameTok TokKwLet TokKwLet = True
sameTok TokKwIn TokKwIn = True
sameTok TokKwFix TokKwFix = True
sameTok TokKwPack TokKwPack = True
sameTok TokKwUnpack TokKwUnpack = True
sameTok TokKwAbsurd TokKwAbsurd = True
sameTok TokKwCast TokKwCast = True
sameTok TokKwCastR TokKwCastR = True
sameTok TokKwWrap TokKwWrap = True
sameTok TokKwUnwrap TokKwUnwrap = True
sameTok (TokUpper a) (TokUpper b) = sameName a b
sameTok (TokLower a) (TokLower b) = sameName a b
sameTok (TokNat a) (TokNat b) = sameNatP a b
sameTok _ _ = False

sameNatP :: Nat -> Nat -> Bool
sameNatP Zero Zero = True
sameNatP (Succ a) (Succ b) = sameNatP a b
sameNatP _ _ = False

eatOptionalSemi :: List Token -> List Token
eatOptionalSemi (TokSemi : ts) = ts
eatOptionalSemi ts = ts

parseLowerName :: List Token -> ParseResult (Step Name)
parseLowerName (TokLower nm : ts) = ParseOk (MkStep nm ts)
parseLowerName (t : _) = ParseErr (ErrUnexpectedTok t)
parseLowerName [] = ParseErr ErrUnexpectedEof

parseMaybeBinder :: List Token -> ParseResult (Step (Maybe Name))
parseMaybeBinder (TokLower nm : ts) = ParseOk (MkStep (Just nm) ts)
parseMaybeBinder (TokUnder : ts) = ParseOk (MkStep Nothing ts)
parseMaybeBinder (t : _) = ParseErr (ErrUnexpectedTok t)
parseMaybeBinder [] = ParseErr ErrUnexpectedEof

parseUpperName :: List Token -> ParseResult (Step Name)
parseUpperName (TokUpper nm : ts) = ParseOk (MkStep nm ts)
parseUpperName (t : _) = ParseErr (ErrUnexpectedTok t)
parseUpperName [] = ParseErr ErrUnexpectedEof

-- | Check the head constructor name of a GADT constructor return type.
tyHeadCon :: STy -> Maybe Name
tyHeadCon (STCon nm) = Just nm
tyHeadCon (STApp f _) = tyHeadCon f
tyHeadCon _ = Nothing

-- | Test whether parenthesized tokens inside a kind begin with a kind-only form.
isKindParenPrefix :: List Token -> Bool
isKindParenPrefix (TokKwType : _) = True
isKindParenPrefix (TokKwForeach : _) = True
isKindParenPrefix (TokLParen : ts) = isKindParenPrefix ts
isKindParenPrefix _ = False

-- | Test whether the next token can start an atomic type.
startsTyAtom :: List Token -> Bool
startsTyAtom (TokLower _ : _) = True
startsTyAtom (TokUpper _ : _) = True
startsTyAtom (TokKwMatchability : _) = True
startsTyAtom (TokQuote : _) = True
startsTyAtom (TokLBrack : _) = True
startsTyAtom (TokLParen : _) = True
startsTyAtom _ = False

-- | Test whether the next token can start an atomic expression.
startsExprAtom :: List Token -> Bool
startsExprAtom (TokLower _ : _) = True
startsExprAtom (TokUpper _ : _) = True
startsExprAtom (TokKwMatchable : _) = True
startsExprAtom (TokKwUnmatchable : _) = True
startsExprAtom (TokLParen : _) = True
startsExprAtom _ = False

-- | Test whether the next token can start an atomic coercion.
startsCoAtom :: List Token -> Bool
startsCoAtom (TokLower _ : _) = True
startsCoAtom (TokLParen : _) = True
startsCoAtom _ = False

--------------------------------------------------------------------------------
-- Mutual parser SCC (every recursive call strictly decrements fuel :: Nat)
--------------------------------------------------------------------------------

parseKind :: Nat -> List Token -> ParseResult (Step SKind)
parseKind Zero _ = ParseErr ErrParseFuel
parseKind (Succ f) (TokKwForeach : TokLParen : TokLower nm : TokColonColon : ts) =
    case parseKind f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep k1 ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case expectTok TokArrow ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseKind f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep k2 ts4) -> ParseOk (MkStep (SKFun Matchable nm k1 k2) ts4)
parseKind (Succ f) (TokKwType : ts) = case ts of
    TokArrow : ts1 -> case parseKind f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep k2 ts2) -> ParseOk (MkStep (sKArr SKType k2) ts2)
    _ -> ParseOk (MkStep SKType ts)
parseKind (Succ f) (TokLParen : ts) = case isKindParenPrefix ts of
    True -> case parseKind f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep k1 ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk (TokArrow : ts2) -> case parseKind f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep k2 ts3) -> ParseOk (MkStep (sKArr k1 k2) ts3)
            ParseOk ts2 -> ParseOk (MkStep k1 ts2)
    False -> case parseTyApp f (TokLParen : ts) of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> case ts1 of
            TokArrow : ts2 -> case parseKind f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep k2 ts3) -> ParseOk (MkStep (sKArr (SKTy t) k2) ts3)
            _ -> ParseOk (MkStep (SKTy t) ts1)
parseKind (Succ f) ts = case parseTyApp f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> case ts1 of
        TokArrow : ts2 -> case parseKind f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep k2 ts3) -> ParseOk (MkStep (sKArr (SKTy t) k2) ts3)
        _ -> ParseOk (MkStep (SKTy t) ts1)

parseTy :: Nat -> List Token -> ParseResult (Step STy)
parseTy Zero _ = ParseErr ErrParseFuel
parseTy (Succ f) (TokKwForall : ts) = parseForallTy f ts
parseTy (Succ f) (TokKwForeach : TokLParen : TokLower nm : TokColonColon : ts) =
    case parseTy f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep a ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case expectTok TokArrow ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseTy f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep b ts4) -> ParseOk (MkStep (STPi Required nm a b) ts4)
parseTy (Succ f) (TokKwForeach : TokLBrace : TokLower nm : TokColonColon : ts) =
    case parseTy f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep a ts1) -> case expectTok TokRBrace ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case expectTok TokArrow ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseTy f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep b ts4) -> ParseOk (MkStep (STPi Specified nm a b) ts4)
parseTy (Succ f) (TokKwExists : TokLParen : TokLower nm : TokColonColon : ts) =
    case parseKind f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep k ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case expectTok TokDot ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseTy f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep b ts4) -> ParseOk (MkStep (STExists ExplicitExists nm k b) ts4)
parseTy (Succ f) (TokLParen : TokLower c : TokColonColon : ts) =
    parseCoArrAfterBinder f (Just c) ts
parseTy (Succ f) (TokLParen : TokUnder : TokColonColon : ts) =
    parseCoArrAfterBinder f Nothing ts
parseTy (Succ f) (TokLParen : ts) = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t1 (TokTilde : ts1)) -> case parseTy f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t2 ts2) -> case expectTok TokRParen ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case expectTok TokFatArrow ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseTy f ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep b ts5) -> ParseOk (MkStep (STCoArr Nothing t1 t2 b) ts5)
    ParseOk (MkStep t1 (TokTildeR : ts1)) -> case parseTy f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t2 ts2) -> case expectTok TokRParen ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case expectTok TokFatArrow ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseTy f ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep b ts5) -> ParseOk (MkStep (STCoArrR Nothing t1 t2 b) ts5)
    ParseOk (MkStep t1 ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseTyAppLoop f t1 ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep tFull ts3) -> parseTyArrowTail f tFull ts3
parseTy (Succ f) ts = case parseTyApp f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> parseTyArrowTail f t ts1

parseForallTy :: Nat -> List Token -> ParseResult (Step STy)
parseForallTy Zero _ = ParseErr ErrParseFuel
parseForallTy (Succ f) (TokLParen : TokLower nm : TokColonColon : ts) =
    case parseKind f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep k ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk (TokDot : ts2) -> case parseTy f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep b ts3) -> ParseOk (MkStep (STAll nm k b) ts3)
            ParseOk ts2 -> case parseForallTy f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep b ts3) -> ParseOk (MkStep (STAll nm k b) ts3)
parseForallTy _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseForallTy _ [] = ParseErr ErrUnexpectedEof

parseCoArrAfterBinder :: Nat -> Maybe Name -> List Token -> ParseResult (Step STy)
parseCoArrAfterBinder Zero _ _ = ParseErr ErrParseFuel
parseCoArrAfterBinder (Succ f) mnm ts = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep l (TokTilde : ts1)) -> case parseTy f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts2) -> case expectTok TokRParen ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case expectTok TokFatArrow ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseTy f ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep b ts5) -> ParseOk (MkStep (STCoArr mnm l r b) ts5)
    ParseOk (MkStep l (TokTildeR : ts1)) -> case parseTy f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts2) -> case expectTok TokRParen ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case expectTok TokFatArrow ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseTy f ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep b ts5) -> ParseOk (MkStep (STCoArrR mnm l r b) ts5)
    ParseOk (MkStep _ (t : _)) -> ParseErr (ErrUnexpectedTok t)
    ParseOk (MkStep _ []) -> ParseErr ErrUnexpectedEof

parseTyArrowTail :: Nat -> STy -> List Token -> ParseResult (Step STy)
parseTyArrowTail Zero _ _ = ParseErr ErrParseFuel
parseTyArrowTail (Succ f) t (TokCastR : ts) = case parseRCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> parseTyArrowTail f (STCast t r) ts1
parseTyArrowTail (Succ f) t (TokArrow : ts) = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep b ts1) -> ParseOk (MkStep (STArr t b) ts1)
parseTyArrowTail (Succ f) t (TokArrowM : ts) = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep b ts1) -> ParseOk (MkStep (STArrM t b) ts1)
parseTyArrowTail _ t ts = ParseOk (MkStep t ts)

parseTyApp :: Nat -> List Token -> ParseResult (Step STy)
parseTyApp Zero _ = ParseErr ErrParseFuel
parseTyApp (Succ f) (TokQuote : TokUpper cname : ts) =
    case parseLeadingAtTys f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep tys ts1) -> case parseTyAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep fields ts2) -> ParseOk (MkStep (STPro cname tys fields) ts2)
parseTyApp (Succ f) ts = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep hd ts1) -> parseTyAppLoop f hd ts1

parseTyAppLoop :: Nat -> STy -> List Token -> ParseResult (Step STy)
parseTyAppLoop Zero _ _ = ParseErr ErrParseFuel
parseTyAppLoop (Succ f) acc ts = case startsTyAtom ts of
    False -> ParseOk (MkStep acc ts)
    True -> case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep arg ts1) -> parseTyAppLoop f (STApp acc arg) ts1

parseTyAtom :: Nat -> List Token -> ParseResult (Step STy)
parseTyAtom Zero _ = ParseErr ErrParseFuel
parseTyAtom _ (TokLower nm : ts) = ParseOk (MkStep (STVar nm) ts)
parseTyAtom _ (TokUpper nm : ts) = ParseOk (MkStep (STCon nm) ts)
parseTyAtom _ (TokKwMatchability : ts) = ParseOk (MkStep STMatchability ts)
parseTyAtom _ (TokQuote : TokUpper cname : ts) = ParseOk (MkStep (STPro cname [] []) ts)
parseTyAtom (Succ f) (TokLBrack : ts) = case parseExpr f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep e ts1) -> case expectTok TokRBrack ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep (STTm e) ts2)
parseTyAtom (Succ f) (TokLParen : ts) = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep t ts2)
parseTyAtom _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseTyAtom _ [] = ParseErr ErrUnexpectedEof

parseLeadingAtTys :: Nat -> List Token -> ParseResult (Step (List STy))
parseLeadingAtTys Zero _ = ParseErr ErrParseFuel
parseLeadingAtTys (Succ f) (TokAt : ts) = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> case parseLeadingAtTys f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep more ts2) -> ParseOk (MkStep (t : more) ts2)
parseLeadingAtTys _ ts = ParseOk (MkStep [] ts)

parseTyAtoms :: Nat -> List Token -> ParseResult (Step (List STy))
parseTyAtoms Zero _ = ParseErr ErrParseFuel
parseTyAtoms (Succ f) ts = case startsTyAtom ts of
    False -> ParseOk (MkStep [] ts)
    True -> case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> case parseTyAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts2) -> ParseOk (MkStep (t : more) ts2)

--------------------------------------------------------------------------------
-- Coercion parsers (SCo and SRCo)
--------------------------------------------------------------------------------

parseCoAtom :: Nat -> List Token -> ParseResult (Step SCo)
parseCoAtom Zero _ = ParseErr ErrParseFuel
parseCoAtom (Succ f) (TokLParen : ts) = case parseCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep c ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep c ts2)
parseCoAtom _ (TokLower nm : ts) = ParseOk (MkStep (SCoVar nm) ts)
parseCoAtom _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseCoAtom _ [] = ParseErr ErrUnexpectedEof

parseCoAtoms :: Nat -> List Token -> ParseResult (Step (List SCo))
parseCoAtoms Zero _ = ParseErr ErrParseFuel
parseCoAtoms (Succ f) ts = case startsCoAtom ts of
    False -> ParseOk (MkStep [] ts)
    True -> case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> case parseCoAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts2) -> ParseOk (MkStep (c : more) ts2)

parseCo :: Nat -> List Token -> ParseResult (Step SCo)
parseCo Zero _ = ParseErr ErrParseFuel
parseCo (Succ f) (TokLParen : ts) = case parseCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep c ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep c ts2)
parseCo (Succ f) (TokLower nm : ts)
    | isKw kwRefl nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> ParseOk (MkStep (SCoRefl t) ts1)
    | isKw kwSym nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoSym c) ts1)
    | isKw kwTrans nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoTrans c1 c2) ts2)
    | isKw kwCon nm = case parseUpperName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep dnm ts1) -> case parseCoAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep cs ts2) -> ParseOk (MkStep (SCoCon dnm cs) ts2)
    | isKw kwPro nm = case parseUpperName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep cnm ts1) -> case parseLeadingAtTys f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep tys ts2) -> case parseCoAtoms f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep cs ts3) -> ParseOk (MkStep (SCoPro cnm tys cs) ts3)
    | isKw kwApp nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoApp c1 c2) ts2)
    | isKw kwAppL nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoAppL c) ts1)
    | isKw kwAppR nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoAppR c) ts1)
    | isKw kwNth nm = case ts of
        TokNat k : ts1 -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c ts2) -> ParseOk (MkStep (SCoNth k c) ts2)
        t : _ -> ParseErr (ErrUnexpectedTok t)
        [] -> ParseErr ErrUnexpectedEof
    | isKw kwStep nm = case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e1 ts1) -> case parseExprAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e2 ts2) -> ParseOk (MkStep (SCoStep e1 e2) ts2)
    | isKw kwCall nm = case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep fn ts1) -> case parseCoAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep cs ts2) -> ParseOk (MkStep (SCoCall fn cs) ts2)
    | isKw kwUnfold nm = case parseLowerName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep fnm ts1) -> case parseExprAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep args ts2) -> ParseOk (MkStep (SCoUnfold fnm args) ts2)
    | isKw kwEval nm = case ts of
        TokNat k : ts1 -> case parseExprAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e ts2) -> ParseOk (MkStep (SCoEval k e) ts2)
        t : _ -> ParseErr (ErrUnexpectedTok t)
        [] -> ParseErr ErrUnexpectedEof
    | isKw kwArr nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoArr c1 c2) ts2)
    | isKw kwDom nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoDom c) ts1)
    | isKw kwCod nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoCod c) ts1)
    | isKw kwPiDom nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SCoPiDom c) ts1)
    | isKw kwInst nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoInst c1 c2) ts2)
    | isKw kwInstR nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> ParseOk (MkStep (SCoInstR c1 c2) ts2)
    | isKw kwCoInst nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c1 ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c2 ts2) -> case parseCoAtom f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep c3 ts3) -> ParseOk (MkStep (SCoCoInst c1 c2 c3) ts3)
    | isKw kwGRefl nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> case parseCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep c ts2) -> ParseOk (MkStep (SCoGRefl t c) ts2)
    | otherwise = ParseOk (MkStep (SCoVar nm) ts)
parseCo _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseCo _ [] = ParseErr ErrUnexpectedEof

parseRCoAtom :: Nat -> List Token -> ParseResult (Step SRCo)
parseRCoAtom Zero _ = ParseErr ErrParseFuel
parseRCoAtom (Succ f) (TokLParen : ts) = case parseRCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep r ts2)
parseRCoAtom _ (TokLower nm : ts) = ParseOk (MkStep (SRCoVar nm) ts)
parseRCoAtom _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseRCoAtom _ [] = ParseErr ErrUnexpectedEof

parseRArgAtoms :: Nat -> List Token -> ParseResult (Step (List SRArg))
parseRArgAtoms Zero _ = ParseErr ErrParseFuel
parseRArgAtoms (Succ f) (TokLParen : TokLower nm : ts)
    | isKw kwNom nm = case parseCo f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case parseRArgAtoms f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep more ts3) -> ParseOk (MkStep (SRANom c : more) ts3)
    | isKw kwRep nm = case parseRCo f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case parseRArgAtoms f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep more ts3) -> ParseOk (MkStep (SRARep r : more) ts3)
    | isKw kwPhant nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t1 ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep t2 ts2) -> case expectTok TokRParen ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseRArgAtoms f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep more ts4) -> ParseOk (MkStep (SRAPhant t1 t2 : more) ts4)
    | otherwise = ParseOk (MkStep [] (TokLParen : TokLower nm : ts))
parseRArgAtoms _ ts = ParseOk (MkStep [] ts)

parseRCo :: Nat -> List Token -> ParseResult (Step SRCo)
parseRCo Zero _ = ParseErr ErrParseFuel
parseRCo (Succ f) (TokLParen : ts) = case parseRCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep r ts2)
parseRCo (Succ f) (TokLower nm : ts)
    | isKw kwRefl nm = case parseTyAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t ts1) -> ParseOk (MkStep (SRCoRefl t) ts1)
    | isKw kwSym nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SRCoSym r) ts1)
    | isKw kwTrans nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r1 ts1) -> case parseRCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep r2 ts2) -> ParseOk (MkStep (SRCoTrans r1 r2) ts2)
    | isKw kwSub nm = case parseCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts1) -> ParseOk (MkStep (SRCoSub c) ts1)
    | isKw kwNew nm = case parseUpperName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep dnm ts1) -> case parseLeadingAtTys f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep tys ts2) -> ParseOk (MkStep (SRCoNew dnm tys) ts2)
    | isKw kwCon nm = case parseUpperName ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep dnm ts1) -> case parseRArgAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep rargs ts2) -> ParseOk (MkStep (SRCoCon dnm rargs) ts2)
    | isKw kwArr nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r1 ts1) -> case parseRCoAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep r2 ts2) -> ParseOk (MkStep (SRCoArr r1 r2) ts2)
    | isKw kwDom nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SRCoDom r) ts1)
    | isKw kwCod nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> ParseOk (MkStep (SRCoCod r) ts1)
    | isKw kwInst nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> case parseTyAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep t ts2) -> ParseOk (MkStep (SRCoInst r t) ts2)
    | isKw kwInstR nm = case parseRCoAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts1) -> case parseExprAtom f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e ts2) -> ParseOk (MkStep (SRCoInstR r e) ts2)
    | otherwise = ParseOk (MkStep (SRCoVar nm) ts)
parseRCo _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseRCo _ [] = ParseErr ErrUnexpectedEof

--------------------------------------------------------------------------------
-- Expression parser (SExpr)
--------------------------------------------------------------------------------

parseExpr :: Nat -> List Token -> ParseResult (Step SExpr)
parseExpr Zero _ = ParseErr ErrParseFuel
parseExpr (Succ f) (TokLam : TokKwForeach : TokLParen : TokLower nm : TokColonColon : ts) =
    case parseTy f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep a ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case expectTok TokArrow ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseExpr f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep b ts4) -> ParseOk (MkStep (SELamR Required nm a b) ts4)
parseExpr (Succ f) (TokLam : TokKwForeach : TokLBrace : TokLower nm : TokColonColon : ts) =
    case parseTy f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep a ts1) -> case expectTok TokRBrace ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case expectTok TokArrow ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseExpr f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep b ts4) -> ParseOk (MkStep (SELamR Specified nm a b) ts4)
parseExpr (Succ f) (TokLam : TokTilde : TokLParen : ts) =
    case parseMaybeBinder ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep mnm ts1) -> case expectTok TokColonColon ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case parseTy f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep l ts3) -> case expectTok TokTilde ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk ts4 -> case parseTy f ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep r ts5) -> case expectTok TokRParen ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk ts6 -> case expectTok TokArrow ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk ts7 -> case parseExpr f ts7 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep b ts8) -> ParseOk (MkStep (SECoLam mnm l r b) ts8)
parseExpr (Succ f) (TokLam : TokTildeR : TokLParen : ts) =
    case parseMaybeBinder ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep mnm ts1) -> case expectTok TokColonColon ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case parseTy f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep l ts3) -> case expectTok TokTildeR ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk ts4 -> case parseTy f ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep r ts5) -> case expectTok TokRParen ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk ts6 -> case expectTok TokArrow ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk ts7 -> case parseExpr f ts7 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep b ts8) -> ParseOk (MkStep (SECoLamR mnm l r b) ts8)
parseExpr (Succ f) (TokLam : TokLParen : TokLower nm : TokColonColon : ts) =
    case parseTy f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep a ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case expectTok TokArrow ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseExpr f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep b ts4) -> ParseOk (MkStep (SELam nm a b) ts4)
parseExpr (Succ f) (TokTyLam : TokLParen : TokLower nm : TokColonColon : ts) =
    case parseKind f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep k ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case expectTok TokArrow ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseExpr f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep b ts4) -> ParseOk (MkStep (SETLam nm k b) ts4)
parseExpr (Succ f) (TokKwLet : TokLParen : TokLower nm : TokColonColon : ts) =
    case parseTy f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep a ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case expectTok TokEq ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseExpr f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep e1 ts4) -> case expectTok TokKwIn ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk ts5 -> case parseExpr f ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep e2 ts6) -> ParseOk (MkStep (SELet nm a e1 e2) ts6)
parseExpr (Succ f) (TokKwFix : TokLParen : TokLower nm : TokColonColon : ts) =
    case parseTy f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep a ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case expectTok TokArrow ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseExpr f ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep b ts4) -> ParseOk (MkStep (SEFix nm a b) ts4)
parseExpr (Succ f) (TokKwCase : ts) =
    case parseCaseHeader f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkCaseHeader scrut scrutTy resTy ts1) -> case parseAlts f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep alts ts2) -> case expectTok TokRBrace ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> ParseOk (MkStep (SECase scrut scrutTy resTy alts) ts3)
parseExpr (Succ f) (TokKwCaseR : ts) =
    case parseCaseHeader f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkCaseHeader scrut scrutTy resTy ts1) -> case parseAltRs f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep alts ts2) -> case expectTok TokRBrace ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> ParseOk (MkStep (SECaseR scrut scrutTy resTy alts) ts3)
parseExpr (Succ f) (TokKwAbsurd : ts) = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> case parseCoAtom f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts2) -> ParseOk (MkStep (SEAbsurd r c) ts2)
parseExpr (Succ f) (TokKwCast : ts) = case parseExprAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep e ts1) -> case parseCoAtom f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep c ts2) -> ParseOk (MkStep (SECast e c) ts2)
parseExpr (Succ f) (TokKwCastR : ts) = case parseExprAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep e ts1) -> case parseRCoAtom f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts2) -> ParseOk (MkStep (SECastR e r) ts2)
parseExpr (Succ f) (TokKwWrap : ts) = case parseUpperName ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep nm ts1) -> case parseLeadingAtTys f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep tys ts2) -> case parseExprAtom f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e ts3) -> ParseOk (MkStep (SENewWrap nm tys e) ts3)
parseExpr (Succ f) (TokKwUnwrap : ts) = case parseUpperName ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep nm ts1) -> case parseLeadingAtTys f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep tys ts2) -> case parseExprAtom f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep e ts3) -> ParseOk (MkStep (SENewUnwrap nm tys e) ts3)
parseExpr (Succ f) (TokKwPack : ts) = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep schema ts1) -> case expectTok TokAt ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseTyAtom f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep w ts3) -> case parseExprAtom f ts3 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep e ts4) -> ParseOk (MkStep (SEPack schema w e) ts4)
parseExpr (Succ f) (TokKwUnpack : TokLParen : TokLower wnm : TokComma : TokLower xnm : TokRParen : TokEq : TokLParen : ts) =
    case parseExpr f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep p ts1) -> case expectTok TokColonColon ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case parseTy f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep schema ts3) -> case expectTok TokRParen ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk ts4 -> case expectTok TokKwReturning ts4 of
                        ParseErr err -> ParseErr err
                        ParseOk ts5 -> case parseTy f ts5 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep resTy ts6) -> case expectTok TokKwIn ts6 of
                                ParseErr err -> ParseErr err
                                ParseOk ts7 -> case parseExpr f ts7 of
                                    ParseErr err -> ParseErr err
                                    ParseOk (MkStep body ts8) -> ParseOk (MkStep (SEUnpack wnm xnm schema p resTy body) ts8)
parseExpr (Succ f) ts = case parseExprApp f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep e ts1) -> parseCastTail f e ts1

data CaseHeader = MkCaseHeader SExpr STy STy (List Token)

parseCaseHeader :: Nat -> List Token -> ParseResult CaseHeader
parseCaseHeader Zero _ = ParseErr ErrParseFuel
parseCaseHeader (Succ f) (TokLParen : ts) = case parseExpr f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep scrut ts1) -> case expectTok TokColonColon ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseTy f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep scrutTy ts3) -> case expectTok TokRParen ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case expectTok TokKwReturning ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk ts5 -> case parseTy f ts5 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep resTy ts6) -> case expectTok TokKwOf ts6 of
                            ParseErr err -> ParseErr err
                            ParseOk ts7 -> case expectTok TokLBrace ts7 of
                                ParseErr err -> ParseErr err
                                ParseOk ts8 -> ParseOk (MkCaseHeader scrut scrutTy resTy ts8)
parseCaseHeader _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseCaseHeader _ [] = ParseErr ErrUnexpectedEof

parseLowerNames :: Nat -> List Token -> ParseResult (Step (List Name))
parseLowerNames Zero _ = ParseErr ErrParseFuel
parseLowerNames (Succ f) (TokLower nm : ts) = case parseLowerNames f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep more ts1) -> ParseOk (MkStep (nm : more) ts1)
parseLowerNames (Succ f) (TokUnder : ts) = case parseLowerNames f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep more ts1) -> ParseOk (MkStep (MkName (bUnder : []) : more) ts1)
parseLowerNames _ ts = ParseOk (MkStep [] ts)

parseAlts :: Nat -> List Token -> ParseResult (Step (List SAlt))
parseAlts Zero _ = ParseErr ErrParseFuel
parseAlts _ (TokRBrace : ts) = ParseOk (MkStep [] (TokRBrace : ts))
parseAlts (Succ f) (TokUpper cname : ts) = case parseLowerNames f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep binders ts1) -> case expectTok TokArrow ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseExpr f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep body ts3) -> case ts3 of
                TokRBrace : _ -> ParseOk (MkStep (SAlt cname binders body : []) ts3)
                TokSemi : ts4 -> case parseAlts f ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep more ts5) -> ParseOk (MkStep (SAlt cname binders body : more) ts5)
                _ -> ParseErr (ErrExpectedTok TokSemi)
parseAlts _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseAlts _ [] = ParseErr ErrUnexpectedEof

parseAltRs :: Nat -> List Token -> ParseResult (Step (List SAltR))
parseAltRs Zero _ = ParseErr ErrParseFuel
parseAltRs _ (TokRBrace : ts) = ParseOk (MkStep [] (TokRBrace : ts))
parseAltRs (Succ f) (TokUpper cname : ts) = case parseLowerNames f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep binders ts1) -> case expectTok TokLBrack ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseLowerName ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep eqNm ts3) -> case expectTok TokRBrack ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case expectTok TokArrow ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk ts5 -> case parseExpr f ts5 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep body ts6) -> case ts6 of
                            TokRBrace : _ -> ParseOk (MkStep (SAltR cname binders eqNm body : []) ts6)
                            TokSemi : ts7 -> case parseAltRs f ts7 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep more ts8) ->
                                    ParseOk (MkStep (SAltR cname binders eqNm body : more) ts8)
                            _ -> ParseErr (ErrExpectedTok TokSemi)
parseAltRs _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseAltRs _ [] = ParseErr ErrUnexpectedEof

parseCastTail :: Nat -> SExpr -> List Token -> ParseResult (Step SExpr)
parseCastTail Zero _ _ = ParseErr ErrParseFuel
parseCastTail (Succ f) e (TokCast : ts) = case parseCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep c ts1) -> parseCastTail f (SECast e c) ts1
parseCastTail (Succ f) e (TokCastR : ts) = case parseRCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> parseCastTail f (SECastR e r) ts1
parseCastTail _ e ts = ParseOk (MkStep e ts)

parseExprApp :: Nat -> List Token -> ParseResult (Step SExpr)
parseExprApp Zero _ = ParseErr ErrParseFuel
parseExprApp (Succ f) (TokUpper cname : ts) =
    case parseLeadingAtTys f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep tys ts1) -> case parseConArgs f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep args ts2) -> ParseOk (MkStep (SECon cname tys args) ts2)
parseExprApp (Succ f) ts = case parseExprAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep hd ts1) -> parseExprAppLoop f hd ts1

parseConArgs :: Nat -> List Token -> ParseResult (Step (List SConArg))
parseConArgs Zero _ = ParseErr ErrParseFuel
parseConArgs (Succ f) (TokLBrace : TokAt : ts) = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> case expectTok TokRBrace ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseConArgs f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts3) -> ParseOk (MkStep (SArgTy t : more) ts3)
parseConArgs (Succ f) (TokLBrace : TokTilde : ts) = case parseCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep c ts1) -> case expectTok TokRBrace ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseConArgs f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts3) -> ParseOk (MkStep (SArgCo c : more) ts3)
parseConArgs (Succ f) (TokLBrace : TokTildeR : ts) = case parseRCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> case expectTok TokRBrace ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseConArgs f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts3) -> ParseOk (MkStep (SArgRCo r : more) ts3)
parseConArgs (Succ f) ts = case startsExprAtom ts of
    False -> ParseOk (MkStep [] ts)
    True -> case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> case parseConArgs f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts2) -> ParseOk (MkStep (SArgTm e : more) ts2)

parseExprAppLoop :: Nat -> SExpr -> List Token -> ParseResult (Step SExpr)
parseExprAppLoop Zero _ _ = ParseErr ErrParseFuel
parseExprAppLoop (Succ f) acc (TokAt : ts) = case parseTyAtom f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> parseExprAppLoop f (SETApp acc t) ts1
parseExprAppLoop (Succ f) acc (TokLBrace : TokTilde : ts) = case parseCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep c ts1) -> case expectTok TokRBrace ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> parseExprAppLoop f (SECoApp acc c) ts2
parseExprAppLoop (Succ f) acc (TokLBrace : TokTildeR : ts) = case parseRCo f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep r ts1) -> case expectTok TokRBrace ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> parseExprAppLoop f (SECoAppR acc r) ts2
parseExprAppLoop (Succ f) acc ts = case startsExprAtom ts of
    False -> ParseOk (MkStep acc ts)
    True -> case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep arg ts1) -> parseExprAppLoop f (SEApp acc arg) ts1

parseExprAtom :: Nat -> List Token -> ParseResult (Step SExpr)
parseExprAtom Zero _ = ParseErr ErrParseFuel
parseExprAtom _ (TokLower nm : ts) = ParseOk (MkStep (SEVar nm) ts)
parseExprAtom _ (TokUpper cname : ts) = ParseOk (MkStep (SECon cname [] []) ts)
parseExprAtom _ (TokKwMatchable : ts) = ParseOk (MkStep (SEMatch Matchable) ts)
parseExprAtom _ (TokKwUnmatchable : ts) = ParseOk (MkStep (SEMatch Unmatchable) ts)
parseExprAtom (Succ f) (TokLParen : ts) = case parseExpr f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep e ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> ParseOk (MkStep e ts2)
parseExprAtom _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseExprAtom _ [] = ParseErr ErrUnexpectedEof

parseExprAtoms :: Nat -> List Token -> ParseResult (Step (List SExpr))
parseExprAtoms Zero _ = ParseErr ErrParseFuel
parseExprAtoms (Succ f) ts = case startsExprAtom ts of
    False -> ParseOk (MkStep [] ts)
    True -> case parseExprAtom f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep e ts1) -> case parseExprAtoms f ts1 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep more ts2) -> ParseOk (MkStep (e : more) ts2)

--------------------------------------------------------------------------------
-- Declarations, definitions, modules, and programs
--------------------------------------------------------------------------------

parseParams :: Nat -> List Token -> ParseResult (Step (List SParam))
parseParams Zero _ = ParseErr ErrParseFuel
parseParams (Succ f) (TokLParen : TokLower nm : TokColonColon : ts) =
    case parseKind f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep k ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case parseParams f ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep more ts3) -> ParseOk (MkStep (SParam nm k : more) ts3)
parseParams _ ts = ParseOk (MkStep [] ts)

parseConSlots :: Nat -> Name -> List Token -> ParseResult (Step (List SSlot))
parseConSlots Zero _ _ = ParseErr ErrParseFuel
parseConSlots (Succ f) dnm (TokKwForall : ts) = parseForallSlots f dnm ts
parseConSlots (Succ f) dnm (TokKwForeach : TokLParen : TokLower nm : TokColonColon : ts) =
    case parseTy f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep a ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk ts2 -> case expectTok TokArrow ts2 of
                ParseErr err -> ParseErr err
                ParseOk ts3 -> case parseConSlots f dnm ts3 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep more ts4) -> ParseOk (MkStep (SSRField nm a : more) ts4)
parseConSlots (Succ f) dnm (TokLParen : TokLower c : TokColonColon : ts) =
    parseSlotEqAfterBinder f dnm (Just c) ts
parseConSlots (Succ f) dnm (TokLParen : TokUnder : TokColonColon : ts) =
    parseSlotEqAfterBinder f dnm Nothing ts
parseConSlots (Succ f) dnm (TokLParen : ts) = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t1 (TokTilde : ts1)) -> case parseTy f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t2 ts2) -> case expectTok TokRParen ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case expectTok TokFatArrow ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseConSlots f dnm ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep more ts5) -> ParseOk (MkStep (SSEq Nothing t1 t2 : more) ts5)
    ParseOk (MkStep t1 (TokTildeR : ts1)) -> case parseTy f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep t2 ts2) -> case expectTok TokRParen ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case expectTok TokFatArrow ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseConSlots f dnm ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep more ts5) -> ParseOk (MkStep (SSEqR t1 t2 : more) ts5)
    ParseOk (MkStep t1 ts1) -> case expectTok TokRParen ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseTyAppLoop f t1 ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep tFull ts3) -> finishSlotOrResult f dnm tFull ts3
parseConSlots (Succ f) dnm ts = case parseTyApp f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep t ts1) -> finishSlotOrResult f dnm t ts1

parseForallSlots :: Nat -> Name -> List Token -> ParseResult (Step (List SSlot))
parseForallSlots Zero _ _ = ParseErr ErrParseFuel
parseForallSlots (Succ f) dnm (TokLParen : TokLower nm : TokColonColon : ts) =
    case parseKind f ts of
        ParseErr err -> ParseErr err
        ParseOk (MkStep k ts1) -> case expectTok TokRParen ts1 of
            ParseErr err -> ParseErr err
            ParseOk (TokDot : ts2) -> case parseConSlots f dnm ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep more ts3) -> ParseOk (MkStep (SSEx nm k : more) ts3)
            ParseOk ts2 -> case parseForallSlots f dnm ts2 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep more ts3) -> ParseOk (MkStep (SSEx nm k : more) ts3)
parseForallSlots _ _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseForallSlots _ _ [] = ParseErr ErrUnexpectedEof

parseSlotEqAfterBinder :: Nat -> Name -> Maybe Name -> List Token -> ParseResult (Step (List SSlot))
parseSlotEqAfterBinder Zero _ _ _ = ParseErr ErrParseFuel
parseSlotEqAfterBinder (Succ f) dnm mnm ts = case parseTy f ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep l (TokTilde : ts1)) -> case parseTy f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts2) -> case expectTok TokRParen ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case expectTok TokFatArrow ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseConSlots f dnm ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep more ts5) -> ParseOk (MkStep (SSEq mnm l r : more) ts5)
    ParseOk (MkStep l (TokTildeR : ts1)) -> case parseTy f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep r ts2) -> case expectTok TokRParen ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case expectTok TokFatArrow ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseConSlots f dnm ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep more ts5) -> ParseOk (MkStep (SSEqR l r : more) ts5)
    ParseOk (MkStep _ (t : _)) -> ParseErr (ErrUnexpectedTok t)
    ParseOk (MkStep _ []) -> ParseErr ErrUnexpectedEof

finishSlotOrResult :: Nat -> Name -> STy -> List Token -> ParseResult (Step (List SSlot))
finishSlotOrResult Zero _ _ _ = ParseErr ErrParseFuel
finishSlotOrResult (Succ f) dnm t (TokArrow : ts) = case parseConSlots f dnm ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep more ts1) -> ParseOk (MkStep (SSField t : more) ts1)
finishSlotOrResult _ dnm t ts = case tyHeadCon t of
    Just hd -> case sameName hd dnm of
        True -> ParseOk (MkStep [] ts)
        False -> ParseErr (ErrBadConResult dnm)
    Nothing -> ParseErr (ErrBadConResult dnm)

parseCons :: Nat -> Name -> List Token -> ParseResult (Step (List SCon))
parseCons Zero _ _ = ParseErr ErrParseFuel
parseCons _ _ (TokRBrace : ts) = ParseOk (MkStep [] (TokRBrace : ts))
parseCons (Succ f) dnm (TokUpper cname : ts) = case expectTok TokColonColon ts of
    ParseErr err -> ParseErr err
    ParseOk ts1 -> case parseConSlots f dnm ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep slots ts2) -> case ts2 of
            TokRBrace : _ -> ParseOk (MkStep (SCon cname slots : []) ts2)
            TokSemi : ts3 -> case parseCons f dnm ts3 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep more ts4) -> ParseOk (MkStep (SCon cname slots : more) ts4)
            _ -> ParseErr (ErrExpectedTok TokSemi)
parseCons _ _ (t : _) = ParseErr (ErrUnexpectedTok t)
parseCons _ _ [] = ParseErr ErrUnexpectedEof

parseDecls :: Nat -> List Token -> ParseResult (Step (List SDecl))
parseDecls Zero _ = ParseErr ErrParseFuel
parseDecls (Succ f) (TokKwData : ts) = case parseUpperName ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep dnm ts1) -> case parseParams f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep params ts2) -> case expectTok TokKwWhere ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case expectTok TokLBrace ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseCons f dnm ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep cons ts5) -> case expectTok TokRBrace ts5 of
                        ParseErr err -> ParseErr err
                        ParseOk ts6 -> case expectTok TokSemi ts6 of
                            ParseErr err -> ParseErr err
                            ParseOk ts7 -> case parseDecls f ts7 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep more ts8) ->
                                    ParseOk (MkStep (SDataDecl dnm params cons : more) ts8)
parseDecls (Succ f) (TokKwNewtype : ts) = case parseUpperName ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep dnm ts1) -> case parseParams f ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep params ts2) -> case expectTok TokEq ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case parseUpperName ts3 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep cname ts4) -> case parseTy f ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep repTy ts5) -> case expectTok TokSemi ts5 of
                        ParseErr err -> ParseErr err
                        ParseOk ts6 -> case parseDecls f ts6 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep more ts7) ->
                                ParseOk (MkStep (SNewDecl dnm params cname repTy : more) ts7)
parseDecls _ ts = ParseOk (MkStep [] ts)

parseOptionalEqName :: Name -> List Token -> ParseResult (Step Name)
parseOptionalEqName _ (TokLBrack : TokLower eqNm : TokRBrack : ts) = ParseOk (MkStep eqNm ts)
parseOptionalEqName _ (TokLBrack : t : _) = ParseErr (ErrUnexpectedTok t)
parseOptionalEqName _ (TokLBrack : []) = ParseErr ErrUnexpectedEof
parseOptionalEqName fnm ts = ParseOk (MkStep (defaultEqName fnm) ts)

parseDefs :: Nat -> List Token -> ParseResult (Step (List SDef))
parseDefs Zero _ = ParseErr ErrParseFuel
parseDefs (Succ f) (TokKwDef : ts) = case parseLowerName ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep fnm ts1) -> case expectTok TokColonColon ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseTy f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep ty ts3) -> case expectTok TokEq ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseExpr f ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep body ts5) -> case expectTok TokSemi ts5 of
                        ParseErr err -> ParseErr err
                        ParseOk ts6 -> case parseDefs f ts6 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep more ts7) -> ParseOk (MkStep (SDefOpaque fnm ty body : more) ts7)
parseDefs (Succ f) (TokKwTransparent : ts) = parseTransparentDef f ts
parseDefs (Succ f) (TokKwFun : ts) = parseTransparentDef f ts
parseDefs (Succ f) (TokKwAssume : ts) = case parseLowerName ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep fnm ts1) -> case expectTok TokColonColon ts1 of
        ParseErr err -> ParseErr err
        ParseOk ts2 -> case parseTy f ts2 of
            ParseErr err -> ParseErr err
            ParseOk (MkStep ty ts3) -> case expectTok TokSemi ts3 of
                ParseErr err -> ParseErr err
                ParseOk ts4 -> case parseDefs f ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk (MkStep more ts5) -> ParseOk (MkStep (SDefAssumed fnm ty : more) ts5)
parseDefs _ ts = ParseOk (MkStep [] ts)

parseTransparentDef :: Nat -> List Token -> ParseResult (Step (List SDef))
parseTransparentDef Zero _ = ParseErr ErrParseFuel
parseTransparentDef (Succ f) ts = case parseLowerName ts of
    ParseErr err -> ParseErr err
    ParseOk (MkStep fnm ts1) -> case parseOptionalEqName fnm ts1 of
        ParseErr err -> ParseErr err
        ParseOk (MkStep eqNm ts2) -> case expectTok TokColonColon ts2 of
            ParseErr err -> ParseErr err
            ParseOk ts3 -> case parseTy f ts3 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep ty ts4) -> case expectTok TokEq ts4 of
                    ParseErr err -> ParseErr err
                    ParseOk ts5 -> case parseExpr f ts5 of
                        ParseErr err -> ParseErr err
                        ParseOk (MkStep body ts6) -> case expectTok TokSemi ts6 of
                            ParseErr err -> ParseErr err
                            ParseOk ts7 -> case parseDefs f ts7 of
                                ParseErr err -> ParseErr err
                                ParseOk (MkStep more ts8) ->
                                    ParseOk (MkStep (SDefTransparent fnm eqNm ty body : more) ts8)

-- | Parse a token stream into a 'SModule'.
parseTokensModule :: List Token -> ParseResult SModule
parseTokensModule toks =
    let fuel = mul8 (Succ (lenTokens toks))
     in case parseDecls fuel toks of
            ParseErr err -> ParseErr err
            ParseOk (MkStep decls ts1) -> case parseDefs fuel ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep defs ts2) -> case eatOptionalSemi ts2 of
                    [] -> ParseOk (SModule decls defs)
                    _ -> ParseErr ErrTrailingTokens

-- | Parse a token stream into a closed 'SProgram'.
parseTokensProgram :: List Token -> ParseResult SProgram
parseTokensProgram toks =
    let fuel = mul8 (Succ (lenTokens toks))
     in case parseDecls fuel toks of
            ParseErr err -> ParseErr err
            ParseOk (MkStep decls ts1) -> case parseDefs fuel ts1 of
                ParseErr err -> ParseErr err
                ParseOk (MkStep defs ts2) -> case expectTok TokKwMain ts2 of
                    ParseErr err -> ParseErr err
                    ParseOk ts3 -> case expectTok TokEq ts3 of
                        ParseErr err -> ParseErr err
                        ParseOk ts4 -> case parseExpr fuel ts4 of
                            ParseErr err -> ParseErr err
                            ParseOk (MkStep entry ts5) -> case eatOptionalSemi ts5 of
                                [] -> ParseOk (SProgram decls defs entry)
                                _ -> ParseErr ErrTrailingTokens

-- | Lex and parse raw bytes into a surface module ('SModule').
parseModule :: List Binary -> ParseResult SModule
parseModule bs = case lexBytes bs of
    ParseErr err -> ParseErr err
    ParseOk toks -> parseTokensModule toks

-- | Lex and parse raw bytes into a closed surface program ('SProgram').
parseProgram :: List Binary -> ParseResult SProgram
parseProgram bs = case lexBytes bs of
    ParseErr err -> ParseErr err
    ParseOk toks -> parseTokensProgram toks
