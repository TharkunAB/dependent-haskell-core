{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain algebraic syntax, capture-avoiding substitution, structural equality,
and total bidirectional certificate checker for a compact Edinburgh LF /
lambda-Pi-modulo calculus (Harper, Honsell & Plotkin 1993; Cousineau & Dowek
2007).

Kept in a dedicated plain-ADT module so every substitution, conversion-witness
checker, and type-synthesis helper exports compiled source tables before
"Data.Logic.LF.Properties.Dependent" proves machine-checked soundness ('checkLFObjSound').
-}
module Data.Logic.LF.Dependent (
    -- * Compact LF / lambda-Pi-modulo syntax
    LFKind (..),
    LFFam (..),
    LFObj (..),
    LOEq (..),
    LFEq (..),
    LFSig (..),
    LFCtx,

    -- * Structural sizes (fuel bounds)
    lfFamSize (..),
    lfKindSize (..),
    lfObjSize (..),

    -- * De Bruijn shifting and substitution
    shiftObj (..),
    shiftFam (..),
    shiftKind (..),
    shiftLOEq (..),
    shiftLFEq (..),
    substObjVar (..),
    substObj (..),
    substFam (..),
    substKind (..),
    substLOEq (..),
    substLFEq (..),

    -- * Structural boolean equality
    eqObj (..),
    eqFam (..),
    eqKind (..),

    -- * Signature and context lookup
    sigFamDecls (..),
    sigObjDecls (..),
    sigRules (..),
    lookupKind (..),
    lookupFam (..),
    shiftMaybeFam (..),
    lookupCtx (..),
    lookupRule (..),

    -- * Conversion-certificate checking (beta + signature rewrite rules)
    checkLOEqSym (..),
    checkLOEqTransArgs (..),
    checkLOEqTrans2 (..),
    checkLOEqTrans1 (..),
    checkLOEqLam (..),
    checkLOEqApp2 (..),
    checkLOEqApp1 (..),
    checkLOEq (..),
    checkLFEqSym (..),
    checkLFEqTransArgs (..),
    checkLFEqTrans2 (..),
    checkLFEqTrans1 (..),
    checkLFEqPi2 (..),
    checkLFEqPi1 (..),
    checkLFEqApp2 (..),
    checkLFEqApp1 (..),
    checkLFEqRuleArgs (..),
    checkLFEqRule (..),
    checkLFEq (..),

    -- * Fuel-bounded total LF checker and top-level API
    eqFamCheck (..),
    wfLFKindPi (..),
    wfLFKindAt (..),
    synthLFFamPi (..),
    synthLFFamAppCheck (..),
    synthLFFamApp2 (..),
    synthLFFamApp1 (..),
    synthLFFamAt (..),
    synthLFObjLam2 (..),
    synthLFObjLam1 (..),
    synthLFObjAppCheck (..),
    synthLFObjApp2 (..),
    synthLFObjApp1 (..),
    synthLFObjCastCheck (..),
    synthLFObjCast2 (..),
    synthLFObjCast1 (..),
    synthLFObjAt (..),
    wfLFKind (..),
    synthLFFam (..),
    synthLFObj (..),
    checkLFObjRes (..),
    checkLFObj (..),
) where

import Data.Combinator.Dependent (andBool (..))
import Data.List.Thinning.Dependent (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..), eqNat (..), plus (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Compact LF / lambda-Pi-modulo proof certificates]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following the Edinburgh Logical Framework (Harper, Honsell & Plotkin, "A
Framework for Defining Logics", JACM 40(1):143-184, 1993) and Dedukti's
lambda-Pi calculus modulo rewriting (Cousineau & Dowek, "Embedding Pure Type
Systems in the Lambda-Pi-Calculus Modulo", TLCA 2007, LNCS 4583:102-117), a
proof certificate consists of:

  * Kinds ('LFKind'): @Type@ and dependent products @Pi (x : A). K@.
  * Type families ('LFFam'): signature constants @LFCon c@, dependent products
    @LFPi A B@, and family application @LFApp A M@.
  * Proof objects ('LFObj'): de Bruijn variables @LOVar x@, signature constants
    @LOCon c@, lambdas @LOLam A M@, applications @LOApp M N@, and explicit
    conversion casts @LOCast M eq@.
  * Explicit conversion witnesses ('LFEq', 'LOEq'): reflexivity, symmetry,
    transitivity, structural congruences, object beta-reduction ('LOEBeta'),
    and signature rewrite rules ('LEQRule').

Carrying explicit conversion witnesses ('LFEq'/'LOEq') inside 'LOCast' keeps
the checker ('checkLFObj') strictly linear-time, deterministic, and 100% total
without needing an untrusted normalization oracle. Fuel bounds ('lfObjSize',
'lfFamSize', 'lfKindSize') are computed automatically from the AST size so
every mutually recursive typing call decreases strictly on one 'Nat' argument.
-}

-- | LF kinds: @Type@ and dependent function kinds @Pi (x : A). K@.
data LFKind
    = LKType
    | LKPi LFFam LFKind
    deriving (Eq, Show)

-- | LF type families: signature constant, dependent product, or family application.
data LFFam
    = LFCon Nat
    | LFPi LFFam LFFam
    | LFApp LFFam LFObj
    deriving (Eq, Show)

-- | LF proof objects: variable, signature constant, lambda, application, or cast.
data LFObj
    = LOVar Nat
    | LOCon Nat
    | LOLam LFFam LFObj
    | LOApp LFObj LFObj
    | LOCast LFObj LFEq
    deriving (Eq, Show)

-- | Explicit object-level conversion certificate (beta + congruence).
data LOEq
    = LOERefl LFObj
    | LOESym LOEq
    | LOETrans LOEq LOEq
    | LOEBeta LFFam LFObj LFObj
    | LOELam LFFam LOEq
    | LOEApp LOEq LOEq
    deriving (Eq, Show)

-- | Explicit family-level conversion certificate (congruence + signature rewrite rules).
data LFEq
    = LEQRefl LFFam
    | LEQSym LFEq
    | LEQTrans LFEq LFEq
    | LEQPi LFEq LFEq
    | LEQApp LFEq LOEq
    | LEQRule Nat LFFam LFFam
    deriving (Eq, Show)

-- | LF signature: constant family kinds, constant object types, and rewrite rules.
data LFSig = MkLFSig (List LFKind) (List LFFam) (List (Tuple2 LFFam LFFam))
    deriving (Eq, Show)

-- | Reverse-indexed de Bruijn context of local variable types.
type LFCtx = List LFFam

--------------------------------------------------------------------------------
-- Structural sizes (automatic fuel bounds for total bidirectional checking)
--------------------------------------------------------------------------------

-- | Structural AST size of an 'LFFam'.
lfFamSize :: LFFam -> Nat
lfFamSize (LFCon _) = Succ Zero
lfFamSize (LFPi a b) = Succ (plus (lfFamSize a) (lfFamSize b))
lfFamSize (LFApp a m) = Succ (plus (lfFamSize a) (lfObjSize m))

-- | Structural AST size of an 'LFKind'.
lfKindSize :: LFKind -> Nat
lfKindSize LKType = Succ Zero
lfKindSize (LKPi a k) = Succ (plus (lfFamSize a) (lfKindSize k))

-- | Structural AST size of an 'LFObj'.
lfObjSize :: LFObj -> Nat
lfObjSize (LOVar _) = Succ Zero
lfObjSize (LOCon _) = Succ Zero
lfObjSize (LOLam a m) = Succ (plus (lfFamSize a) (lfObjSize m))
lfObjSize (LOApp m n) = Succ (plus (lfObjSize m) (lfObjSize n))
lfObjSize (LOCast m _) = Succ (lfObjSize m)

--------------------------------------------------------------------------------
-- De Bruijn shifting and capture-avoiding substitution
--------------------------------------------------------------------------------

-- | Shift free de Bruijn variables @>= c@ in an 'LFObj' up by 1.
shiftObj :: Nat -> LFObj -> LFObj
shiftObj c (LOVar x) = LOVar (shiftVar c x)
shiftObj _ (LOCon k) = LOCon k
shiftObj c (LOLam a m) = LOLam (shiftFam c a) (shiftObj (Succ c) m)
shiftObj c (LOApp m n) = LOApp (shiftObj c m) (shiftObj c n)
shiftObj c (LOCast m eq) = LOCast (shiftObj c m) (shiftLFEq c eq)

-- | Shift free de Bruijn variables @>= c@ in an 'LFFam' up by 1.
shiftFam :: Nat -> LFFam -> LFFam
shiftFam _ (LFCon k) = LFCon k
shiftFam c (LFPi a b) = LFPi (shiftFam c a) (shiftFam (Succ c) b)
shiftFam c (LFApp a m) = LFApp (shiftFam c a) (shiftObj c m)

-- | Shift free de Bruijn variables @>= c@ in an 'LFKind' up by 1.
shiftKind :: Nat -> LFKind -> LFKind
shiftKind _ LKType = LKType
shiftKind c (LKPi a k) = LKPi (shiftFam c a) (shiftKind (Succ c) k)

-- | Shift free de Bruijn variables @>= c@ in an 'LOEq' up by 1.
shiftLOEq :: Nat -> LOEq -> LOEq
shiftLOEq c (LOERefl m) = LOERefl (shiftObj c m)
shiftLOEq c (LOESym e) = LOESym (shiftLOEq c e)
shiftLOEq c (LOETrans e1 e2) = LOETrans (shiftLOEq c e1) (shiftLOEq c e2)
shiftLOEq c (LOEBeta a m n) = LOEBeta (shiftFam c a) (shiftObj (Succ c) m) (shiftObj c n)
shiftLOEq c (LOELam a e) = LOELam (shiftFam c a) (shiftLOEq (Succ c) e)
shiftLOEq c (LOEApp e1 e2) = LOEApp (shiftLOEq c e1) (shiftLOEq c e2)

-- | Shift free de Bruijn variables @>= c@ in an 'LFEq' up by 1.
shiftLFEq :: Nat -> LFEq -> LFEq
shiftLFEq c (LEQRefl a) = LEQRefl (shiftFam c a)
shiftLFEq c (LEQSym e) = LEQSym (shiftLFEq c e)
shiftLFEq c (LEQTrans e1 e2) = LEQTrans (shiftLFEq c e1) (shiftLFEq c e2)
shiftLFEq c (LEQPi e1 e2) = LEQPi (shiftLFEq c e1) (shiftLFEq (Succ c) e2)
shiftLFEq c (LEQApp e1 e2) = LEQApp (shiftLFEq c e1) (shiftLOEq c e2)
shiftLFEq c (LEQRule r a b) = LEQRule r (shiftFam c a) (shiftFam c b)

-- | Variable-substitution helper for 'substObj'.
substObjVar :: LFObj -> Maybe Nat -> LFObj
substObjVar u Nothing = u
substObjVar _ (Just y) = LOVar y

-- | Substitute object @u@ for de Bruijn variable @c@ in an 'LFObj'.
substObj :: Nat -> LFObj -> LFObj -> LFObj
substObj c u (LOVar x) = substObjVar u (thick c x)
substObj _ _ (LOCon k) = LOCon k
substObj c u (LOLam a m) = LOLam (substFam c u a) (substObj (Succ c) (shiftObj Zero u) m)
substObj c u (LOApp m n) = LOApp (substObj c u m) (substObj c u n)
substObj c u (LOCast m eq) = LOCast (substObj c u m) (substLFEq c u eq)

-- | Substitute object @u@ for de Bruijn variable @c@ in an 'LFFam'.
substFam :: Nat -> LFObj -> LFFam -> LFFam
substFam _ _ (LFCon k) = LFCon k
substFam c u (LFPi a b) = LFPi (substFam c u a) (substFam (Succ c) (shiftObj Zero u) b)
substFam c u (LFApp a m) = LFApp (substFam c u a) (substObj c u m)

-- | Substitute object @u@ for de Bruijn variable @c@ in an 'LFKind'.
substKind :: Nat -> LFObj -> LFKind -> LFKind
substKind _ _ LKType = LKType
substKind c u (LKPi a k) = LKPi (substFam c u a) (substKind (Succ c) (shiftObj Zero u) k)

-- | Substitute object @u@ for de Bruijn variable @c@ in an 'LOEq'.
substLOEq :: Nat -> LFObj -> LOEq -> LOEq
substLOEq c u (LOERefl m) = LOERefl (substObj c u m)
substLOEq c u (LOESym e) = LOESym (substLOEq c u e)
substLOEq c u (LOETrans e1 e2) = LOETrans (substLOEq c u e1) (substLOEq c u e2)
substLOEq c u (LOEBeta a m n) = LOEBeta (substFam c u a) (substObj (Succ c) (shiftObj Zero u) m) (substObj c u n)
substLOEq c u (LOELam a e) = LOELam (substFam c u a) (substLOEq (Succ c) (shiftObj Zero u) e)
substLOEq c u (LOEApp e1 e2) = LOEApp (substLOEq c u e1) (substLOEq c u e2)

-- | Substitute object @u@ for de Bruijn variable @c@ in an 'LFEq'.
substLFEq :: Nat -> LFObj -> LFEq -> LFEq
substLFEq c u (LEQRefl a) = LEQRefl (substFam c u a)
substLFEq c u (LEQSym e) = LEQSym (substLFEq c u e)
substLFEq c u (LEQTrans e1 e2) = LEQTrans (substLFEq c u e1) (substLFEq c u e2)
substLFEq c u (LEQPi e1 e2) = LEQPi (substLFEq c u e1) (substLFEq (Succ c) (shiftObj Zero u) e2)
substLFEq c u (LEQApp e1 e2) = LEQApp (substLFEq c u e1) (substLOEq c u e2)
substLFEq c u (LEQRule r a b) = LEQRule r (substFam c u a) (substFam c u b)

--------------------------------------------------------------------------------
-- Structural boolean equality on LF syntax
--------------------------------------------------------------------------------

-- | Structural boolean equality on 'LFObj' (ignores cast annotations only via explicit cast equality).
eqObj :: LFObj -> LFObj -> Bool
eqObj (LOVar x) (LOVar y) = eqNat x y
eqObj (LOCon x) (LOCon y) = eqNat x y
eqObj (LOLam a1 m1) (LOLam a2 m2) = andBool (eqFam a1 a2) (eqObj m1 m2)
eqObj (LOApp f1 a1) (LOApp f2 a2) = andBool (eqObj f1 f2) (eqObj a1 a2)
eqObj (LOCast _ _) (LOCast _ _) = False
eqObj (LOVar _) (LOCon _) = False
eqObj (LOVar _) (LOLam _ _) = False
eqObj (LOVar _) (LOApp _ _) = False
eqObj (LOVar _) (LOCast _ _) = False
eqObj (LOCon _) (LOVar _) = False
eqObj (LOCon _) (LOLam _ _) = False
eqObj (LOCon _) (LOApp _ _) = False
eqObj (LOCon _) (LOCast _ _) = False
eqObj (LOLam _ _) (LOVar _) = False
eqObj (LOLam _ _) (LOCon _) = False
eqObj (LOLam _ _) (LOApp _ _) = False
eqObj (LOLam _ _) (LOCast _ _) = False
eqObj (LOApp _ _) (LOVar _) = False
eqObj (LOApp _ _) (LOCon _) = False
eqObj (LOApp _ _) (LOLam _ _) = False
eqObj (LOApp _ _) (LOCast _ _) = False
eqObj (LOCast _ _) (LOVar _) = False
eqObj (LOCast _ _) (LOCon _) = False
eqObj (LOCast _ _) (LOLam _ _) = False
eqObj (LOCast _ _) (LOApp _ _) = False

-- | Structural boolean equality on 'LFFam'.
eqFam :: LFFam -> LFFam -> Bool
eqFam (LFCon x) (LFCon y) = eqNat x y
eqFam (LFPi a1 b1) (LFPi a2 b2) = andBool (eqFam a1 a2) (eqFam b1 b2)
eqFam (LFApp a1 m1) (LFApp a2 m2) = andBool (eqFam a1 a2) (eqObj m1 m2)
eqFam (LFCon _) (LFPi _ _) = False
eqFam (LFCon _) (LFApp _ _) = False
eqFam (LFPi _ _) (LFCon _) = False
eqFam (LFPi _ _) (LFApp _ _) = False
eqFam (LFApp _ _) (LFCon _) = False
eqFam (LFApp _ _) (LFPi _ _) = False

-- | Structural boolean equality on 'LFKind'.
eqKind :: LFKind -> LFKind -> Bool
eqKind LKType LKType = True
eqKind (LKPi a1 k1) (LKPi a2 k2) = andBool (eqFam a1 a2) (eqKind k1 k2)
eqKind LKType (LKPi _ _) = False
eqKind (LKPi _ _) LKType = False

--------------------------------------------------------------------------------
-- Signature and context lookup
--------------------------------------------------------------------------------

-- | Extract constant family kind declarations from an 'LFSig'.
sigFamDecls :: LFSig -> List LFKind
sigFamDecls (MkLFSig fds _ _) = fds

-- | Extract constant object type declarations from an 'LFSig'.
sigObjDecls :: LFSig -> List LFFam
sigObjDecls (MkLFSig _ ods _) = ods

-- | Extract signature rewrite rules from an 'LFSig'.
sigRules :: LFSig -> List (Tuple2 LFFam LFFam)
sigRules (MkLFSig _ _ rules) = rules

-- | Look up constant family kind @k@ in a list of declarations.
lookupKind :: Nat -> List LFKind -> Maybe LFKind
lookupKind _ [] = Nothing
lookupKind Zero (k : _) = Just k
lookupKind (Succ i) (_ : ks) = lookupKind i ks

-- | Look up constant object type @a@ in a list of declarations.
lookupFam :: Nat -> List LFFam -> Maybe LFFam
lookupFam _ [] = Nothing
lookupFam Zero (a : _) = Just a
lookupFam (Succ i) (_ : as) = lookupFam i as

-- | Shift a retrieved context family up by 1.
shiftMaybeFam :: Maybe LFFam -> Maybe LFFam
shiftMaybeFam Nothing = Nothing
shiftMaybeFam (Just a) = Just (shiftFam Zero a)

-- | Look up local variable @x@ in 'LFCtx', shifting the retrieved type into scope.
lookupCtx :: Nat -> LFCtx -> Maybe LFFam
lookupCtx _ [] = Nothing
lookupCtx Zero (a : _) = Just (shiftFam Zero a)
lookupCtx (Succ i) (_ : ctx) = shiftMaybeFam (lookupCtx i ctx)

-- | Look up rewrite rule @r@ in a signature rule list.
lookupRule :: Nat -> List (Tuple2 LFFam LFFam) -> Maybe (Tuple2 LFFam LFFam)
lookupRule _ [] = Nothing
lookupRule Zero (p : _) = Just p
lookupRule (Succ i) (_ : ps) = lookupRule i ps

--------------------------------------------------------------------------------
-- Conversion-certificate checking (explicit beta + signature rewrite rules)
--------------------------------------------------------------------------------

-- | Reverse endpoints of a checked 'LOEq'.
checkLOEqSym :: Maybe (Tuple2 LFObj LFObj) -> Maybe (Tuple2 LFObj LFObj)
checkLOEqSym Nothing = Nothing
checkLOEqSym (Just (m, n)) = Just (n, m)

-- | Transitivity guard for 'LOEq'.
checkLOEqTransArgs :: LFObj -> LFObj -> Bool -> Maybe (Tuple2 LFObj LFObj)
checkLOEqTransArgs m p True = Just (m, p)
checkLOEqTransArgs _ _ False = Nothing

-- | Second premise of 'LOETrans'.
checkLOEqTrans2 :: LFObj -> LFObj -> Maybe (Tuple2 LFObj LFObj) -> Maybe (Tuple2 LFObj LFObj)
checkLOEqTrans2 _ _ Nothing = Nothing
checkLOEqTrans2 m n1 (Just (n2, p)) = checkLOEqTransArgs m p (eqObj n1 n2)

-- | First premise of 'LOETrans'.
checkLOEqTrans1 :: Maybe (Tuple2 LFObj LFObj) -> Maybe (Tuple2 LFObj LFObj) -> Maybe (Tuple2 LFObj LFObj)
checkLOEqTrans1 Nothing _ = Nothing
checkLOEqTrans1 (Just (m, n1)) r2 = checkLOEqTrans2 m n1 r2

-- | Congruence under lambda for 'LOELam'.
checkLOEqLam :: LFFam -> Maybe (Tuple2 LFObj LFObj) -> Maybe (Tuple2 LFObj LFObj)
checkLOEqLam _ Nothing = Nothing
checkLOEqLam a (Just (m1, m2)) = Just (LOLam a m1, LOLam a m2)

-- | Congruence of application for 'LOEApp' (second premise).
checkLOEqApp2 :: LFObj -> LFObj -> Maybe (Tuple2 LFObj LFObj) -> Maybe (Tuple2 LFObj LFObj)
checkLOEqApp2 _ _ Nothing = Nothing
checkLOEqApp2 f1 f2 (Just (a1, a2)) = Just (LOApp f1 a1, LOApp f2 a2)

-- | Congruence of application for 'LOEApp' (first premise).
checkLOEqApp1 :: Maybe (Tuple2 LFObj LFObj) -> Maybe (Tuple2 LFObj LFObj) -> Maybe (Tuple2 LFObj LFObj)
checkLOEqApp1 Nothing _ = Nothing
checkLOEqApp1 (Just (f1, f2)) r2 = checkLOEqApp2 f1 f2 r2

-- | Verify an object conversion certificate and synthesize its equated endpoints.
checkLOEq :: LOEq -> Maybe (Tuple2 LFObj LFObj)
checkLOEq (LOERefl m) = Just (m, m)
checkLOEq (LOESym e) = checkLOEqSym (checkLOEq e)
checkLOEq (LOETrans e1 e2) = checkLOEqTrans1 (checkLOEq e1) (checkLOEq e2)
checkLOEq (LOEBeta a m n) = Just (LOApp (LOLam a m) n, substObj Zero n m)
checkLOEq (LOELam a e) = checkLOEqLam a (checkLOEq e)
checkLOEq (LOEApp e1 e2) = checkLOEqApp1 (checkLOEq e1) (checkLOEq e2)

-- | Reverse endpoints of a checked 'LFEq'.
checkLFEqSym :: Maybe (Tuple2 LFFam LFFam) -> Maybe (Tuple2 LFFam LFFam)
checkLFEqSym Nothing = Nothing
checkLFEqSym (Just (a, b)) = Just (b, a)

-- | Transitivity guard for 'LFEq'.
checkLFEqTransArgs :: LFFam -> LFFam -> Bool -> Maybe (Tuple2 LFFam LFFam)
checkLFEqTransArgs a c True = Just (a, c)
checkLFEqTransArgs _ _ False = Nothing

-- | Second premise of 'LEQTrans'.
checkLFEqTrans2 :: LFFam -> LFFam -> Maybe (Tuple2 LFFam LFFam) -> Maybe (Tuple2 LFFam LFFam)
checkLFEqTrans2 _ _ Nothing = Nothing
checkLFEqTrans2 a b1 (Just (b2, c)) = checkLFEqTransArgs a c (eqFam b1 b2)

-- | First premise of 'LEQTrans'.
checkLFEqTrans1 :: Maybe (Tuple2 LFFam LFFam) -> Maybe (Tuple2 LFFam LFFam) -> Maybe (Tuple2 LFFam LFFam)
checkLFEqTrans1 Nothing _ = Nothing
checkLFEqTrans1 (Just (a, b1)) r2 = checkLFEqTrans2 a b1 r2

-- | Congruence under Pi for 'LEQPi' (second premise).
checkLFEqPi2 :: LFFam -> LFFam -> Maybe (Tuple2 LFFam LFFam) -> Maybe (Tuple2 LFFam LFFam)
checkLFEqPi2 _ _ Nothing = Nothing
checkLFEqPi2 a1 a2 (Just (b1, b2)) = Just (LFPi a1 b1, LFPi a2 b2)

-- | Congruence under Pi for 'LEQPi' (first premise).
checkLFEqPi1 :: Maybe (Tuple2 LFFam LFFam) -> Maybe (Tuple2 LFFam LFFam) -> Maybe (Tuple2 LFFam LFFam)
checkLFEqPi1 Nothing _ = Nothing
checkLFEqPi1 (Just (a1, a2)) r2 = checkLFEqPi2 a1 a2 r2

-- | Congruence of family application for 'LEQApp' (second premise).
checkLFEqApp2 :: LFFam -> LFFam -> Maybe (Tuple2 LFObj LFObj) -> Maybe (Tuple2 LFFam LFFam)
checkLFEqApp2 _ _ Nothing = Nothing
checkLFEqApp2 a1 a2 (Just (m1, m2)) = Just (LFApp a1 m1, LFApp a2 m2)

-- | Congruence of family application for 'LEQApp' (first premise).
checkLFEqApp1 :: Maybe (Tuple2 LFFam LFFam) -> Maybe (Tuple2 LFObj LFObj) -> Maybe (Tuple2 LFFam LFFam)
checkLFEqApp1 Nothing _ = Nothing
checkLFEqApp1 (Just (a1, a2)) r2 = checkLFEqApp2 a1 a2 r2

-- | Guard for 'LEQRule': check requested endpoints match the signature rule.
checkLFEqRuleArgs :: LFFam -> LFFam -> Bool -> Maybe (Tuple2 LFFam LFFam)
checkLFEqRuleArgs a b True = Just (a, b)
checkLFEqRuleArgs _ _ False = Nothing

-- | Match a resolved signature rewrite rule against requested endpoints.
checkLFEqRule :: LFFam -> LFFam -> Maybe (Tuple2 LFFam LFFam) -> Maybe (Tuple2 LFFam LFFam)
checkLFEqRule _ _ Nothing = Nothing
checkLFEqRule a b (Just (lhs, rhs)) = checkLFEqRuleArgs a b (andBool (eqFam lhs a) (eqFam rhs b))

-- | Verify a family conversion certificate against the signature rewrite rules.
checkLFEq :: LFSig -> LFEq -> Maybe (Tuple2 LFFam LFFam)
checkLFEq _ (LEQRefl a) = Just (a, a)
checkLFEq sig (LEQSym e) = checkLFEqSym (checkLFEq sig e)
checkLFEq sig (LEQTrans e1 e2) = checkLFEqTrans1 (checkLFEq sig e1) (checkLFEq sig e2)
checkLFEq sig (LEQPi e1 e2) = checkLFEqPi1 (checkLFEq sig e1) (checkLFEq sig e2)
checkLFEq sig (LEQApp e1 e2) = checkLFEqApp1 (checkLFEq sig e1) (checkLOEq e2)
checkLFEq sig (LEQRule r a b) = checkLFEqRule a b (lookupRule r (sigRules sig))

--------------------------------------------------------------------------------
-- Fuel-bounded total LF kind/family/object checker
--------------------------------------------------------------------------------

-- | Return 'True' when a synthesized kind is 'LKType'.
eqFamCheck :: Maybe LFKind -> Bool
eqFamCheck Nothing = False
eqFamCheck (Just LKType) = True
eqFamCheck (Just (LKPi _ _)) = False

-- | Guard for 'LKPi' well-formedness.
wfLFKindPi :: Bool -> Bool -> Bool
wfLFKindPi True True = True
wfLFKindPi True False = False
wfLFKindPi False _ = False

-- | Fuel-bounded kind well-formedness checker.
wfLFKindAt :: Nat -> LFSig -> LFCtx -> LFKind -> Bool
wfLFKindAt Zero _ _ _ = False
wfLFKindAt (Succ _) _ _ LKType = True
wfLFKindAt (Succ fuel) sig ctx (LKPi a k) =
    wfLFKindPi (eqFamCheck (synthLFFamAt fuel sig ctx a)) (wfLFKindAt fuel sig (a : ctx) k)

-- | Combine checked domain and codomain kinds for 'LFPi'.
synthLFFamPi :: Bool -> Bool -> Maybe LFKind
synthLFFamPi True True = Just LKType
synthLFFamPi True False = Nothing
synthLFFamPi False _ = Nothing

-- | Check argument type match for 'LFApp'.
synthLFFamAppCheck :: LFKind -> LFObj -> Bool -> Maybe LFKind
synthLFFamAppCheck k m True = Just (substKind Zero m k)
synthLFFamAppCheck _ _ False = Nothing

-- | Second premise of 'LFApp' kinding.
synthLFFamApp2 :: LFFam -> LFKind -> LFObj -> Maybe LFFam -> Maybe LFKind
synthLFFamApp2 _ _ _ Nothing = Nothing
synthLFFamApp2 dom k m (Just argTy) = synthLFFamAppCheck k m (eqFam dom argTy)

-- | First premise of 'LFApp' kinding.
synthLFFamApp1 :: Nat -> LFSig -> LFCtx -> LFObj -> Maybe LFKind -> Maybe LFKind
synthLFFamApp1 _ _ _ _ Nothing = Nothing
synthLFFamApp1 _ _ _ _ (Just LKType) = Nothing
synthLFFamApp1 fuel sig ctx m (Just (LKPi dom k)) = synthLFFamApp2 dom k m (synthLFObjAt fuel sig ctx m)

-- | Fuel-bounded family kind synthesizer.
synthLFFamAt :: Nat -> LFSig -> LFCtx -> LFFam -> Maybe LFKind
synthLFFamAt Zero _ _ _ = Nothing
synthLFFamAt (Succ _) sig _ (LFCon c) = lookupKind c (sigFamDecls sig)
synthLFFamAt (Succ fuel) sig ctx (LFPi a b) =
    synthLFFamPi (eqFamCheck (synthLFFamAt fuel sig ctx a)) (eqFamCheck (synthLFFamAt fuel sig (a : ctx) b))
synthLFFamAt (Succ fuel) sig ctx (LFApp a m) =
    synthLFFamApp1 fuel sig ctx m (synthLFFamAt fuel sig ctx a)

-- | Build 'LFPi' result after synthesizing lambda body type.
synthLFObjLam2 :: LFFam -> Maybe LFFam -> Maybe LFFam
synthLFObjLam2 _ Nothing = Nothing
synthLFObjLam2 a (Just b) = Just (LFPi a b)

-- | Check lambda domain kind before synthesizing body type.
synthLFObjLam1 :: Nat -> LFSig -> LFCtx -> LFFam -> LFObj -> Bool -> Maybe LFFam
synthLFObjLam1 _ _ _ _ _ False = Nothing
synthLFObjLam1 fuel sig ctx a m True = synthLFObjLam2 a (synthLFObjAt fuel sig (a : ctx) m)

-- | Check argument type match for 'LOApp'.
synthLFObjAppCheck :: LFFam -> LFObj -> Bool -> Maybe LFFam
synthLFObjAppCheck cod n True = Just (substFam Zero n cod)
synthLFObjAppCheck _ _ False = Nothing

-- | Second premise of 'LOApp' typing.
synthLFObjApp2 :: LFFam -> LFFam -> LFObj -> Maybe LFFam -> Maybe LFFam
synthLFObjApp2 _ _ _ Nothing = Nothing
synthLFObjApp2 dom cod n (Just argTy) = synthLFObjAppCheck cod n (eqFam dom argTy)

-- | First premise of 'LOApp' typing.
synthLFObjApp1 :: Nat -> LFSig -> LFCtx -> LFObj -> Maybe LFFam -> Maybe LFFam
synthLFObjApp1 _ _ _ _ Nothing = Nothing
synthLFObjApp1 _ _ _ _ (Just (LFCon _)) = Nothing
synthLFObjApp1 _ _ _ _ (Just (LFApp _ _)) = Nothing
synthLFObjApp1 fuel sig ctx n (Just (LFPi dom cod)) = synthLFObjApp2 dom cod n (synthLFObjAt fuel sig ctx n)

-- | Guard for 'LOCast': check synthesized source type matches conversion LHS.
synthLFObjCastCheck :: LFFam -> Bool -> Maybe LFFam
synthLFObjCastCheck rhs True = Just rhs
synthLFObjCastCheck _ False = Nothing

-- | Combine synthesized object type and verified conversion endpoints for 'LOCast'.
synthLFObjCast2 :: LFFam -> Maybe (Tuple2 LFFam LFFam) -> Maybe LFFam
synthLFObjCast2 _ Nothing = Nothing
synthLFObjCast2 srcTy (Just (lhs, rhs)) = synthLFObjCastCheck rhs (eqFam srcTy lhs)

-- | Check target type well-kindedness for 'LOCast'.
synthLFObjCast1 :: LFSig -> LFEq -> Maybe LFFam -> Maybe LFFam
synthLFObjCast1 _ _ Nothing = Nothing
synthLFObjCast1 sig eq (Just srcTy) = synthLFObjCast2 srcTy (checkLFEq sig eq)

-- | Fuel-bounded LF object type synthesizer.
synthLFObjAt :: Nat -> LFSig -> LFCtx -> LFObj -> Maybe LFFam
synthLFObjAt Zero _ _ _ = Nothing
synthLFObjAt (Succ _) _ ctx (LOVar x) = lookupCtx x ctx
synthLFObjAt (Succ _) sig _ (LOCon c) = lookupFam c (sigObjDecls sig)
synthLFObjAt (Succ fuel) sig ctx (LOLam a m) =
    synthLFObjLam1 fuel sig ctx a m (eqFamCheck (synthLFFamAt fuel sig ctx a))
synthLFObjAt (Succ fuel) sig ctx (LOApp m n) =
    synthLFObjApp1 fuel sig ctx n (synthLFObjAt fuel sig ctx m)
synthLFObjAt (Succ fuel) sig ctx (LOCast m eq) =
    synthLFObjCast1 sig eq (synthLFObjAt fuel sig ctx m)

-- | Top-level total kind well-formedness checker.
wfLFKind :: LFSig -> LFCtx -> LFKind -> Bool
wfLFKind sig ctx k = wfLFKindAt (lfKindSize k) sig ctx k

-- | Top-level total family kind synthesizer.
synthLFFam :: LFSig -> LFCtx -> LFFam -> Maybe LFKind
synthLFFam sig ctx a = synthLFFamAt (lfFamSize a) sig ctx a

-- | Top-level total object type synthesizer.
synthLFObj :: LFSig -> LFCtx -> LFObj -> Maybe LFFam
synthLFObj sig ctx m = synthLFObjAt (lfObjSize m) sig ctx m

-- | Compare a synthesized object type against an expected type family.
checkLFObjRes :: LFFam -> Maybe LFFam -> Bool
checkLFObjRes _ Nothing = False
checkLFObjRes expected (Just got) = eqFam got expected

-- | Top-level total LF proof certificate checker (@checkLFObj sig ctx m expected@).
checkLFObj :: LFSig -> LFCtx -> LFObj -> LFFam -> Bool
checkLFObj sig ctx m expected = checkLFObjRes expected (synthLFObj sig ctx m)
