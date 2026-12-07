{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Declarative Edinburgh LF / lambda-Pi-modulo typing judgments and
machine-checked soundness proofs for the total bidirectional certificate
checker in "DHCore.Dep.Hilbert.LFSyntax":

  * Soundness of structural equality ('eqObjSound', 'eqFamSound',
    'eqKindSound').
  * Declarative LF conversion ('ObjConv', 'FamConv') and typing judgments
    ('WfLFKind', 'HasLFKind', 'HasLFType') with explicit conversion casts.
  * Machine-checked soundness of conversion-witness checking
    ('checkLOEqSound', 'checkLFEqSound') and the bidirectional checker
    ('wfLFKindSound', 'synthLFFamSound', 'synthLFObjSound',
    'checkLFObjSound').
  * Canonical LF signature encoding minimal implicational Hilbert logic
    ('sigHilbertLF'), formula encoder ('formToLFObj'), and concrete proof
    certificates ('lfProofIdObj', 'lfBetaCastObj').

See Note [Verified LF / lambda-Pi-modulo soundness].
-}
module DHCore.Dep.Hilbert.LF (
    -- * Structural equality soundness
    eqObjSound,
    eqFamSound,
    eqKindSound,

    -- * Declarative signature/context lookup and conversion judgments
    LookupKind (..),
    LookupFam (..),
    LookupCtx (..),
    LookupRule (..),
    ObjConv (..),
    FamConv (..),
    WfLFKind (..),
    HasLFKind (..),
    HasLFType (..),

    -- * Lookup and conversion-certificate soundness
    lookupKindSound,
    lookupFamSound,
    lookupCtxSound,
    lookupRuleSound,
    checkLOEqSound,
    checkLFEqSound,

    -- * Bidirectional checker soundness (100% total)
    wfLFKindAtSound,
    synthLFFamAtSound,
    synthLFObjAtSound,
    wfLFKindSound,
    synthLFFamSound,
    synthLFObjSound,
    checkLFObjSound,

    -- * Canonical LF signature for implicational logic and proof examples
    sigHilbertLF,
    formToLFObj,
    lfProofIdObj,
    lfProofIdTy,
    lfBetaCastObj,
    lfBetaCastTy,
) where

import DHCore.Dep.Hilbert.LFSyntax (
    LFCtx,
    LFEq (..),
    LFFam (..),
    LFKind (..),
    LFObj (..),
    LFSig (..),
    LOEq (..),
    checkLFEq (..),
    checkLFEqApp1 (..),
    checkLFEqApp2 (..),
    checkLFEqPi1 (..),
    checkLFEqPi2 (..),
    checkLFEqRule (..),
    checkLFEqRuleArgs (..),
    checkLFEqSym (..),
    checkLFEqTrans1 (..),
    checkLFEqTrans2 (..),
    checkLFEqTransArgs (..),
    checkLFObj (..),
    checkLFObjRes (..),
    checkLOEq (..),
    checkLOEqApp1 (..),
    checkLOEqApp2 (..),
    checkLOEqLam (..),
    checkLOEqSym (..),
    checkLOEqTrans1 (..),
    checkLOEqTrans2 (..),
    checkLOEqTransArgs (..),
    eqFam (..),
    eqFamCheck (..),
    eqKind (..),
    eqObj (..),
    lfFamSize (..),
    lfKindSize (..),
    lfObjSize (..),
    lookupCtx (..),
    lookupFam (..),
    lookupKind (..),
    lookupRule (..),
    shiftFam (..),
    shiftMaybeFam (..),
    sigFamDecls (..),
    sigObjDecls (..),
    sigRules (..),
    substFam (..),
    substKind (..),
    substObj (..),
    synthLFFam (..),
    synthLFFamApp1 (..),
    synthLFFamApp2 (..),
    synthLFFamAppCheck (..),
    synthLFFamAt (..),
    synthLFFamPi (..),
    synthLFObj (..),
    synthLFObjApp1 (..),
    synthLFObjApp2 (..),
    synthLFObjAppCheck (..),
    synthLFObjAt (..),
    synthLFObjCast1 (..),
    synthLFObjCast2 (..),
    synthLFObjCastCheck (..),
    synthLFObjLam1 (..),
    synthLFObjLam2 (..),
    wfLFKind (..),
    wfLFKindAt (..),
    wfLFKindPi (..),
 )
import DHCore.Dep.Hilbert.Syntax (Form (..), andBool (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), eqNat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Verified LF / lambda-Pi-modulo soundness]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every accepting run of 'checkLFObj' in "DHCore.Dep.Hilbert.LFSyntax" maps via
'checkLFObjSound' directly into a declarative 'HasLFType' derivation in the
Edinburgh LF / lambda-Pi-modulo calculus (Harper, Honsell & Plotkin 1993;
Cousineau & Dowek 2007).

Because 'wfLFKindAt', 'synthLFFamAt', and 'synthLFObjAt' decrease strictly on
their leading 'fuel :: Nat' parameter, the mutually recursive soundness trio
('wfLFKindAtSound', 'synthLFFamAtSound', 'synthLFObjAtSound') also decreases
strictly on 'fuel :: Nat', giving 100% compiler-verified totality with zero
axioms and zero fuel leaks in the public theorem 'checkLFObjSound'.
-}

reveal :: foreach (x :: a) -> Inspect x
reveal x = Reveal x Refl

eqNatSound :: foreach (x :: Nat) (y :: Nat) -> eqNat x y :~: True -> x :~: y
eqNatSound Zero Zero _ = Refl
eqNatSound (Succ x) (Succ y) eq = case eqNatSound x y eq of Refl -> Refl
eqNatSound Zero (Succ _) eq = case eq of {}
eqNatSound (Succ _) Zero eq = case eq of {}

andBoolSound :: foreach (a :: Bool) (b :: Bool) -> andBool a b :~: True -> Tuple2 (a :~: True) (b :~: True)
andBoolSound True True _ = (Refl, Refl)
andBoolSound True False eq = case eq of {}
andBoolSound False _ eq = case eq of {}

--------------------------------------------------------------------------------
-- Part 1: Structural equality soundness
--------------------------------------------------------------------------------

-- | Structural equality 'eqObj' is sound for propositional equality on 'LFObj'.
eqObjSound :: foreach (m1 :: LFObj) (m2 :: LFObj) -> eqObj m1 m2 :~: True -> m1 :~: m2
eqObjSound (LOVar x) (LOVar y) eq = case eqNatSound x y eq of Refl -> Refl
eqObjSound (LOCon x) (LOCon y) eq = case eqNatSound x y eq of Refl -> Refl
eqObjSound (LOLam a1 m1) (LOLam a2 m2) eq = case andBoolSound (eqFam a1 a2) (eqObj m1 m2) eq of
    (eqA, eqM) -> case eqFamSound a1 a2 eqA of
        Refl -> case eqObjSound m1 m2 eqM of Refl -> Refl
eqObjSound (LOApp f1 a1) (LOApp f2 a2) eq = case andBoolSound (eqObj f1 f2) (eqObj a1 a2) eq of
    (eqF, eqA) -> case eqObjSound f1 f2 eqF of
        Refl -> case eqObjSound a1 a2 eqA of Refl -> Refl
eqObjSound (LOCast _ _) (LOCast _ _) eq = case eq of {}
eqObjSound (LOVar _) (LOCon _) eq = case eq of {}
eqObjSound (LOVar _) (LOLam _ _) eq = case eq of {}
eqObjSound (LOVar _) (LOApp _ _) eq = case eq of {}
eqObjSound (LOVar _) (LOCast _ _) eq = case eq of {}
eqObjSound (LOCon _) (LOVar _) eq = case eq of {}
eqObjSound (LOCon _) (LOLam _ _) eq = case eq of {}
eqObjSound (LOCon _) (LOApp _ _) eq = case eq of {}
eqObjSound (LOCon _) (LOCast _ _) eq = case eq of {}
eqObjSound (LOLam _ _) (LOVar _) eq = case eq of {}
eqObjSound (LOLam _ _) (LOCon _) eq = case eq of {}
eqObjSound (LOLam _ _) (LOApp _ _) eq = case eq of {}
eqObjSound (LOLam _ _) (LOCast _ _) eq = case eq of {}
eqObjSound (LOApp _ _) (LOVar _) eq = case eq of {}
eqObjSound (LOApp _ _) (LOCon _) eq = case eq of {}
eqObjSound (LOApp _ _) (LOLam _ _) eq = case eq of {}
eqObjSound (LOApp _ _) (LOCast _ _) eq = case eq of {}
eqObjSound (LOCast _ _) (LOVar _) eq = case eq of {}
eqObjSound (LOCast _ _) (LOCon _) eq = case eq of {}
eqObjSound (LOCast _ _) (LOLam _ _) eq = case eq of {}
eqObjSound (LOCast _ _) (LOApp _ _) eq = case eq of {}

-- | Structural equality 'eqFam' is sound for propositional equality on 'LFFam'.
eqFamSound :: foreach (a1 :: LFFam) (a2 :: LFFam) -> eqFam a1 a2 :~: True -> a1 :~: a2
eqFamSound (LFCon x) (LFCon y) eq = case eqNatSound x y eq of Refl -> Refl
eqFamSound (LFPi a1 b1) (LFPi a2 b2) eq = case andBoolSound (eqFam a1 a2) (eqFam b1 b2) eq of
    (eqA, eqB) -> case eqFamSound a1 a2 eqA of
        Refl -> case eqFamSound b1 b2 eqB of Refl -> Refl
eqFamSound (LFApp a1 m1) (LFApp a2 m2) eq = case andBoolSound (eqFam a1 a2) (eqObj m1 m2) eq of
    (eqA, eqM) -> case eqFamSound a1 a2 eqA of
        Refl -> case eqObjSound m1 m2 eqM of Refl -> Refl
eqFamSound (LFCon _) (LFPi _ _) eq = case eq of {}
eqFamSound (LFCon _) (LFApp _ _) eq = case eq of {}
eqFamSound (LFPi _ _) (LFCon _) eq = case eq of {}
eqFamSound (LFPi _ _) (LFApp _ _) eq = case eq of {}
eqFamSound (LFApp _ _) (LFCon _) eq = case eq of {}
eqFamSound (LFApp _ _) (LFPi _ _) eq = case eq of {}

-- | Structural equality 'eqKind' is sound for propositional equality on 'LFKind'.
eqKindSound :: foreach (k1 :: LFKind) (k2 :: LFKind) -> eqKind k1 k2 :~: True -> k1 :~: k2
eqKindSound LKType LKType _ = Refl
eqKindSound (LKPi a1 k1) (LKPi a2 k2) eq = case andBoolSound (eqFam a1 a2) (eqKind k1 k2) eq of
    (eqA, eqK) -> case eqFamSound a1 a2 eqA of
        Refl -> case eqKindSound k1 k2 eqK of Refl -> Refl
eqKindSound LKType (LKPi _ _) eq = case eq of {}
eqKindSound (LKPi _ _) LKType eq = case eq of {}

--------------------------------------------------------------------------------
-- Part 2: Declarative LF / lambda-Pi-modulo judgments
--------------------------------------------------------------------------------

-- | Constant family lookup in signature declarations.
type LookupKind :: List LFKind -> Nat -> LFKind -> Type
data LookupKind ks i k where
    LKHere :: LookupKind (k : ks) Zero k
    LKThere :: LookupKind ks i k -> LookupKind (k0 : ks) (Succ i) k

-- | Constant object lookup in signature declarations.
type LookupFam :: List LFFam -> Nat -> LFFam -> Type
data LookupFam as i a where
    LFHere :: LookupFam (a : as) Zero a
    LFThere :: LookupFam as i a -> LookupFam (a0 : as) (Succ i) a

-- | Shifted local variable lookup in an LF context.
type LookupCtx :: LFCtx -> Nat -> LFFam -> Type
data LookupCtx ctx i a where
    LCHere :: LookupCtx (a : ctx) Zero (shiftFam Zero a)
    LCThere :: LookupCtx ctx i a -> LookupCtx (a0 : ctx) (Succ i) (shiftFam Zero a)

-- | Rewrite rule lookup in a signature rule table.
type LookupRule :: List (Tuple2 LFFam LFFam) -> Nat -> LFFam -> LFFam -> Type
data LookupRule rules r lhs rhs where
    LRHere :: LookupRule ((lhs, rhs) : rules) Zero lhs rhs
    LRThere :: LookupRule rules r lhs rhs -> LookupRule (p : rules) (Succ r) lhs rhs

-- | Object-level beta and congruence conversion.
type ObjConv :: LFObj -> LFObj -> Type
data ObjConv m n where
    OCRefl :: ObjConv m m
    OCSym :: ObjConv m n -> ObjConv n m
    OCTrans :: ObjConv m n -> ObjConv n p -> ObjConv m p
    OCBeta :: ObjConv (LOApp (LOLam a m) n) (substObj Zero n m)
    OCLam :: ObjConv m1 m2 -> ObjConv (LOLam a m1) (LOLam a m2)
    OCApp :: ObjConv f1 f2 -> ObjConv a1 a2 -> ObjConv (LOApp f1 a1) (LOApp f2 a2)

-- | Family-level conversion modulo beta and signature rewrite rules.
type FamConv :: LFSig -> LFFam -> LFFam -> Type
data FamConv sig a b where
    FCRefl :: FamConv sig a a
    FCSym :: FamConv sig a b -> FamConv sig b a
    FCTrans :: FamConv sig a b -> FamConv sig b c -> FamConv sig a c
    FCPi :: FamConv sig a1 a2 -> FamConv sig b1 b2 -> FamConv sig (LFPi a1 b1) (LFPi a2 b2)
    FCApp :: FamConv sig a1 a2 -> ObjConv m1 m2 -> FamConv sig (LFApp a1 m1) (LFApp a2 m2)
    FCRule :: LookupRule rules r lhs rhs -> FamConv (MkLFSig fds ods rules) lhs rhs

-- | Declarative LF kind well-formedness.
type WfLFKind :: LFSig -> LFCtx -> LFKind -> Type
data WfLFKind sig ctx k where
    WFLKType :: WfLFKind sig ctx LKType
    WFLKPi :: HasLFKind sig ctx a LKType -> WfLFKind sig (a : ctx) k -> WfLFKind sig ctx (LKPi a k)

-- | Declarative LF family kinding.
type HasLFKind :: LFSig -> LFCtx -> LFFam -> LFKind -> Type
data HasLFKind sig ctx a k where
    LFKCon :: LookupKind fds c k -> HasLFKind (MkLFSig fds ods rules) ctx (LFCon c) k
    LFKPi :: HasLFKind sig ctx a LKType -> HasLFKind sig (a : ctx) b LKType -> HasLFKind sig ctx (LFPi a b) LKType
    LFKApp :: HasLFKind sig ctx a (LKPi dom k) -> HasLFType sig ctx m dom -> HasLFKind sig ctx (LFApp a m) (substKind Zero m k)

-- | Declarative LF object typing with explicit conversion casts.
type HasLFType :: LFSig -> LFCtx -> LFObj -> LFFam -> Type
data HasLFType sig ctx m a where
    LFTVar :: LookupCtx ctx x a -> HasLFType sig ctx (LOVar x) a
    LFTCon :: LookupFam ods c a -> HasLFType (MkLFSig fds ods rules) ctx (LOCon c) a
    LFTLam :: HasLFKind sig ctx a LKType -> HasLFType sig (a : ctx) m b -> HasLFType sig ctx (LOLam a m) (LFPi a b)
    LFTApp :: HasLFType sig ctx m (LFPi dom cod) -> HasLFType sig ctx n dom -> HasLFType sig ctx (LOApp m n) (substFam Zero n cod)
    LFTCast :: HasLFType sig ctx m a -> FamConv sig a b -> HasLFType sig ctx (LOCast m eq) b

--------------------------------------------------------------------------------
-- Part 3: Lookup and conversion-certificate soundness
--------------------------------------------------------------------------------

-- | Soundness of 'lookupKind'.
lookupKindSound ::
    foreach (i :: Nat) (ks :: List LFKind) (k :: LFKind) ->
    lookupKind i ks :~: Just k ->
    LookupKind ks i k
lookupKindSound _ [] _ eq = case eq of {}
lookupKindSound Zero (_ : _) _ Refl = LKHere
lookupKindSound (Succ i) (_ : ks) k eq = LKThere (lookupKindSound i ks k eq)

-- | Soundness of 'lookupFam'.
lookupFamSound ::
    foreach (i :: Nat) (as :: List LFFam) (a :: LFFam) ->
    lookupFam i as :~: Just a ->
    LookupFam as i a
lookupFamSound _ [] _ eq = case eq of {}
lookupFamSound Zero (_ : _) _ Refl = LFHere
lookupFamSound (Succ i) (_ : as) a eq = LFThere (lookupFamSound i as a eq)

-- | Soundness of 'lookupCtx'.
lookupCtxSound ::
    foreach (i :: Nat) (ctx :: LFCtx) (a :: LFFam) ->
    lookupCtx i ctx :~: Just a ->
    LookupCtx ctx i a
lookupCtxSound _ [] _ eq = case eq of {}
lookupCtxSound Zero (_ : _) _ Refl = LCHere
lookupCtxSound (Succ i) (_ : ctx) _ eq = case reveal (lookupCtx i ctx) of
    Reveal Nothing eq0 -> case eq0 of Refl -> case eq of {}
    Reveal (Just a0) eq0 -> case eq0 of
        Refl -> case eq of
            Refl -> LCThere (lookupCtxSound i ctx a0 eq0)

-- | Soundness of 'lookupRule'.
lookupRuleSound ::
    foreach (r :: Nat) (rules :: List (Tuple2 LFFam LFFam)) (lhs :: LFFam) (rhs :: LFFam) ->
    lookupRule r rules :~: Just (lhs, rhs) ->
    LookupRule rules r lhs rhs
lookupRuleSound _ [] _ _ eq = case eq of {}
lookupRuleSound Zero ((_, _) : _) _ _ Refl = LRHere
lookupRuleSound (Succ r) (_ : rules) lhs rhs eq = LRThere (lookupRuleSound r rules lhs rhs eq)

checkLOEqTransArgsSound ::
    foreach (m :: LFObj) (n1 :: LFObj) (n2 :: LFObj) (p :: LFObj) (ok :: Bool) (r1 :: LFObj) (r2 :: LFObj) ->
    ObjConv m n1 ->
    ObjConv n2 p ->
    eqObj n1 n2 :~: ok ->
    checkLOEqTransArgs m p ok :~: Just (r1, r2) ->
    ObjConv r1 r2
checkLOEqTransArgsSound _ _ _ _ False _ _ _ _ _ eq = case eq of {}
checkLOEqTransArgsSound _ n1 n2 _ True _ _ c1 c2 eqN Refl =
    case eqObjSound n1 n2 eqN of Refl -> OCTrans c1 c2

-- | Soundness of object conversion certificate verification ('checkLOEq').
checkLOEqSound ::
    foreach (e :: LOEq) (m :: LFObj) (n :: LFObj) ->
    checkLOEq e :~: Just (m, n) ->
    ObjConv m n
checkLOEqSound (LOERefl _) _ _ Refl = OCRefl
checkLOEqSound (LOESym e) _ _ eq = case reveal (checkLOEq e) of
    Reveal Nothing eq0 -> case eq0 of Refl -> case eq of {}
    Reveal (Just (a, b)) eq0 -> case eq0 of
        Refl -> case eq of Refl -> OCSym (checkLOEqSound e a b eq0)
checkLOEqSound (LOETrans e1 e2) m n eq = case reveal (checkLOEq e1) of
    Reveal Nothing eq1 -> case eq1 of Refl -> case eq of {}
    Reveal (Just (a, b1)) eq1 -> case eq1 of
        Refl -> case reveal (checkLOEq e2) of
            Reveal Nothing eq2 -> case eq2 of Refl -> case eq of {}
            Reveal (Just (b2, c)) eq2 -> case eq2 of
                Refl ->
                    checkLOEqTransArgsSound
                        a
                        b1
                        b2
                        c
                        (eqObj b1 b2)
                        m
                        n
                        (checkLOEqSound e1 a b1 eq1)
                        (checkLOEqSound e2 b2 c eq2)
                        Refl
                        eq
checkLOEqSound (LOEBeta _ _ _) _ _ Refl = OCBeta
checkLOEqSound (LOELam _ e) _ _ eq = case reveal (checkLOEq e) of
    Reveal Nothing eq0 -> case eq0 of Refl -> case eq of {}
    Reveal (Just (m1, m2)) eq0 -> case eq0 of
        Refl -> case eq of Refl -> OCLam (checkLOEqSound e m1 m2 eq0)
checkLOEqSound (LOEApp e1 e2) _ _ eq = case reveal (checkLOEq e1) of
    Reveal Nothing eq1 -> case eq1 of Refl -> case eq of {}
    Reveal (Just (f1, f2)) eq1 -> case eq1 of
        Refl -> case reveal (checkLOEq e2) of
            Reveal Nothing eq2 -> case eq2 of Refl -> case eq of {}
            Reveal (Just (a1, a2)) eq2 -> case eq2 of
                Refl -> case eq of
                    Refl -> OCApp (checkLOEqSound e1 f1 f2 eq1) (checkLOEqSound e2 a1 a2 eq2)

checkLFEqTransArgsSound ::
    forall (sig :: LFSig).
    foreach (a :: LFFam) (b1 :: LFFam) (b2 :: LFFam) (c :: LFFam) (ok :: Bool) (r1 :: LFFam) (r2 :: LFFam) ->
    FamConv sig a b1 ->
    FamConv sig b2 c ->
    eqFam b1 b2 :~: ok ->
    checkLFEqTransArgs a c ok :~: Just (r1, r2) ->
    FamConv sig r1 r2
checkLFEqTransArgsSound _ _ _ _ False _ _ _ _ _ eq = case eq of {}
checkLFEqTransArgsSound _ b1 b2 _ True _ _ c1 c2 eqB Refl =
    case eqFamSound b1 b2 eqB of Refl -> FCTrans c1 c2

checkLFEqRuleArgsSound ::
    forall (fds :: List LFKind) (ods :: List LFFam) (rules :: List (Tuple2 LFFam LFFam)) (r :: Nat).
    foreach (lhs :: LFFam) (rhs :: LFFam) (a :: LFFam) (b :: LFFam) (ok :: Bool) (r1 :: LFFam) (r2 :: LFFam) ->
    LookupRule rules r lhs rhs ->
    andBool (eqFam lhs a) (eqFam rhs b) :~: ok ->
    checkLFEqRuleArgs a b ok :~: Just (r1, r2) ->
    FamConv (MkLFSig fds ods rules) r1 r2
checkLFEqRuleArgsSound _ _ _ _ False _ _ _ _ eq = case eq of {}
checkLFEqRuleArgsSound lhs rhs a b True _ _ lr eqAB Refl =
    case andBoolSound (eqFam lhs a) (eqFam rhs b) eqAB of
        (eqL, eqR) -> case eqFamSound lhs a eqL of
            Refl -> case eqFamSound rhs b eqR of
                Refl -> FCRule lr

-- | Soundness of family conversion certificate verification ('checkLFEq').
checkLFEqSound ::
    foreach (sig :: LFSig) (e :: LFEq) (a :: LFFam) (b :: LFFam) ->
    checkLFEq sig e :~: Just (a, b) ->
    FamConv sig a b
checkLFEqSound _ (LEQRefl _) _ _ Refl = FCRefl
checkLFEqSound sig (LEQSym e) _ _ eq = case reveal (checkLFEq sig e) of
    Reveal Nothing eq0 -> case eq0 of Refl -> case eq of {}
    Reveal (Just (x, y)) eq0 -> case eq0 of
        Refl -> case eq of Refl -> FCSym (checkLFEqSound sig e x y eq0)
checkLFEqSound sig (LEQTrans e1 e2) a b eq = case reveal (checkLFEq sig e1) of
    Reveal Nothing eq1 -> case eq1 of Refl -> case eq of {}
    Reveal (Just (x, y1)) eq1 -> case eq1 of
        Refl -> case reveal (checkLFEq sig e2) of
            Reveal Nothing eq2 -> case eq2 of Refl -> case eq of {}
            Reveal (Just (y2, z)) eq2 -> case eq2 of
                Refl ->
                    checkLFEqTransArgsSound
                        x
                        y1
                        y2
                        z
                        (eqFam y1 y2)
                        a
                        b
                        (checkLFEqSound sig e1 x y1 eq1)
                        (checkLFEqSound sig e2 y2 z eq2)
                        Refl
                        eq
checkLFEqSound sig (LEQPi e1 e2) _ _ eq = case reveal (checkLFEq sig e1) of
    Reveal Nothing eq1 -> case eq1 of Refl -> case eq of {}
    Reveal (Just (a1, a2)) eq1 -> case eq1 of
        Refl -> case reveal (checkLFEq sig e2) of
            Reveal Nothing eq2 -> case eq2 of Refl -> case eq of {}
            Reveal (Just (b1, b2)) eq2 -> case eq2 of
                Refl -> case eq of
                    Refl -> FCPi (checkLFEqSound sig e1 a1 a2 eq1) (checkLFEqSound sig e2 b1 b2 eq2)
checkLFEqSound sig (LEQApp e1 e2) _ _ eq = case reveal (checkLFEq sig e1) of
    Reveal Nothing eq1 -> case eq1 of Refl -> case eq of {}
    Reveal (Just (a1, a2)) eq1 -> case eq1 of
        Refl -> case reveal (checkLOEq e2) of
            Reveal Nothing eq2 -> case eq2 of Refl -> case eq of {}
            Reveal (Just (m1, m2)) eq2 -> case eq2 of
                Refl -> case eq of
                    Refl -> FCApp (checkLFEqSound sig e1 a1 a2 eq1) (checkLOEqSound e2 m1 m2 eq2)
checkLFEqSound (MkLFSig _ _ rules) (LEQRule r a b) r1 r2 eq = case reveal (lookupRule r rules) of
    Reveal Nothing eqR -> case eqR of Refl -> case eq of {}
    Reveal (Just (lhs, rhs)) eqR -> case eqR of
        Refl ->
            checkLFEqRuleArgsSound
                lhs
                rhs
                a
                b
                (andBool (eqFam lhs a) (eqFam rhs b))
                r1
                r2
                (lookupRuleSound r rules lhs rhs eqR)
                Refl
                eq

--------------------------------------------------------------------------------
-- Part 4: Bidirectional checker soundness (strictly decreasing on fuel :: Nat)
--------------------------------------------------------------------------------

eqFamCheckSound ::
    foreach (mk :: Maybe LFKind) ->
    eqFamCheck mk :~: True ->
    mk :~: Just LKType
eqFamCheckSound Nothing eq = case eq of {}
eqFamCheckSound (Just LKType) _ = Refl
eqFamCheckSound (Just (LKPi _ _)) eq = case eq of {}

wfLFKindPiSound ::
    foreach (b1 :: Bool) (b2 :: Bool) ->
    wfLFKindPi b1 b2 :~: True ->
    Tuple2 (b1 :~: True) (b2 :~: True)
wfLFKindPiSound True True _ = (Refl, Refl)
wfLFKindPiSound True False eq = case eq of {}
wfLFKindPiSound False _ eq = case eq of {}

synthLFFamPiSound ::
    foreach (b1 :: Bool) (b2 :: Bool) (k :: LFKind) ->
    synthLFFamPi b1 b2 :~: Just k ->
    Tuple2 (Tuple2 (b1 :~: True) (b2 :~: True)) (k :~: LKType)
synthLFFamPiSound True True _ Refl = ((Refl, Refl), Refl)
synthLFFamPiSound True False _ eq = case eq of {}
synthLFFamPiSound False _ _ eq = case eq of {}

synthLFFamAppCheckSound ::
    forall (sig :: LFSig) (ctx :: LFCtx).
    foreach (a :: LFFam) (dom :: LFFam) (k :: LFKind) (m :: LFObj) (argTy :: LFFam) (ok :: Bool) (res :: LFKind) ->
    HasLFKind sig ctx a (LKPi dom k) ->
    HasLFType sig ctx m argTy ->
    eqFam dom argTy :~: ok ->
    synthLFFamAppCheck k m ok :~: Just res ->
    HasLFKind sig ctx (LFApp a m) res
synthLFFamAppCheckSound _ _ _ _ _ False _ _ _ _ eq = case eq of {}
synthLFFamAppCheckSound _ dom _ _ argTy True _ hk hm eqD Refl =
    case eqFamSound dom argTy eqD of Refl -> LFKApp hk hm

synthLFObjAppCheckSound ::
    forall (sig :: LFSig) (ctx :: LFCtx).
    foreach (m :: LFObj) (dom :: LFFam) (cod :: LFFam) (n :: LFObj) (argTy :: LFFam) (ok :: Bool) (res :: LFFam) ->
    HasLFType sig ctx m (LFPi dom cod) ->
    HasLFType sig ctx n argTy ->
    eqFam dom argTy :~: ok ->
    synthLFObjAppCheck cod n ok :~: Just res ->
    HasLFType sig ctx (LOApp m n) res
synthLFObjAppCheckSound _ _ _ _ _ False _ _ _ _ eq = case eq of {}
synthLFObjAppCheckSound _ dom _ _ argTy True _ hm hn eqD Refl =
    case eqFamSound dom argTy eqD of Refl -> LFTApp hm hn

synthLFObjCastCheckSound ::
    forall (sig :: LFSig) (ctx :: LFCtx) (eqCert :: LFEq).
    foreach (m :: LFObj) (srcTy :: LFFam) (lhs :: LFFam) (rhs :: LFFam) (ok :: Bool) (res :: LFFam) ->
    HasLFType sig ctx m srcTy ->
    FamConv sig lhs rhs ->
    eqFam srcTy lhs :~: ok ->
    synthLFObjCastCheck rhs ok :~: Just res ->
    HasLFType sig ctx (LOCast m eqCert) res
synthLFObjCastCheckSound _ _ _ _ False _ _ _ _ eq = case eq of {}
synthLFObjCastCheckSound _ srcTy lhs _ True _ hm fc eqS Refl =
    case eqFamSound srcTy lhs eqS of Refl -> LFTCast hm fc

-- | Soundness of fuel-bounded kind checking ('wfLFKindAt').
wfLFKindAtSound ::
    foreach (fuel :: Nat) (sig :: LFSig) (ctx :: LFCtx) (k :: LFKind) ->
    wfLFKindAt fuel sig ctx k :~: True ->
    WfLFKind sig ctx k
wfLFKindAtSound Zero _ _ _ eq = case eq of {}
wfLFKindAtSound (Succ _) _ _ LKType _ = WFLKType
wfLFKindAtSound (Succ fuel) sig ctx (LKPi a k) eq =
    case wfLFKindPiSound (eqFamCheck (synthLFFamAt fuel sig ctx a)) (wfLFKindAt fuel sig (a : ctx) k) eq of
        (eqA, eqK) ->
            let hkA = synthLFFamAtSound fuel sig ctx a LKType (eqFamCheckSound (synthLFFamAt fuel sig ctx a) eqA)
                wkK = wfLFKindAtSound fuel sig (a : ctx) k eqK
             in WFLKPi hkA wkK

-- | Soundness of fuel-bounded family kind synthesis ('synthLFFamAt').
synthLFFamAtSound ::
    foreach (fuel :: Nat) (sig :: LFSig) (ctx :: LFCtx) (a :: LFFam) (k :: LFKind) ->
    synthLFFamAt fuel sig ctx a :~: Just k ->
    HasLFKind sig ctx a k
synthLFFamAtSound Zero _ _ _ _ eq = case eq of {}
synthLFFamAtSound (Succ _) (MkLFSig fds _ _) _ (LFCon c) k eq =
    LFKCon (lookupKindSound c fds k eq)
synthLFFamAtSound (Succ fuel) sig ctx (LFPi a b) k eq =
    case synthLFFamPiSound (eqFamCheck (synthLFFamAt fuel sig ctx a)) (eqFamCheck (synthLFFamAt fuel sig (a : ctx) b)) k eq of
        ((eqA, eqB), Refl) ->
            LFKPi
                (synthLFFamAtSound fuel sig ctx a LKType (eqFamCheckSound (synthLFFamAt fuel sig ctx a) eqA))
                (synthLFFamAtSound fuel sig (a : ctx) b LKType (eqFamCheckSound (synthLFFamAt fuel sig (a : ctx) b) eqB))
synthLFFamAtSound (Succ fuel) sig ctx (LFApp a m) k eq = case reveal (synthLFFamAt fuel sig ctx a) of
    Reveal Nothing eqA -> case eqA of Refl -> case eq of {}
    Reveal (Just LKType) eqA -> case eqA of Refl -> case eq of {}
    Reveal (Just (LKPi dom k0)) eqA -> case eqA of
        Refl -> case reveal (synthLFObjAt fuel sig ctx m) of
            Reveal Nothing eqM -> case eqM of Refl -> case eq of {}
            Reveal (Just argTy) eqM -> case eqM of
                Refl ->
                    synthLFFamAppCheckSound
                        a
                        dom
                        k0
                        m
                        argTy
                        (eqFam dom argTy)
                        k
                        (synthLFFamAtSound fuel sig ctx a (LKPi dom k0) eqA)
                        (synthLFObjAtSound fuel sig ctx m argTy eqM)
                        Refl
                        eq

-- | Soundness of fuel-bounded object type synthesis ('synthLFObjAt').
synthLFObjAtSound ::
    foreach (fuel :: Nat) (sig :: LFSig) (ctx :: LFCtx) (m :: LFObj) (a :: LFFam) ->
    synthLFObjAt fuel sig ctx m :~: Just a ->
    HasLFType sig ctx m a
synthLFObjAtSound Zero _ _ _ _ eq = case eq of {}
synthLFObjAtSound (Succ _) _ ctx (LOVar x) a eq =
    LFTVar (lookupCtxSound x ctx a eq)
synthLFObjAtSound (Succ _) (MkLFSig _ ods _) _ (LOCon c) a eq =
    LFTCon (lookupFamSound c ods a eq)
synthLFObjAtSound (Succ fuel) sig ctx (LOLam a m) ty eq = case reveal (eqFamCheck (synthLFFamAt fuel sig ctx a)) of
    Reveal False eqA -> case eqA of Refl -> case eq of {}
    Reveal True eqA -> case eqA of
        Refl -> case reveal (synthLFObjAt fuel sig (a : ctx) m) of
            Reveal Nothing eqM -> case eqM of Refl -> case eq of {}
            Reveal (Just b) eqM -> case eqM of
                Refl -> case eq of
                    Refl ->
                        LFTLam
                            (synthLFFamAtSound fuel sig ctx a LKType (eqFamCheckSound (synthLFFamAt fuel sig ctx a) eqA))
                            (synthLFObjAtSound fuel sig (a : ctx) m b eqM)
synthLFObjAtSound (Succ fuel) sig ctx (LOApp m n) ty eq = case reveal (synthLFObjAt fuel sig ctx m) of
    Reveal Nothing eqM -> case eqM of Refl -> case eq of {}
    Reveal (Just (LFCon _)) eqM -> case eqM of Refl -> case eq of {}
    Reveal (Just (LFApp _ _)) eqM -> case eqM of Refl -> case eq of {}
    Reveal (Just (LFPi dom cod)) eqM -> case eqM of
        Refl -> case reveal (synthLFObjAt fuel sig ctx n) of
            Reveal Nothing eqN -> case eqN of Refl -> case eq of {}
            Reveal (Just argTy) eqN -> case eqN of
                Refl ->
                    synthLFObjAppCheckSound
                        m
                        dom
                        cod
                        n
                        argTy
                        (eqFam dom argTy)
                        ty
                        (synthLFObjAtSound fuel sig ctx m (LFPi dom cod) eqM)
                        (synthLFObjAtSound fuel sig ctx n argTy eqN)
                        Refl
                        eq
synthLFObjAtSound (Succ fuel) sig ctx (LOCast m eqCert) ty eq = case reveal (synthLFObjAt fuel sig ctx m) of
    Reveal Nothing eqM -> case eqM of Refl -> case eq of {}
    Reveal (Just srcTy) eqM -> case eqM of
        Refl -> case reveal (checkLFEq sig eqCert) of
            Reveal Nothing eqC -> case eqC of Refl -> case eq of {}
            Reveal (Just (lhs, rhs)) eqC -> case eqC of
                Refl ->
                    synthLFObjCastCheckSound
                        m
                        srcTy
                        lhs
                        rhs
                        (eqFam srcTy lhs)
                        ty
                        (synthLFObjAtSound fuel sig ctx m srcTy eqM)
                        (checkLFEqSound sig eqCert lhs rhs eqC)
                        Refl
                        eq

-- | Soundness of top-level kind checking ('wfLFKind').
wfLFKindSound ::
    foreach (sig :: LFSig) (ctx :: LFCtx) (k :: LFKind) ->
    wfLFKind sig ctx k :~: True ->
    WfLFKind sig ctx k
wfLFKindSound sig ctx k eq = wfLFKindAtSound (lfKindSize k) sig ctx k eq

-- | Soundness of top-level family kind synthesis ('synthLFFam').
synthLFFamSound ::
    foreach (sig :: LFSig) (ctx :: LFCtx) (a :: LFFam) (k :: LFKind) ->
    synthLFFam sig ctx a :~: Just k ->
    HasLFKind sig ctx a k
synthLFFamSound sig ctx a k eq = synthLFFamAtSound (lfFamSize a) sig ctx a k eq

-- | Soundness of top-level object type synthesis ('synthLFObj').
synthLFObjSound ::
    foreach (sig :: LFSig) (ctx :: LFCtx) (m :: LFObj) (a :: LFFam) ->
    synthLFObj sig ctx m :~: Just a ->
    HasLFType sig ctx m a
synthLFObjSound sig ctx m a eq = synthLFObjAtSound (lfObjSize m) sig ctx m a eq

-- | Main LF certificate soundness theorem: every accepted proof object has a declarative 'HasLFType' derivation.
checkLFObjSound ::
    foreach (sig :: LFSig) (ctx :: LFCtx) (m :: LFObj) (expected :: LFFam) ->
    checkLFObj sig ctx m expected :~: True ->
    HasLFType sig ctx m expected
checkLFObjSound sig ctx m expected eq = case reveal (synthLFObj sig ctx m) of
    Reveal Nothing eqS -> case eqS of Refl -> case eq of {}
    Reveal (Just got) eqS -> case eqS of
        Refl -> case eqFamSound got expected eq of
            Refl -> synthLFObjSound sig ctx m got eqS

--------------------------------------------------------------------------------
-- Part 5: Canonical LF signature for implicational logic and proof examples
--------------------------------------------------------------------------------

{- | Edinburgh LF signature encoding minimal implicational Hilbert logic:

  * Families: @0: o :: Type@, @1: pf :: o -> Type@
  * Objects:
      * @0: arr : o -> o -> o@
      * @1: mp  : Pi a b:o. pf (arr a b) -> pf a -> pf b@
      * @2: axI : Pi a:o. pf (arr a a)@
      * @3: axK : Pi a b:o. pf (arr a (arr b a))@
      * @4: axB : Pi a b c:o. pf (arr (arr b c) (arr (arr a b) (arr a c)))@
      * @5: axC : Pi a b c:o. pf (arr (arr a (arr b c)) (arr b (arr a c)))@
      * @6: axW : Pi a b:o. pf (arr (arr a (arr a b)) (arr a b))@
      * @7: axS : Pi a b c:o. pf (arr (arr a (arr b c)) (arr (arr a b) (arr a c)))@
-}
sigHilbertLF :: LFSig
sigHilbertLF =
    let n0 = Zero
        n1 = Succ n0
        n2 = Succ n1
        o = LFCon n0
        pf x = LFApp (LFCon n1) x
        arr x y = LOApp (LOApp (LOCon n0) x) y
        v0 = LOVar n0
        v1 = LOVar n1
        v2 = LOVar n2
     in MkLFSig
            [ LKType
            , LKPi o LKType
            ]
            [ LFPi o (LFPi o o)
            , LFPi o (LFPi o (LFPi (pf (arr v1 v0)) (LFPi (pf v2) (pf v2))))
            , LFPi o (pf (arr v0 v0))
            , LFPi o (LFPi o (pf (arr v1 (arr v0 v1))))
            , LFPi o (LFPi o (LFPi o (pf (arr (arr v1 v0) (arr (arr v2 v1) (arr v2 v0))))))
            , LFPi o (LFPi o (LFPi o (pf (arr (arr v2 (arr v1 v0)) (arr v1 (arr v2 v0))))))
            , LFPi o (LFPi o (pf (arr (arr v1 (arr v1 v0)) (arr v1 v0))))
            , LFPi o (LFPi o (LFPi o (pf (arr (arr v2 (arr v1 v0)) (arr (arr v2 v1) (arr v2 v0))))))
            ]
            []

-- | Encode a propositional 'Form' into an 'LFObj' of type @o@ in 'sigHilbertLF'.
formToLFObj :: Form -> LFObj
formToLFObj (FAtom n) = LOVar n
formToLFObj (FArr a b) = LOApp (LOApp (LOCon Zero) (formToLFObj a)) (formToLFObj b)

-- | LF proof certificate @\ (a : o). axI a : Pi (a : o). pf (arr a a)@.
lfProofIdObj :: LFObj
lfProofIdObj = LOLam (LFCon Zero) (LOApp (LOCon (Succ (Succ Zero))) (LOVar Zero))

-- | Target LF family @Pi (a : o). pf (arr a a)@.
lfProofIdTy :: LFFam
lfProofIdTy = LFPi (LFCon Zero) (LFApp (LFCon (Succ Zero)) (LOApp (LOApp (LOCon Zero) (LOVar Zero)) (LOVar Zero)))

-- | LF lambda-Pi-modulo proof using an explicit beta-conversion witness inside @pf@.
lfBetaCastObj :: LFObj
lfBetaCastObj =
    let o = LFCon Zero
        pf x = LFApp (LFCon (Succ Zero)) x
        arr x y = LOApp (LOApp (LOCon Zero) x) y
        redex = LOApp (LOLam o (LOVar Zero)) (LOVar Zero)
        castEq = LEQApp (LEQRefl (LFCon (Succ Zero))) (LOEApp (LOEApp (LOERefl (LOCon Zero)) (LOEBeta o (LOVar Zero) (LOVar (Succ Zero)))) (LOERefl (LOVar (Succ Zero))))
     in LOLam o (LOLam (pf (arr redex (LOVar Zero))) (LOCast (LOVar Zero) castEq))

-- | Target LF family for 'lfBetaCastObj': @Pi a:o. pf (arr ((\x:o. x) a) a) -> pf (arr a a)@.
lfBetaCastTy :: LFFam
lfBetaCastTy =
    let o = LFCon Zero
        pf x = LFApp (LFCon (Succ Zero)) x
        arr x y = LOApp (LOApp (LOCon Zero) x) y
        redex = LOApp (LOLam o (LOVar Zero)) (LOVar Zero)
     in LFPi o (LFPi (pf (arr redex (LOVar Zero))) (pf (arr (LOVar (Succ Zero)) (LOVar (Succ Zero)))))
