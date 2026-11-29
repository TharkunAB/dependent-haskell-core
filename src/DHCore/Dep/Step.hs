{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Call-by-name reduction of the second kernel, with values, the types of
coercions without coercion variables ('CoEnds'), and determinism.

See Note [Reduction with expressions in types].
-}
module DHCore.Dep.Step (
    Value (..),
    LamValue (..),
    CoEnds (..),
    CoEndsArgs (..),
    pushFields,
    pushAll,
    Step (..),
    StepsTo (..),
    valueNoStep,
    SameEnds (..),
    coEndsUnique,
    stepUnique,
) where

import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Reduction with expressions in types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The reduction is call by name, as in Pico (Eisenberg's thesis, section
5.7). A beta step, a @let@ and a @fix@ substitute the argument with
'termRepl': its 'reflect' at type positions, because any variable of an
index datatype type can occur in a type.

A cast does not step to its body in general, because a coercion that
contains 'CoStep' relates two different types. The cast steps are:

  * 'SCastCong': the body steps;
  * 'SCastLam': the body is a lambda value. A closed coercion from a
    function type relates equal types (consistency), so the cast can go;
  * 'SPush': the body is a constructor. The cast moves into the fields
    ('CoField'), as in the rule @S_KPush@ of Pico (section 5.9). The
    target type arguments come from the coercion ('CoEnds').

A match on a cast scrutinee steps the scrutinee first, so the push rule
also covers @S_KPush@ for matches. A retained match keeps the index of its
alternatives and extends its coercion with 'CoStep' when its scrutinee
steps ('SCaseRScrut'); see Note [Retained matches] in "DHCore.Dep.Typing".
-}

-- | Closed values.
type Value :: Expr -> Type
data Value e where
    VLam :: Value (ELam a b)
    VLamR :: Value (ELamR a b)
    VTLam :: Value (ETLam k b)
    VCoLam :: Value (ECoLam t1 t2 b)
    VCon :: Value (ECon d i ts es)

-- | The values at function types.
type LamValue :: Expr -> Type
data LamValue e where
    LVLam :: LamValue (ELam a b)
    LVLamR :: LamValue (ELamR a b)
    LVTLam :: LamValue (ETLam k b)
    LVCoLam :: LamValue (ECoLam t1 t2 b)

{- | @CoEnds sig co t1 t2@: a coercion without coercion variables has the
types @t1@ and @t2@, computed from its form. The rule for 'CoTrans' does
not compare the middle types; the coercion judgment does.
-}
type CoEnds :: Sig -> Co -> Ty -> Ty -> Type
data CoEnds sig co t1 t2 where
    EndsRefl :: CoEnds sig (CoRefl t) t t
    EndsSym :: CoEnds sig co t1 t2 -> CoEnds sig (CoSym co) t2 t1
    EndsTrans :: CoEnds sig c1 t1 t2 -> CoEnds sig c2 t3 t4 -> CoEnds sig (CoTrans c1 c2) t1 t4
    EndsCon :: CoEndsArgs sig kos ts1 ts2 -> CoEnds sig (CoCon d kos) (TCon d ts1) (TCon d ts2)
    EndsPro :: CoEndsArgs sig kos ts1 ts2 -> CoEnds sig (CoPro d i kos) (TPro d i ts1) (TPro d i ts2)
    EndsStep :: CoEnds sig (CoStep e e') (TTm e) (reflect e')
    EndsNthCon ::
        CoEnds sig co (TCon d1 ts1) (TCon d2 ts2) ->
        Lookup ts1 k t1 ->
        Lookup ts2 k t2 ->
        CoEnds sig (CoNth k co) t1 t2
    EndsNthPro ::
        CoEnds sig co (TPro d1 i1 ts1) (TPro d2 i2 ts2) ->
        Lookup ts1 k t1 ->
        Lookup ts2 k t2 ->
        CoEnds sig (CoNth k co) t1 t2
    EndsField ::
        CoEnds sig co (TCon d ts1) (TCon d2 ts2) ->
        Lookup sig d (MkDecl ks cs) ->
        Lookup cs j fs ->
        Lookup fs k f ->
        CoEnds sig (CoField j k co) (substParams ts1 f) (substParams ts2 f)

-- | 'CoEnds' on each coercion of a list.
type CoEndsArgs :: Sig -> List Co -> List Ty -> List Ty -> Type
data CoEndsArgs sig kos ts1 ts2 where
    EndsNil :: CoEndsArgs sig [] [] []
    EndsCons :: CoEnds sig co t1 t2 -> CoEndsArgs sig kos ts1 ts2 -> CoEndsArgs sig (co : kos) (t1 : ts1) (t2 : ts2)

-- | The fields of a pushed constructor: field @k@ is cast with @CoField j k co@.
pushFields :: Nat -> Co -> Nat -> List Expr -> List Expr
pushFields _ _ _ [] = []
pushFields j co k (e : es) = ECast e (CoField j k co) : pushFields j co (Succ k) es

{- | The fields of a pushed constructor, from field 0. A caller of
'pushFields' in this module, so that GHC certifies it
(repros/UncalledNotCertified).
-}
pushAll :: Nat -> Co -> List Expr -> List Expr
pushAll j co es = pushFields j co Zero es

-- | One call-by-name step. See Note [Reduction with expressions in types].
type Step :: Sig -> Expr -> Expr -> Type
data Step sig e e' where
    SBeta :: Step sig (EApp (ELam a b) e) (substE Zero (termRepl e) b)
    SBetaR :: Step sig (EApp (ELamR a b) e) (substE Zero (termRepl e) b)
    STBeta :: Step sig (ETApp (ETLam k b) t) (substE Zero (typeRepl t) b)
    SCoBeta :: Step sig (ECoApp (ECoLam t1 t2 b) co) (substE Zero (coerRepl co) b)
    SAppL :: Step sig f f' -> Step sig (EApp f e) (EApp f' e)
    STAppL :: Step sig e e' -> Step sig (ETApp e t) (ETApp e' t)
    SCoAppL :: Step sig f f' -> Step sig (ECoApp f co) (ECoApp f' co)
    SCastCong :: Step sig e e' -> Step sig (ECast e co) (ECast e' co)
    SCastLam :: LamValue v -> Step sig (ECast v co) v
    SPush :: CoEnds sig co t1 (TCon d ts') -> Step sig (ECast (ECon d j ts es) co) (ECon d j ts' (pushAll j co es))
    SCase :: Lookup alts i alt -> Step sig (ECase (ECon d i ts es) r alts) (applyArgs alt es)
    SCaseScrut :: Step sig e e' -> Step sig (ECase e r alts) (ECase e' r alts)
    SCaseR :: Lookup alts j alt -> Step sig (ECaseR i (ECon d j [] es) co r alts) (ECoApp (applyArgs alt es) co)
    SCaseRScrut :: Step sig e e' -> Step sig (ECaseR i e co r alts) (ECaseR i e' (CoTrans co (CoStep e e')) r alts)
    SLet :: Step sig (ELet a e b) (substE Zero (termRepl e) b)
    SFix :: Step sig (EFix a e) (substE Zero (termRepl (EFix a e)) e)

-- | The reflexive and transitive closure of 'Step'.
type StepsTo :: Sig -> Expr -> Expr -> Type
data StepsTo sig e e' where
    StepsRefl :: StepsTo sig e e
    StepsCons :: Step sig e e1 -> StepsTo sig e1 e2 -> StepsTo sig e e2

-- | A value does not step.
valueNoStep :: Value e -> Step sig e e' -> a
valueNoStep VLam s = case s of {}
valueNoStep VLamR s = case s of {}
valueNoStep VTLam s = case s of {}
valueNoStep VCoLam s = case s of {}
valueNoStep VCon s = case s of {}

-- | A lambda value does not step.
lamNoStep :: LamValue e -> Step sig e e' -> a
lamNoStep LVLam s = case s of {}
lamNoStep LVLamR s = case s of {}
lamNoStep LVTLam s = case s of {}
lamNoStep LVCoLam s = case s of {}

-- | Two pairs of types are equal.
type SameEnds :: forall a. a -> a -> a -> a -> Type
data SameEnds t1 t2 u1 u2 where
    SameEnds :: SameEnds t1 t2 t1 t2

-- | The types of a coercion are unique.
coEndsUnique :: CoEnds sig co t1 t2 -> CoEnds sig co u1 u2 -> SameEnds t1 t2 u1 u2
coEndsUnique EndsRefl EndsRefl = SameEnds
coEndsUnique (EndsSym p) (EndsSym q) = case coEndsUnique p q of
    SameEnds -> SameEnds
coEndsUnique (EndsTrans p1 p2) (EndsTrans q1 q2) = case coEndsUnique p1 q1 of
    SameEnds -> case coEndsUnique p2 q2 of
        SameEnds -> SameEnds
coEndsUnique (EndsCon p) (EndsCon q) = case coEndsArgsUnique p q of
    SameEnds -> SameEnds
coEndsUnique (EndsPro p) (EndsPro q) = case coEndsArgsUnique p q of
    SameEnds -> SameEnds
coEndsUnique EndsStep EndsStep = SameEnds
coEndsUnique (EndsNthCon p l1 l2) (EndsNthCon q m1 m2) = case coEndsUnique p q of
    SameEnds -> case lookupUnique l1 m1 of
        Refl -> case lookupUnique l2 m2 of
            Refl -> SameEnds
coEndsUnique (EndsNthPro p l1 l2) (EndsNthPro q m1 m2) = case coEndsUnique p q of
    SameEnds -> case lookupUnique l1 m1 of
        Refl -> case lookupUnique l2 m2 of
            Refl -> SameEnds
coEndsUnique (EndsNthCon p _ _) (EndsNthPro q _ _) = case coEndsUnique p q of {}
coEndsUnique (EndsNthPro p _ _) (EndsNthCon q _ _) = case coEndsUnique p q of {}
coEndsUnique (EndsField p ld lc lf) (EndsField q md mc mf) = case coEndsUnique p q of
    SameEnds -> case lookupUnique ld md of
        Refl -> case lookupUnique lc mc of
            Refl -> case lookupUnique lf mf of
                Refl -> SameEnds

-- | 'coEndsUnique' on each coercion of a list.
coEndsArgsUnique :: CoEndsArgs sig kos ts1 ts2 -> CoEndsArgs sig kos us1 us2 -> SameEnds ts1 ts2 us1 us2
coEndsArgsUnique EndsNil EndsNil = SameEnds
coEndsArgsUnique (EndsCons p ps) (EndsCons q qs) = case coEndsUnique p q of
    SameEnds -> case coEndsArgsUnique ps qs of
        SameEnds -> SameEnds

-- | The step relation is deterministic.
stepUnique :: Step sig e e1 -> Step sig e e2 -> e1 :~: e2
stepUnique SBeta SBeta = Refl
stepUnique SBeta (SAppL s) = valueNoStep VLam s
stepUnique (SAppL s) SBeta = valueNoStep VLam s
stepUnique SBetaR SBetaR = Refl
stepUnique SBetaR (SAppL s) = valueNoStep VLamR s
stepUnique (SAppL s) SBetaR = valueNoStep VLamR s
stepUnique (SAppL s) (SAppL t) = case stepUnique s t of
    Refl -> Refl
stepUnique STBeta STBeta = Refl
stepUnique STBeta (STAppL s) = valueNoStep VTLam s
stepUnique (STAppL s) STBeta = valueNoStep VTLam s
stepUnique (STAppL s) (STAppL t) = case stepUnique s t of
    Refl -> Refl
stepUnique SCoBeta SCoBeta = Refl
stepUnique SCoBeta (SCoAppL s) = valueNoStep VCoLam s
stepUnique (SCoAppL s) SCoBeta = valueNoStep VCoLam s
stepUnique (SCoAppL s) (SCoAppL t) = case stepUnique s t of
    Refl -> Refl
stepUnique (SCastCong s) (SCastCong t) = case stepUnique s t of
    Refl -> Refl
stepUnique (SCastCong s) (SCastLam v) = lamNoStep v s
stepUnique (SCastLam v) (SCastCong s) = lamNoStep v s
stepUnique (SCastCong s) (SPush _) = valueNoStep VCon s
stepUnique (SPush _) (SCastCong s) = valueNoStep VCon s
stepUnique (SCastLam _) (SCastLam _) = Refl
stepUnique (SCastLam v) (SPush _) = case v of {}
stepUnique (SPush _) (SCastLam v) = case v of {}
stepUnique (SPush p) (SPush q) = case coEndsUnique p q of
    SameEnds -> Refl
stepUnique (SCase l) (SCase m) = case lookupUnique l m of
    Refl -> Refl
stepUnique (SCase _) (SCaseScrut s) = valueNoStep VCon s
stepUnique (SCaseScrut s) (SCase _) = valueNoStep VCon s
stepUnique (SCaseScrut s) (SCaseScrut t) = case stepUnique s t of
    Refl -> Refl
stepUnique (SCaseR l) (SCaseR m) = case lookupUnique l m of
    Refl -> Refl
stepUnique (SCaseR _) (SCaseRScrut s) = valueNoStep VCon s
stepUnique (SCaseRScrut s) (SCaseR _) = valueNoStep VCon s
stepUnique (SCaseRScrut s) (SCaseRScrut t) = case stepUnique s t of
    Refl -> Refl
stepUnique SLet SLet = Refl
stepUnique SFix SFix = Refl
