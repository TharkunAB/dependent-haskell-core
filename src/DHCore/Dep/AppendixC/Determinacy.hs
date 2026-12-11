{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Syntactic determinacy of kinding, typing, nominal coercions, and
representational coercions (Eisenberg's thesis, Appendix C, Lemma C.20,
parts 1 and 2; part 3 is "DHCore.Dep.Step".'DHCore.Dep.Step.stepUnique').

All four judgments are unconditionally deterministic with no 'WfSig' or
'WfCtx' premises: positional 'Nat' indices determine signature and context
entries uniquely, and every rule fixes its output type, kind, or endpoints
from its syntax and sub-derivations.
-}
module DHCore.Dep.AppendixC.Determinacy (
    CoEndsEq (..),
    CoArgsEndsEq (..),
    lookupEntryUnique (..),
    kindUnique (..),
    tyUnique (..),
    coUnique (..),
    coArgsUnique (..),
    kcoUnique (..),
    rcoUnique (..),
    rcoArgsUnique (..),
    subMultUnique (..),
) where

import DHCore.Dep.AppendixC.Strengthen.Syntax (shiftTyInj)
import DHCore.Dep.Context (Is (..), lookupEntryUnique)
import DHCore.Dep.Sig (lookupUnique)
import DHCore.Dep.Step (Eq2 (..), PackedWitness (..))
import qualified DHCore.Dep.Step as Step
import DHCore.Dep.Syntax (shiftTy (..))
import DHCore.Dep.Typing (
    CoArgs,
    CoHas,
    HasKind (..),
    HasType (..),
    KCoHas,
    RCoArgs,
    RCoHas,
    SubMultHas,
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | Equality of both endpoints of two coercion derivations.
type CoEndsEq :: a -> a -> a -> a -> Type
data CoEndsEq l1 r1 l2 r2 where
    CoEndsEq :: l1 :~: l2 -> r1 :~: r2 -> CoEndsEq l1 r1 l2 r2

-- | Equality of both endpoint lists of two coercion-argument derivations.
type CoArgsEndsEq :: a -> a -> a -> a -> Type
data CoArgsEndsEq l1 r1 l2 r2 where
    CoArgsEndsEq :: l1 :~: l2 -> r1 :~: r2 -> CoArgsEndsEq l1 r1 l2 r2

-- | 'PackedWitness' determines the witness type uniquely from the package syntax.
packedWitnessUnique :: PackedWitness sig g t schema w1 -> PackedWitness sig g t schema w2 -> w1 :~: w2
packedWitnessUnique (BareWitness _) (BareWitness _) = Refl
packedWitnessUnique (CastWitness _ _) (CastWitness _ _) = Refl

-- | Lemma C.20 part 1 (kinding): @HasKind sig g t k1@ and @HasKind sig g t k2@ imply @k1 :~: k2@.
kindUnique :: HasKind sig g t k1 -> HasKind sig g t k2 -> k1 :~: k2
kindUnique (KVarT l1) (KVarT l2) = case lookupEntryUnique l1 l2 of Refl -> Refl
kindUnique (KVarT l1) (KVarTR l2) = case lookupEntryUnique l1 l2 of {}
kindUnique (KVarT l1) (KVarR l2) = case lookupEntryUnique l1 l2 of {}
kindUnique (KVarT l1) (KVarO l2) = case lookupEntryUnique l1 l2 of {}
kindUnique (KVarTR l1) (KVarT l2) = case lookupEntryUnique l1 l2 of {}
kindUnique (KVarTR l1) (KVarTR l2) = case lookupEntryUnique l1 l2 of Refl -> Refl
kindUnique (KVarTR l1) (KVarR l2) = case lookupEntryUnique l1 l2 of {}
kindUnique (KVarTR l1) (KVarO l2) = case lookupEntryUnique l1 l2 of {}
kindUnique (KVarR l1) (KVarT l2) = case lookupEntryUnique l1 l2 of {}
kindUnique (KVarR l1) (KVarTR l2) = case lookupEntryUnique l1 l2 of {}
kindUnique (KVarR l1) (KVarR l2) = case lookupEntryUnique l1 l2 of Refl -> Refl
kindUnique (KVarR l1) (KVarO l2) = case lookupEntryUnique l1 l2 of {}
kindUnique (KVarO l1) (KVarT l2) = case lookupEntryUnique l1 l2 of {}
kindUnique (KVarO l1) (KVarTR l2) = case lookupEntryUnique l1 l2 of {}
kindUnique (KVarO l1) (KVarR l2) = case lookupEntryUnique l1 l2 of {}
kindUnique (KVarO l1) (KVarO l2) = case lookupEntryUnique l1 l2 of Refl -> Refl
kindUnique (KHidden _ d1) (KHidden _ d2) = case tyUnique d1 d2 of Refl -> Refl
kindUnique (KFamily _ _) (KFamily _ _) = Refl
kindUnique KPrim KPrim = Refl
kindUnique (KArrPrim _ _ _) (KArrPrim _ _ _) = Refl
kindUnique (KArrPrim _ _ _) (KArr _ _ _ _) = Refl
kindUnique (KArr _ _ _ _) (KArrPrim _ _ _) = Refl
kindUnique (KArr _ _ _ _) (KArr _ _ _ _) = Refl
kindUnique (KArrSolo _ _ _ _) (KArrSolo _ _ _ _) = Refl
kindUnique (KArrSolo _ _ _ _) (KArr _ _ _ _) = Refl
kindUnique (KArr _ _ _ _) (KArrSolo _ _ _ _) = Refl
kindUnique (KSolo _) (KSolo _) = Refl
kindUnique KMatchability KMatchability = Refl
kindUnique KMultiplicity KMultiplicity = Refl
kindUnique KMultOne KMultOne = Refl
kindUnique KMultMany KMultMany = Refl
kindUnique (KMultMul _ _) (KMultMul _ _) = Refl
kindUnique KSize KSize = Refl
kindUnique KExtSize KExtSize = Refl
kindUnique KSize0 KSize0 = Refl
kindUnique (KSizeUp _) (KSizeUp _) = Refl
kindUnique (KSizeMax _ _) (KSizeMax _ _) = Refl
kindUnique (KSizeFin _) (KSizeFin _) = Refl
kindUnique KSizeInfty KSizeInfty = Refl
kindUnique (KSizeLt _ _) (KSizeLt _ _) = Refl
kindUnique (KSizeLe _ _) (KSizeLe _ _) = Refl
kindUnique (KSizeSub _ _) (KSizeSub _ _) = Refl
kindUnique (KDelayed _ _) (KDelayed _ _) = Refl
kindUnique (KSizeArr _ _) (KSizeArr _ _) = Refl
kindUnique (KAll _ _ _) (KAll _ _ _) = Refl
kindUnique (KExists _ _) (KExists _ _) = Refl
kindUnique (KPi _ _ _ _) (KPi _ _ _ _) = Refl
kindUnique (KCoArr _ _ _) (KCoArr _ _ _) = Refl
kindUnique (KCoArrR _ _ _) (KCoArrR _ _ _) = Refl
kindUnique (KCon l1) (KCon l2) = case lookupUnique l1 l2 of Refl -> Refl
kindUnique (KApp hf1 _ _) (KApp hf2 _ _) = case kindUnique hf1 hf2 of Refl -> Refl
kindUnique (KCApp hf1 _ _) (KCApp hf2 _ _) = case kindUnique hf1 hf2 of Refl -> Refl
kindUnique (KCast _ _ hk1) (KCast _ _ hk2) = case Step.kcoUnique hk1 hk2 of Eq2 _ Refl -> Refl
kindUnique (KPro _ _ _ _ _) (KPro _ _ _ _ _) = Refl
kindUnique (KTm d1 _) (KTm d2 _) = case tyUnique d1 d2 of Refl -> Refl

-- | Lemma C.20 part 1 (typing): @HasType sig g e a1@ and @HasType sig g e a2@ imply @a1 :~: a2@.
tyUnique :: HasType sig g e a1 -> HasType sig g e a2 -> a1 :~: a2
tyUnique TyIntAdd{} TyIntAdd{} = Refl
tyUnique (TySolo _ d1) (TySolo _ d2) = case tyUnique d1 d2 of Refl -> Refl
tyUnique (TyCaseSolo _ _ da1 _) (TyCaseSolo _ _ da2 _) = case tyUnique da1 da2 of Refl -> Refl
tyUnique (TyVar l1) (TyVar l2) = case lookupEntryUnique l1 l2 of Refl -> Refl
tyUnique (TyVar l1) (TyVarR l2) = case lookupEntryUnique l1 l2 of {}
tyUnique (TyVar l1) (TyVarTR l2) = case lookupEntryUnique l1 l2 of {}
tyUnique (TyVarR l1) (TyVar l2) = case lookupEntryUnique l1 l2 of {}
tyUnique (TyVarR l1) (TyVarR l2) = case lookupEntryUnique l1 l2 of Refl -> Refl
tyUnique (TyVarR l1) (TyVarTR l2) = case lookupEntryUnique l1 l2 of {}
tyUnique (TyVarTR l1) (TyVar l2) = case lookupEntryUnique l1 l2 of {}
tyUnique (TyVarTR l1) (TyVarR l2) = case lookupEntryUnique l1 l2 of {}
tyUnique (TyVarTR l1) (TyVarTR l2) = case lookupEntryUnique l1 l2 of Refl -> Refl
tyUnique TyMatch TyMatch = Refl
tyUnique TyMultOne TyMultOne = Refl
tyUnique TyMultMany TyMultMany = Refl
tyUnique (TyMultMul _ _) (TyMultMul _ _) = Refl
tyUnique TySize0 TySize0 = Refl
tyUnique (TySizeUp _) (TySizeUp _) = Refl
tyUnique (TySizeMax _ _) (TySizeMax _ _) = Refl
tyUnique (TySizeFin _) (TySizeFin _) = Refl
tyUnique TySizeInfty TySizeInfty = Refl
tyUnique (TySizeOrdLam _ _ (Is r1) _ d1) (TySizeOrdLam _ _ (Is r2) _ d2) =
    case shiftTyInj Zero r1 r2 (tyUnique d1 d2) of Refl -> Refl
tyUnique (TySizeSubLam _ _ (Is r1) _ d1) (TySizeSubLam _ _ (Is r2) _ d2) =
    case shiftTyInj Zero r1 r2 (tyUnique d1 d2) of Refl -> Refl
tyUnique (TySizeOrdApp df1 _) (TySizeOrdApp df2 _) = case tyUnique df1 df2 of Refl -> Refl
tyUnique (TySizeSubApp df1 _) (TySizeSubApp df2 _) = case tyUnique df1 df2 of Refl -> Refl
tyUnique (TyDelay _ _ _) (TyDelay _ _ _) = Refl
tyUnique (TyForce dd1 _ _) (TyForce dd2 _ _) = case tyUnique dd1 dd2 of Refl -> Refl
tyUnique (TyCoerceSize _ d1) (TyCoerceSize _ d2) = case Step.sizeSubUnique d1 d2 of Eq2 _ eq -> eq
tyUnique TyLit TyLit = Refl
tyUnique (TyLam _ _ d1 _) (TyLam _ _ d2 _) = case tyUnique d1 d2 of Refl -> Refl
tyUnique (TyLamR _ _ _ d1) (TyLamR _ _ _ d2) = case tyUnique d1 d2 of Refl -> Refl
tyUnique (TyApp df1 _) (TyApp df2 _) = case tyUnique df1 df2 of Refl -> Refl
tyUnique (TyApp df1 _) (TyAppR df2 _) = case tyUnique df1 df2 of {}
tyUnique (TyAppR df1 _) (TyApp df2 _) = case tyUnique df1 df2 of {}
tyUnique (TyAppR df1 _) (TyAppR df2 _) = case tyUnique df1 df2 of Refl -> Refl
tyUnique (TyTLam _ _ d1) (TyTLam _ _ d2) = case tyUnique d1 d2 of Refl -> Refl
tyUnique (TyTApp de1 _) (TyTApp de2 _) = case tyUnique de1 de2 of Refl -> Refl
tyUnique (TyCoLam _ _ _ d1) (TyCoLam _ _ _ d2) = case tyUnique d1 d2 of Refl -> Refl
tyUnique (TyCoLamR _ _ _ d1) (TyCoLamR _ _ _ d2) = case tyUnique d1 d2 of Refl -> Refl
tyUnique (TyPack _ _ _) (TyPack _ _ _) = Refl
tyUnique (TyUnpack _ _ _ _ _) (TyUnpack _ _ _ _ _) = Refl
tyUnique (TyPrivateField _ _ _ _ _) (TyPrivateField _ _ _ _ _) = Refl
tyUnique (TyObservedCase _ _ _ _ _ _ _ _ _ _) (TyObservedCase _ _ _ _ _ _ _ _ _ _) = Refl
tyUnique (TyObservedField obs1 _ _ _) (TyObservedField obs2 _ _ _) = case packedWitnessUnique obs1 obs2 of Refl -> Refl
tyUnique (TyUnpackNested _ _ _ _ _ _ _ _) (TyUnpackNested _ _ _ _ _ _ _ _) = Refl
tyUnique (TyUnpackCase _ _ _ _ _ _ _ _) (TyUnpackCase _ _ _ _ _ _ _ _) = Refl
tyUnique (TyUnpackPack _ (Is r1) _ db1) (TyUnpackPack _ (Is r2) _ db2) =
    shiftTyInj Zero r1 r2 (shiftTyInj Zero (shiftTy Zero r1) (shiftTy Zero r2) (tyUnique db1 db2))
tyUnique (TyCoApp df1 _) (TyCoApp df2 _) = case tyUnique df1 df2 of Refl -> Refl
tyUnique (TyCoAppR df1 _) (TyCoAppR df2 _) = case tyUnique df1 df2 of Refl -> Refl
tyUnique (TyCastPrim _ d1) (TyCastPrim _ d2) = case coUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastPrim _ d1) (TyCast _ d2 _) = case coUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCast _ d1 _) (TyCastPrim _ d2) = case coUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCast _ d1 _) (TyCast _ d2 _) = case coUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastSolo _ d1 _) (TyCastSolo _ d2 _) = case coUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastSolo _ d1 _) (TyCast _ d2 _) = case coUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCast _ d1 _) (TyCastSolo _ d2 _) = case coUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastSolo _ d1 _) (TyCastPrim _ d2) = case coUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastPrim _ d1) (TyCastSolo _ d2 _) = case coUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastRPrim _ d1) (TyCastRPrim _ d2) = case rcoUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastRPrim _ d1) (TyCastR _ d2 _) = case rcoUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastR _ d1 _) (TyCastRPrim _ d2) = case rcoUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastR _ d1 _) (TyCastR _ d2 _) = case rcoUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastRSolo _ d1 _) (TyCastRSolo _ d2 _) = case rcoUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastRSolo _ d1 _) (TyCastR _ d2 _) = case rcoUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastR _ d1 _) (TyCastRSolo _ d2 _) = case rcoUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastRSolo _ d1 _) (TyCastRPrim _ d2) = case rcoUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastRPrim _ d1) (TyCastRSolo _ d2 _) = case rcoUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TySubMult _ d1) (TySubMult _ d2) = case subMultUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCon _ _ _ _) (TyCon _ _ _ _) = Refl
tyUnique (TyCaseMatch _ _ _ _) (TyCaseMatch _ _ _ _) = Refl
tyUnique (TyCaseLit _ _ _ _ _) (TyCaseLit _ _ _ _ _) = Refl
tyUnique (TyCase _ _ _ _ _ _) (TyCase _ _ _ _ _ _) = Refl
tyUnique (TyCaseR _ _ _ _ _ _ _ _) (TyCaseR _ _ _ _ _ _ _ _) = Refl
tyUnique (TyLet _ _ _ db1 _ _) (TyLet _ _ _ db2 _ _) = case tyUnique db1 db2 of Refl -> Refl
tyUnique (TyFix _ _) (TyFix _ _) = Refl
tyUnique (TyAbsurd _ _ _) (TyAbsurd _ _ _) = Refl

-- | Lemma C.20 part 2 (nominal coercions): @CoHas@ determines both endpoints uniquely.
coUnique :: CoHas sig g co l1 r1 -> CoHas sig g co l2 r2 -> CoEndsEq l1 r1 l2 r2
coUnique d1 d2 = case Step.coUnique d1 d2 of
    Eq2 eqL eqR -> CoEndsEq eqL eqR

-- | Determinacy for nominal coercion argument lists.
coArgsUnique :: CoArgs sig g kos l1 r1 -> CoArgs sig g kos l2 r2 -> CoArgsEndsEq l1 r1 l2 r2
coArgsUnique ds1 ds2 = case Step.coArgsUnique ds1 ds2 of
    Eq2 eqL eqR -> CoArgsEndsEq eqL eqR

-- | Determinacy for kind coercions: @KCoHas@ determines both endpoints uniquely.
kcoUnique :: KCoHas sig g kco k1 r1 -> KCoHas sig g kco k2 r2 -> CoEndsEq k1 r1 k2 r2
kcoUnique d1 d2 = case Step.kcoUnique d1 d2 of
    Eq2 eqL eqR -> CoEndsEq eqL eqR

-- | Lemma C.20 part 2 (representational coercions): @RCoHas@ determines both endpoints uniquely.
rcoUnique :: RCoHas sig g rco l1 r1 -> RCoHas sig g rco l2 r2 -> CoEndsEq l1 r1 l2 r2
rcoUnique d1 d2 = case Step.rcoUnique d1 d2 of
    Eq2 eqL eqR -> CoEndsEq eqL eqR

-- | Determinacy for role-tagged representational coercion argument lists.
rcoArgsUnique :: RCoArgs sig g rargs rs1 l1 r1 -> RCoArgs sig g rargs rs2 l2 r2 -> CoArgsEndsEq l1 r1 l2 r2
rcoArgsUnique ds1 ds2 = case Step.rcoArgsUnique ds1 ds2 of
    Eq2 eqL eqR -> CoArgsEndsEq eqL eqR

-- | Determinacy for directional sub-multiplicity coercions.
subMultUnique :: SubMultHas sig g sc l1 r1 -> SubMultHas sig g sc l2 r2 -> CoEndsEq l1 r1 l2 r2
subMultUnique d1 d2 = case Step.subMultUnique d1 d2 of
    Eq2 eqL eqR -> CoEndsEq eqL eqR
