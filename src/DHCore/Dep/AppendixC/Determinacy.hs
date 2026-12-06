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
    rcoUnique (..),
    rcoArgsUnique (..),
) where

import DHCore.Dep.AppendixC.Strengthen.Syntax (shiftTyInj)
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Retained (FunView (..))
import DHCore.Dep.Sig (Con (..), Decl (..), lookupUnique)
import DHCore.Dep.Step (PackedWitness (..))
import DHCore.Dep.Syntax (shiftTy (..))
import DHCore.Dep.Typing (
    CoArgs (..),
    CoHas (..),
    Entry,
    HasKind (..),
    HasType (..),
    LookupEntry (..),
    RCoArgs (..),
    RCoHas (..),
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

-- | Equality of both components of a 'FunView'.
type FunViewEq :: a -> a -> a -> a -> Type
data FunViewEq a1 b1 a2 b2 where
    FunViewEq :: a1 :~: a2 -> b1 :~: b2 -> FunViewEq a1 b1 a2 b2

-- | Positional de Bruijn lookup in a context is unconditionally unique (Lemma C.17).
lookupEntryUnique :: LookupEntry g x en1 -> LookupEntry g x en2 -> en1 :~: en2
lookupEntryUnique EHere EHere = Refl
lookupEntryUnique (EThere l1) (EThere l2) = case lookupEntryUnique l1 l2 of
    Refl -> Refl

-- | 'FunView' determines domain and body uniquely.
funViewUnique :: FunView t a1 b1 -> FunView t a2 b2 -> FunViewEq a1 b1 a2 b2
funViewUnique OrdinaryFun OrdinaryFun = FunViewEq Refl Refl
funViewUnique RetainedFun RetainedFun = FunViewEq Refl Refl

-- | 'PackedWitness' determines the witness type uniquely from the package syntax.
packedWitnessUnique :: PackedWitness sig t schema w1 -> PackedWitness sig t schema w2 -> w1 :~: w2
packedWitnessUnique (BareWitness _) (BareWitness _) = Refl
packedWitnessUnique (CastWitness _) (CastWitness _) = Refl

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
kindUnique (KArrPrim _ _) (KArrPrim _ _) = Refl
kindUnique (KArrPrim _ _) (KArr _ _ _) = Refl
kindUnique (KArr _ _ _) (KArrPrim _ _) = Refl
kindUnique (KArr _ _ _) (KArr _ _ _) = Refl
kindUnique KMatchability KMatchability = Refl
kindUnique (KAll _ _ _) (KAll _ _ _) = Refl
kindUnique (KExists _ _) (KExists _ _) = Refl
kindUnique (KPi _ _ _) (KPi _ _ _) = Refl
kindUnique (KCoArr _ _ _) (KCoArr _ _ _) = Refl
kindUnique (KCoArrR _ _ _) (KCoArrR _ _ _) = Refl
kindUnique (KCon l1) (KCon l2) = case lookupUnique l1 l2 of Refl -> Refl
kindUnique (KApp hf1 _ _) (KApp hf2 _ _) = case kindUnique hf1 hf2 of Refl -> Refl
kindUnique (KCast _ hr1) (KCast _ hr2) = case rcoUnique hr1 hr2 of CoEndsEq Refl _ -> Refl
kindUnique (KPro _ _ _ _ _) (KPro _ _ _ _ _) = Refl
kindUnique (KTm d1 _) (KTm d2 _) = case tyUnique d1 d2 of Refl -> Refl

-- | Lemma C.20 part 1 (typing): @HasType sig g e a1@ and @HasType sig g e a2@ imply @a1 :~: a2@.
tyUnique :: HasType sig g e a1 -> HasType sig g e a2 -> a1 :~: a2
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
tyUnique TyLit TyLit = Refl
tyUnique (TyLam _ d1 _) (TyLam _ d2 _) = case tyUnique d1 d2 of Refl -> Refl
tyUnique (TyLamR _ _ d1) (TyLamR _ _ d2) = case tyUnique d1 d2 of Refl -> Refl
tyUnique (TyApp df1 _) (TyApp df2 _) = case tyUnique df1 df2 of Refl -> Refl
tyUnique (TyApp df1 _) (TyAppR df2 _) = case tyUnique df1 df2 of {}
tyUnique (TyAppR df1 _) (TyApp df2 _) = case tyUnique df1 df2 of {}
tyUnique (TyAppR df1 _) (TyAppR df2 _) = case tyUnique df1 df2 of Refl -> Refl
tyUnique (TyTLam _ _ d1) (TyTLam _ _ d2) = case tyUnique d1 d2 of Refl -> Refl
tyUnique (TyTApp de1 _) (TyTApp de2 _) = case tyUnique de1 de2 of Refl -> Refl
tyUnique (TyCoLam _ _ _ d1) (TyCoLam _ _ _ d2) = case tyUnique d1 d2 of Refl -> Refl
tyUnique (TyCoLamR _ _ _ d1) (TyCoLamR _ _ _ d2) = case tyUnique d1 d2 of Refl -> Refl
tyUnique (TyPack _ _ _) (TyPack _ _ _) = Refl
tyUnique (TyUnpack _ _ _ _) (TyUnpack _ _ _ _) = Refl
tyUnique (TyPrivateField _ _ _ _ _) (TyPrivateField _ _ _ _ _) = Refl
tyUnique (TyObservedCase _ _ _ _ _ _ _ _ _ _) (TyObservedCase _ _ _ _ _ _ _ _ _ _) = Refl
tyUnique (TyObservedField obs1 _ _ _) (TyObservedField obs2 _ _ _) = case packedWitnessUnique obs1 obs2 of Refl -> Refl
tyUnique (TyUnpackNested _ _ _ _ _ _ _ _) (TyUnpackNested _ _ _ _ _ _ _ _) = Refl
tyUnique (TyUnpackCase _ _ _ _ _ _ _ _) (TyUnpackCase _ _ _ _ _ _ _ _) = Refl
tyUnique (TyUnpackPack (Is r1) _ db1) (TyUnpackPack (Is r2) _ db2) =
    shiftTyInj Zero r1 r2 (shiftTyInj Zero (shiftTy Zero r1) (shiftTy Zero r2) (tyUnique db1 db2))
tyUnique (TyCoApp df1 _) (TyCoApp df2 _) = case tyUnique df1 df2 of Refl -> Refl
tyUnique (TyCoAppR df1 _) (TyCoAppR df2 _) = case tyUnique df1 df2 of Refl -> Refl
tyUnique (TyCastPrim _ d1) (TyCastPrim _ d2) = case coUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastPrim _ d1) (TyCast _ d2 _) = case coUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCast _ d1 _) (TyCastPrim _ d2) = case coUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCast _ d1 _) (TyCast _ d2 _) = case coUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastRPrim _ d1) (TyCastRPrim _ d2) = case rcoUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastRPrim _ d1) (TyCastR _ d2 _) = case rcoUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastR _ d1 _) (TyCastRPrim _ d2) = case rcoUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCastR _ d1 _) (TyCastR _ d2 _) = case rcoUnique d1 d2 of CoEndsEq _ eq -> eq
tyUnique (TyCon _ _ _ _) (TyCon _ _ _ _) = Refl
tyUnique (TyCaseMatch _ _ _ _) (TyCaseMatch _ _ _ _) = Refl
tyUnique (TyCaseLit _ _ _ _ _) (TyCaseLit _ _ _ _ _) = Refl
tyUnique (TyCase _ _ _ _ _) (TyCase _ _ _ _ _) = Refl
tyUnique (TyCaseR _ _ _ _ _ _ _) (TyCaseR _ _ _ _ _ _ _) = Refl
tyUnique (TyLet _ _ db1 _) (TyLet _ _ db2 _) = case tyUnique db1 db2 of Refl -> Refl
tyUnique (TyFix _ _) (TyFix _ _) = Refl
tyUnique (TyAbsurd _ _ _) (TyAbsurd _ _ _) = Refl

-- | Lemma C.20 part 2 (nominal coercions): @CoHas@ determines both endpoints uniquely.
coUnique :: CoHas sig g co l1 r1 -> CoHas sig g co l2 r2 -> CoEndsEq l1 r1 l2 r2
coUnique CRefl CRefl = CoEndsEq Refl Refl
coUnique (CSym d1) (CSym d2) = case coUnique d1 d2 of CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CTrans a1 b1) (CTrans a2 b2) = case coUnique a1 a2 of
    CoEndsEq Refl _ -> case coUnique b1 b2 of
        CoEndsEq _ Refl -> CoEndsEq Refl Refl
coUnique (CVar l1) (CVar l2) = case lookupEntryUnique l1 l2 of Refl -> CoEndsEq Refl Refl
coUnique (CFamily ld1 li1 _ _) (CFamily ld2 li2 _ _) = case lookupUnique ld1 ld2 of
    Refl -> case lookupUnique li1 li2 of
        Refl -> CoEndsEq Refl Refl
coUnique (CFamilyCong _ ds1 _ _) (CFamilyCong _ ds2 _ _) = case coArgsUnique ds1 ds2 of
    CoArgsEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CCon ds1) (CCon ds2) = case coArgsUnique ds1 ds2 of
    CoArgsEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CApp f1 a1 _ _) (CApp f2 a2 _ _) = case coUnique f1 f2 of
    CoEndsEq Refl Refl -> case coUnique a1 a2 of
        CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CAppL _ _ d1) (CAppL _ _ d2) = case coUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CAppR _ _ d1) (CAppR _ _ d2) = case coUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CPro ds1) (CPro ds2) = case coArgsUnique ds1 ds2 of
    CoArgsEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CStep _ _) (CStep _ _) = CoEndsEq Refl Refl
coUnique (CNthCon d1 eq11 eq12 l11 l12) (CNthCon d2 eq21 eq22 l21 l22) = case coUnique d1 d2 of
    CoEndsEq Refl Refl -> case eq11 of
        Refl -> case eq21 of
            Refl -> case eq12 of
                Refl -> case eq22 of
                    Refl -> case lookupUnique l11 l21 of
                        Refl -> case lookupUnique l12 l22 of
                            Refl -> CoEndsEq Refl Refl
coUnique (CNthCon d1 eq11 _ _ _) (CNthPro d2 _ _) = case coUnique d1 d2 of
    CoEndsEq Refl _ -> case eq11 of {}
coUnique (CNthPro d1 _ _) (CNthCon d2 eq21 _ _ _) = case coUnique d1 d2 of
    CoEndsEq Refl _ -> case eq21 of {}
coUnique (CNthPro d1 l11 l12) (CNthPro d2 l21 l22) = case coUnique d1 d2 of
    CoEndsEq Refl Refl -> case lookupUnique l11 l21 of
        Refl -> case lookupUnique l12 l22 of
            Refl -> CoEndsEq Refl Refl
coUnique (CField d1 eq11 eq12 ld1 lc1 _ _ e11 e12) (CField d2 eq21 eq22 ld2 lc2 _ _ e21 e22) =
    case coUnique d1 d2 of
        CoEndsEq Refl Refl -> case eq11 of
            Refl -> case eq21 of
                Refl -> case eq12 of
                    Refl -> case eq22 of
                        Refl -> case lookupUnique ld1 ld2 of
                            Refl -> case lookupUnique lc1 lc2 of
                                Refl -> case e11 of
                                    Refl -> case e21 of
                                        Refl -> case e12 of
                                            Refl -> case e22 of
                                                Refl -> CoEndsEq Refl Refl
coUnique (CCaseR di1 dr1 ds1 dks1 _ _) (CCaseR di2 dr2 ds2 dks2 _ _) =
    case coUnique di1 di2 of
        CoEndsEq Refl Refl -> case coUnique dr1 dr2 of
            CoEndsEq Refl Refl -> case coUnique ds1 ds2 of
                CoEndsEq Refl Refl -> case coArgsUnique dks1 dks2 of
                    CoArgsEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CCase dr1 ds1 dks1 _ _) (CCase dr2 ds2 dks2 _ _) =
    case coUnique dr1 dr2 of
        CoEndsEq Refl Refl -> case coUnique ds1 ds2 of
            CoEndsEq Refl Refl -> case coArgsUnique dks1 dks2 of
                CoArgsEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CCall ds1) (CCall ds2) = case coArgsUnique ds1 ds2 of
    CoArgsEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CArr _ a1 b1) (CArr _ a2 b2) = case coUnique a1 a2 of
    CoEndsEq Refl Refl -> case coUnique b1 b2 of
        CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CAllFunBody d1 _ _) (CAllFunBody d2 _ _) = case coUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CAllIndexDom d1 _ _ _) (CAllIndexDom d2 _ _ _) = case coUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CAllFunFlag d1 _ _ _) (CAllFunFlag d2 _ _ _) = case coUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CAll _ _ d1) (CAll _ _ d2) = case coUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CExists d1 _ _) (CExists d2 _ _) = case coUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CPi _ _ _ _ d1) (CPi _ _ _ _ d2) = case coUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CPiD _ a1 _ _ _ _ b1) (CPiD _ a2 _ _ _ _ b2) = case coUnique a1 a2 of
    CoEndsEq Refl Refl -> case coUnique b1 b2 of
        CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CPiDom d1) (CPiDom d2) = case coUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CDom v11 v12 d1) (CDom v21 v22 d2) = case coUnique d1 d2 of
    CoEndsEq Refl Refl -> case funViewUnique v11 v21 of
        FunViewEq Refl _ -> case funViewUnique v12 v22 of
            FunViewEq Refl _ -> CoEndsEq Refl Refl
coUnique (CCod d1) (CCod d2) = case coUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CInst d1 a1 _ _) (CInst d2 a2 _ _) = case coUnique d1 d2 of
    CoEndsEq Refl Refl -> case coUnique a1 a2 of
        CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CInstR d1 a1 _ _) (CInstR d2 a2 _ _) = case coUnique d1 d2 of
    CoEndsEq Refl Refl -> case coUnique a1 a2 of
        CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CCoInst d1 _ _) (CCoInst d2 _ _) = case coUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CGReflFun _) (CGReflFun _) = CoEndsEq Refl Refl
coUnique (CGRefl _ _) (CGRefl _ _) = CoEndsEq Refl Refl
coUnique (CFieldR d1 eq11 eq12 ld1 lc1 _ _ _ e11 e12) (CFieldR d2 eq21 eq22 ld2 lc2 _ _ _ e21 e22) =
    case rcoUnique d1 d2 of
        CoEndsEq Refl Refl -> case eq11 of
            Refl -> case eq21 of
                Refl -> case eq12 of
                    Refl -> case eq22 of
                        Refl -> case lookupUnique ld1 ld2 of
                            Refl -> case lookupUnique lc1 lc2 of
                                Refl -> case e11 of
                                    Refl -> case e21 of
                                        Refl -> case e12 of
                                            Refl -> case e22 of
                                                Refl -> CoEndsEq Refl Refl
coUnique (CCoArrL d1) (CCoArrL d2) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CCoArrR d1) (CCoArrR d2) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
coUnique (CAllDom d1) (CAllDom d2) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl

-- | Determinacy for nominal coercion argument lists.
coArgsUnique :: CoArgs sig g kos l1 r1 -> CoArgs sig g kos l2 r2 -> CoArgsEndsEq l1 r1 l2 r2
coArgsUnique CoArgsNil CoArgsNil = CoArgsEndsEq Refl Refl
coArgsUnique (CoArgsCons c1 cs1) (CoArgsCons c2 cs2) = case coUnique c1 c2 of
    CoEndsEq Refl Refl -> case coArgsUnique cs1 cs2 of
        CoArgsEndsEq Refl Refl -> CoArgsEndsEq Refl Refl

-- | Lemma C.20 part 2 (representational coercions): @RCoHas@ determines both endpoints uniquely.
rcoUnique :: RCoHas sig g rco l1 r1 -> RCoHas sig g rco l2 r2 -> CoEndsEq l1 r1 l2 r2
rcoUnique RCRefl RCRefl = CoEndsEq Refl Refl
rcoUnique (RCVar l1) (RCVar l2) = case lookupEntryUnique l1 l2 of Refl -> CoEndsEq Refl Refl
rcoUnique (RCCoArrRR d1) (RCCoArrRR d2) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCCoArrLR d1) (RCCoArrLR d2) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCSym d1) (RCSym d2) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCTrans a1 b1) (RCTrans a2 b2) = case rcoUnique a1 a2 of
    CoEndsEq Refl _ -> case rcoUnique b1 b2 of
        CoEndsEq _ Refl -> CoEndsEq Refl Refl
rcoUnique (RCSub d1) (RCSub d2) = coUnique d1 d2
rcoUnique (RCNew l1 _) (RCNew l2 _) = case lookupUnique l1 l2 of Refl -> CoEndsEq Refl Refl
rcoUnique (RCArr _ a1 b1) (RCArr _ a2 b2) = case rcoUnique a1 a2 of
    CoEndsEq Refl Refl -> case rcoUnique b1 b2 of
        CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCAll _ _ d1) (RCAll _ _ d2) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCExists d1 _ _) (RCExists d2 _ _) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCReplay _ _ _ _ _ _) (RCReplay _ _ _ _ _ _) = CoEndsEq Refl Refl
rcoUnique (RCPackKind _ _ _ _) (RCPackKind _ _ _ _) = CoEndsEq Refl Refl
rcoUnique (RCPackKind _ _ _ _) (RCPackField _ _ _ _) = CoEndsEq Refl Refl
rcoUnique (RCPackField _ _ _ _) (RCPackKind _ _ _ _) = CoEndsEq Refl Refl
rcoUnique (RCPackField _ _ _ _) (RCPackField _ _ _ _) = CoEndsEq Refl Refl
rcoUnique (RCPi _ _ _ _ d1) (RCPi _ _ _ _ d2) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCPiD _ a1 _ _ _ _ b1) (RCPiD _ a2 _ _ _ _ b2) = case coUnique a1 a2 of
    CoEndsEq Refl Refl -> case rcoUnique b1 b2 of
        CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCCon _ _ ds1) (RCCon _ _ ds2) = case rcoArgsUnique ds1 ds2 of
    CoArgsEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCApp f1 a1 _ _) (RCApp f2 a2 _ _) = case rcoUnique f1 f2 of
    CoEndsEq Refl Refl -> case coUnique a1 a2 of
        CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCFunDom v11 v12 d1) (RCFunDom v21 v22 d2) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> case funViewUnique v11 v21 of
        FunViewEq Refl _ -> case funViewUnique v12 v22 of
            FunViewEq Refl _ -> CoEndsEq Refl Refl
rcoUnique (RCFunInst v11 v12 d1 _) (RCFunInst v21 v22 d2 _) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> case funViewUnique v11 v21 of
        FunViewEq _ Refl -> case funViewUnique v12 v22 of
            FunViewEq _ Refl -> CoEndsEq Refl Refl
rcoUnique (RCDom d1) (RCDom d2) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCCod d1) (RCCod d2) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCInst d1 _) (RCInst d2 _) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCInstK d1 _) (RCInstK d2 _) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCInstArr d1 _) (RCInstArr d2 _) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCPiDom d1) (RCPiDom d2) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCInstR d1 _) (RCInstR d2 _) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCCoInst d1 _) (RCCoInst d2 _) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCCoInstR d1 _) (RCCoInstR d2 _) = case rcoUnique d1 d2 of
    CoEndsEq Refl Refl -> CoEndsEq Refl Refl
rcoUnique (RCField d1 eq11 eq12 ld1 lc1 _ _ _ e11 e12) (RCField d2 eq21 eq22 ld2 lc2 _ _ _ e21 e22) =
    case rcoUnique d1 d2 of
        CoEndsEq Refl Refl -> case eq11 of
            Refl -> case eq21 of
                Refl -> case eq12 of
                    Refl -> case eq22 of
                        Refl -> case lookupUnique ld1 ld2 of
                            Refl -> case lookupUnique lc1 lc2 of
                                Refl -> case e11 of
                                    Refl -> case e21 of
                                        Refl -> case e12 of
                                            Refl -> case e22 of
                                                Refl -> CoEndsEq Refl Refl

-- | Determinacy for role-tagged representational coercion argument lists.
rcoArgsUnique :: RCoArgs sig g rargs rs1 l1 r1 -> RCoArgs sig g rargs rs2 l2 r2 -> CoArgsEndsEq l1 r1 l2 r2
rcoArgsUnique RCoArgsNil RCoArgsNil = CoArgsEndsEq Refl Refl
rcoArgsUnique (RCoArgsNom c1 cs1) (RCoArgsNom c2 cs2) = case coUnique c1 c2 of
    CoEndsEq Refl Refl -> case rcoArgsUnique cs1 cs2 of
        CoArgsEndsEq Refl Refl -> CoArgsEndsEq Refl Refl
rcoArgsUnique (RCoArgsRep r1 rs1) (RCoArgsRep r2 rs2) = case rcoUnique r1 r2 of
    CoEndsEq Refl Refl -> case rcoArgsUnique rs1 rs2 of
        CoArgsEndsEq Refl Refl -> CoArgsEndsEq Refl Refl
rcoArgsUnique (RCoArgsPhant ps1) (RCoArgsPhant ps2) = case rcoArgsUnique ps1 ps2 of
    CoArgsEndsEq Refl Refl -> CoArgsEndsEq Refl Refl
