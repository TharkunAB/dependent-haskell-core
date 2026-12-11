{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Call-by-name reduction of the second kernel, with values, endpoint
uniqueness, target recovery, and determinism in arbitrary contexts.

The mutually recursive GADTs ('Step', 'Value', 'CastRValue',
'PrimFieldReduction', 'PackedWitness') live in "DHCore.Dep.Typing" and are
re-exported here. See Note [Reduction with expressions in types].
-}
module DHCore.Dep.Step (
    SameKindTag (..),
    sameKindTagDec (..),
    shiftSameKindTag (..),
    substSameKindTag (..),
    PackedWitness (..),
    witnessOfPack (..),
    pushedParts (..),
    Value (..),
    LamValue (..),
    DelayValue (..),
    FunSubMult (..),
    funSubMultAtom (..),
    CastRValue (..),
    PrimFieldReduction (..),
    slotsPushTy (..),
    conPushTy (..),
    kpushParams (..),
    kpushCoNom (..),
    kpushCoRep (..),
    kpushNextEq (..),
    kpushXs (..),
    kpushKos (..),
    kpushEs (..),
    pushXsR (..),
    pushKosR (..),
    pushEsR (..),
    pushXsOrdR (..),
    pushKosOrdR (..),
    pushEsOrdR (..),
    applyEvidence (..),
    applySlots (..),
    applyOrd (..),
    Step (..),
    Star (..),
    StepsTo,
    Eq2 (..),
    funViewUnique (..),
    funViewMultUnique (..),
    kcoUnique (..),
    coUnique (..),
    coArgsUnique (..),
    rcoUnique (..),
    rcoArgsUnique (..),
    subMultUnique (..),
    sizeOrdUnique (..),
    sizeSubUnique (..),
    valueNoStep (..),
    stepUnique (..),
    fieldTarget (..),
    stepTarget (..),
) where

import DHCore.Dep.Context (coEnds, isConSpineVal, lookupEntryUnique, rcoEnds)
import DHCore.Dep.Ends
import DHCore.Dep.Fresh (neqIrrefl)
import DHCore.Dep.Prim.IntAdd (addMachineInt (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Retained (FunView (..))
import DHCore.Dep.Sig
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Reduction with expressions in types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The reduction is call by name, as in Pico (Eisenberg's thesis, section
5.7, Figure 5.7). A beta step, a @let@ and a @fix@ substitute the argument
with 'termRepl': its 'reflect' at type positions, because any variable of
an index datatype type can occur in a type.

The step judgment @Step sig g e e'@ is indexed by the typing context @g@,
matching Pico. Every rule that inspects the target of a cast ('SPush',
'SCastCon', 'SPushRCon', 'CRVNew', 'CRVCast', 'SPushRTApp', 'SPushRTAppK',
'SPushRTAppArr', 'SLitCaseCast', 'FieldDropsCast') carries a coercion
typing premise ('CoHas' or 'RCoHas') in @g@, and package-cast push steps
carry 'SameKindTag'. Endpoint uniqueness ('coUnique', 'rcoUnique') holds
unconditionally in every context @g@, so determinism ('stepUnique'),
value-step disjointness ('valueNoStep'), and preservation ('preserveOpen',
Theorem C.46) all hold in every context without a coercion-free assumption.

A cast does not step to its body in general, because a coercion that
contains 'CoStep' relates two different types. The nominal cast steps are:

  * 'SCastCong': the body steps;
  * 'SCastLam': the body is a lambda value. The nominal cast downgrades to
    a representational cast via 'RCoSub', which is a value ('CRVLam') and
    reuses the representational lambda-push rules on elimination;
  * 'SCastPack': the payload of a package is a value. The nominal cast
    becomes a representational cast on the whole package;
  * 'SCastCon': the body is a constructor and the coercion target is a
    spine headed by 'TCast', 'TFam', or 'THidden' ('IsCastSpine'). The
    nominal cast downgrades to a representational cast via 'RCoSub'
    ('CRVCast');
  * 'SCastNomR': the body is a representational-cast value. The nominal
    cast collapses into the representational cast via 'RCoSub';
  * 'SPush': the body is a constructor and the coercion target is a
    datatype spine ('IsConSpine'). The cast moves into the fields,
    dependent existentials, and equation coercions via Pico's
    @build_kpush_co@ ('kpushParams', 'kpushXs', 'kpushKos', 'kpushEs'), as
    in the rule @S_KPush@ of Pico (section 5.9). See Note [The push into a
    GADT constructor].

Representational casts ('ECastR') keep a value on lambdas ('CRVLam'), on
constructors whose target type is a different type constructor (a newtype,
'CRVNew'), on constructors whose target type is an opaque cast/family spine
('CRVCast'), and on packages whose payload is a value ('CRVPack').
Nested representational casts compose ('SCastRTrans'), a cast of a
constructor targeting the same datatype pushes into its slots
('SPushRCon'), and elimination of a cast lambda pushes the cast through
the application ('SPushRApp', 'SPushRAppR', 'SPushRTApp', 'SPushRTAppK',
'SPushRTAppArr', 'SPushRCoApp', 'SPushRCoAppR').

A match on a cast scrutinee steps the scrutinee first, so the push rule
also covers @S_KPush@ for matches. A retained match keeps the index of its
alternatives and extends its coercion with 'CoStep' when its scrutinee
steps ('SCaseRScrut'); see Note [Retained matches] in "DHCore.Dep.Typing".
-}

{- Note [Repeated fields at an observed witness]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An ordinary case demands one occurrence of the package. At a package
value its actual witness can instantiate all the case alternatives.
A cast package supplies its witness at the target binder kind.

EObservedField retains the original package as the starting expression
for each captured payload. Its typing derivation records a trace from
the current occurrence to the known terminal package. Every step
advances that occurrence alone. At a value, determinism identifies
the terminal package and its witness. The field can then be released
at the instantiated schema. See DHCore.Dep.Trace.
-}

{- Note [The push into a GADT constructor]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A nominal cast @co : TCon d ts ~ TCon d ts'@ of a constructor @ECon d j ts
(slotOrder slots) xs kos es@ moves into the constructor using Pico's
@build_kpush_co@ and @cast_kpush_arg@ (Eisenberg's thesis, section 5.9,
Figure 5.14). 'conPushTy' builds the closed telescope type of constructor
@j@ over universal parameters @ks@ and slots @slots@, seeded as
@CoRefl (substParams [] (conPushTy ks slots))@ so shifts and substitutions
preserve it unconditionally. 'kpushParams' instantiates each universal
parameter @i@ with @CoNth i co@. Then 'kpushXs', 'kpushKos', and 'kpushEs'
walk @slots@ left to right, projecting domain coercions ('CoKindDom',
'KCoAllDom', 'CoCoArrL', 'CoCoArrR', 'CoDom', 'CoPiDom') and advancing the coercion with
'CoInst', 'CoInstR', 'CoCoInst', 'CoCod', 'CoGRefl', and 'CoGReflFun'.

A representational cast @rco : TCon d ts ~R TCon d ts'@ pushes through
'pushXsOrdR', 'pushKosOrdR', and 'pushEsOrdR': dependent existentials and
equation coercions use nominal 'CoFieldR' (sound because existential kinds
and equation slots demand 'RNom') and fields use representational 'ECastR'
with 'RCoField'.
-}

-- | Pair of propositional equalities.
type Eq2 :: a -> a -> b -> b -> Type
data Eq2 x y u v where
    Eq2 :: x :~: y -> u :~: v -> Eq2 x y u v

-- | A function-type view determines the domain and body uniquely.
funViewUnique :: FunView t tm1 mp1 a1 b1 -> FunView t tm2 mp2 a2 b2 -> Eq2 a1 a2 b1 b2
funViewUnique OrdinaryFun OrdinaryFun = Eq2 Refl Refl
funViewUnique RetainedFun RetainedFun = Eq2 Refl Refl

-- | A function-type view determines the multiplicity uniquely.
funViewMultUnique :: FunView t tm1 mp1 a1 b1 -> FunView t tm2 mp2 a2 b2 -> mp1 :~: mp2
funViewMultUnique OrdinaryFun OrdinaryFun = Refl
funViewMultUnique RetainedFun RetainedFun = Refl

-- | Kind coercion endpoints are unique in every context @g@.
kcoUnique :: KCoHas sig g kco k1 k2 -> KCoHas sig g kco j1 j2 -> Eq2 k1 j1 k2 j2
kcoUnique (KCRefl _) (KCRefl _) = Eq2 Refl Refl
kcoUnique (KCSym d1) (KCSym d2) = case kcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
kcoUnique (KCTrans a1 b1) (KCTrans a2 b2) = case kcoUnique a1 a2 of
    Eq2 Refl _ -> case kcoUnique b1 b2 of
        Eq2 _ Refl -> Eq2 Refl Refl
kcoUnique (KCTy _ _ d1) (KCTy _ _ d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
kcoUnique (KCFun _ m1 _ _ k1 _ _ _ _ _ _ b1) (KCFun _ m2 _ _ k2 _ _ _ _ _ _ b2) = case coUnique m1 m2 of
    Eq2 Refl Refl -> case kcoUnique k1 k2 of
        Eq2 Refl Refl -> case kcoUnique b1 b2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
kcoUnique (KCCoFun _ _ _ _ _ _ _ _ e1a e2a ka _) (KCCoFun _ _ _ _ _ _ _ _ e1b e2b kb _) = case coUnique e1a e1b of
    Eq2 Refl Refl -> case coUnique e2a e2b of
        Eq2 Refl Refl -> case kcoUnique ka kb of
            Eq2 Refl Refl -> Eq2 Refl Refl
kcoUnique (KCAllDom d1) (KCAllDom d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl

-- | Nominal coercion endpoints are unique in every context @g@.
coUnique :: CoHas sig g co t1 t2 -> CoHas sig g co u1 u2 -> Eq2 t1 u1 t2 u2
coUnique (CRefl _) (CRefl _) = Eq2 Refl Refl
coUnique (CSym d1) (CSym d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CTrans a1 b1) (CTrans a2 b2) = case coUnique a1 a2 of
    Eq2 Refl _ -> case coUnique b1 b2 of
        Eq2 _ Refl -> Eq2 Refl Refl
coUnique (CVar l1) (CVar l2) = case lookupEntryUnique l1 l2 of
    Refl -> Eq2 Refl Refl
coUnique (CFamily lf1 li1 _ _) (CFamily lf2 li2 _ _) = case lookupUnique lf1 lf2 of
    Refl -> case lookupUnique li1 li2 of
        Refl -> Eq2 Refl Refl
coUnique (CFamilyCong _ ds1 _ _) (CFamilyCong _ ds2 _ _) = case coArgsUnique ds1 ds2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CCon ds1 _ _) (CCon ds2 _ _) = case coArgsUnique ds1 ds2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CApp f1 a1 _ _) (CApp f2 a2 _ _) = case coUnique f1 f2 of
    Eq2 Refl Refl -> case coUnique a1 a2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CCApp f1 _ _) (CCApp f2 _ _) = case coUnique f1 f2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CAppL _ _ d1) (CAppL _ _ d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CAppR _ _ d1) (CAppR _ _ d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CPro ds1 _ _) (CPro ds2 _ _) = case coArgsUnique ds1 ds2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CStep _ _ _) (CStep _ _ _) = Eq2 Refl Refl
coUnique (CNthCon d1 e11 e12 l11 l12) (CNthCon d2 e21 e22 l21 l22) = case coUnique d1 d2 of
    Eq2 Refl Refl -> case e11 of
        Refl -> case e21 of
            Refl -> case e12 of
                Refl -> case e22 of
                    Refl -> case lookupUnique l11 l21 of
                        Refl -> case lookupUnique l12 l22 of
                            Refl -> Eq2 Refl Refl
coUnique (CNthCon d1 e11 _ _ _) (CNthPro d2 _ _) = case coUnique d1 d2 of
    Eq2 Refl _ -> case e11 of {}
coUnique (CNthPro d1 _ _) (CNthCon d2 e21 _ _ _) = case coUnique d1 d2 of
    Eq2 Refl _ -> case e21 of {}
coUnique (CNthPro d1 l11 l12) (CNthPro d2 l21 l22) = case coUnique d1 d2 of
    Eq2 Refl Refl -> case lookupUnique l11 l21 of
        Refl -> case lookupUnique l12 l22 of
            Refl -> Eq2 Refl Refl
coUnique (CCaseR i1 r1 s1 ks1 _ _) (CCaseR i2 r2 s2 ks2 _ _) =
    case coUnique i1 i2 of
        Eq2 Refl Refl -> case coUnique r1 r2 of
            Eq2 Refl Refl -> case coUnique s1 s2 of
                Eq2 Refl Refl -> case coArgsUnique ks1 ks2 of
                    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CCase r1 s1 ks1 _ _) (CCase r2 s2 ks2 _ _) =
    case coUnique r1 r2 of
        Eq2 Refl Refl -> case coUnique s1 s2 of
            Eq2 Refl Refl -> case coArgsUnique ks1 ks2 of
                Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CCall ds1 _ _) (CCall ds2 _ _) = case coArgsUnique ds1 ds2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CMultMul a1 b1) (CMultMul a2 b2) = case coUnique a1 a2 of
    Eq2 Refl Refl -> case coUnique b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSelMult v11 v12 d1) (CSelMult v21 v22 d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> case funViewMultUnique v11 v21 of
        Refl -> case funViewMultUnique v12 v22 of
            Refl -> Eq2 Refl Refl
coUnique (CSelMultR v11 v12 d1) (CSelMultR v21 v22 d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> case funViewMultUnique v11 v21 of
        Refl -> case funViewMultUnique v12 v22 of
            Refl -> Eq2 Refl Refl
coUnique (CArr _ p1 a1 b1) (CArr _ p2 a2 b2) = case coUnique p1 p2 of
    Eq2 Refl Refl -> case coUnique a1 a2 of
        Eq2 Refl Refl -> case coUnique b1 b2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CAll _ _ d1) (CAll _ _ d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CAllD _ m1 _ _ k1 _ _ _ _ b1) (CAllD _ m2 _ _ k2 _ _ _ _ b2) = case coUnique m1 m2 of
    Eq2 Refl Refl -> case kcoUnique k1 k2 of
        Eq2 Refl Refl -> case coUnique b1 b2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CExists d1 _ _) (CExists d2 _ _) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CPi _ _ _ _ _ d1) (CPi _ _ _ _ _ d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CPiD _ p1 _ _ a1 _ _ _ _ b1) (CPiD _ p2 _ _ a2 _ _ _ _ b2) = case coUnique p1 p2 of
    Eq2 Refl Refl -> case coUnique a1 a2 of
        Eq2 Refl Refl -> case coUnique b1 b2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CCoArr _ _ _ _ _ _ d1a d2a dba _) (CCoArr _ _ _ _ _ _ d1b d2b dbb _) = case coUnique d1a d1b of
    Eq2 Refl Refl -> case coUnique d2a d2b of
        Eq2 Refl Refl -> case coUnique dba dbb of
            Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CPiDom d1) (CPiDom d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CDom v11 v12 d1) (CDom v21 v22 d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> case funViewUnique v11 v21 of
        Eq2 Refl _ -> case funViewUnique v12 v22 of
            Eq2 Refl _ -> Eq2 Refl Refl
coUnique (CCod d1) (CCod d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CInst d1 a1 _ _) (CInst d2 a2 _ _) = case coUnique d1 d2 of
    Eq2 Refl Refl -> case coUnique a1 a2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CInstR d1 a1 _ _) (CInstR d2 a2 _ _) = case coUnique d1 d2 of
    Eq2 Refl Refl -> case coUnique a1 a2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CCoInst d1 _ _) (CCoInst d2 _ _) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CGReflFun _) (CGReflFun _) = Eq2 Refl Refl
coUnique (CGRefl _ _ _) (CGRefl _ _ _) = Eq2 Refl Refl
coUnique (CFieldR d1 e11 e12 ld1 lj1 _ _ _ i11 i12) (CFieldR d2 e21 e22 ld2 lj2 _ _ _ i21 i22) =
    case rcoUnique d1 d2 of
        Eq2 Refl Refl -> case e11 of
            Refl -> case e21 of
                Refl -> case e12 of
                    Refl -> case e22 of
                        Refl -> case lookupAlgUnique ld1 ld2 of
                            AlgEq Refl Refl -> case lookupUnique lj1 lj2 of
                                Refl -> case i11 of
                                    Refl -> case i21 of
                                        Refl -> case i12 of
                                            Refl -> case i22 of
                                                Refl -> Eq2 Refl Refl
coUnique (CCoArrL d1) (CCoArrL d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CCoArrR d1) (CCoArrR d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CKindDom d1) (CKindDom d2) = case kcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CLam _ da1 _ _ db1 _ _ _ _) (CLam _ da2 _ _ db2 _ _ _ _) = case coUnique da1 da2 of
    Eq2 Refl Refl -> case coUnique db1 db2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CLamR _ _ da1 _ _ db1 _ _ _ _) (CLamR _ _ da2 _ _ db2 _ _ _ _) = case coUnique da1 da2 of
    Eq2 Refl Refl -> case coUnique db1 db2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CTLam _ dk1 _ _ db1 _ _ _ _) (CTLam _ dk2 _ _ db2 _ _ _ _) = case kcoUnique dk1 dk2 of
    Eq2 Refl Refl -> case coUnique db1 db2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CCoLam _ _ _ _ d1a d2a dba _ _ _ _ _) (CCoLam _ _ _ _ d1b d2b dbb _ _ _ _ _) = case coUnique d1a d1b of
    Eq2 Refl Refl -> case coUnique d2a d2b of
        Eq2 Refl Refl -> case coUnique dba dbb of
            Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CFix da1 _ _ db1 _ _) (CFix da2 _ _ db2 _ _) = case coUnique da1 da2 of
    Eq2 Refl Refl -> case coUnique db1 db2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CLet _ da1 _ _ de1 _ _ db1 _ _ _ _ _ _) (CLet _ da2 _ _ de2 _ _ db2 _ _ _ _ _ _) = case coUnique da1 da2 of
    Eq2 Refl Refl -> case coUnique de1 de2 of
        Eq2 Refl Refl -> case coUnique db1 db2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CAbsurd d1 _ _ _ _ _ _) (CAbsurd d2 _ _ _ _ _ _) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSizeUp d1) (CSizeUp d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSizeUpDom d1) (CSizeUpDom d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSizeMax a1 b1) (CSizeMax a2 b2) = case coUnique a1 a2 of
    Eq2 Refl Refl -> case coUnique b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSizeFin d1) (CSizeFin d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSizeFinDom d1) (CSizeFinDom d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSizeLt a1 b1) (CSizeLt a2 b2) = case coUnique a1 a2 of
    Eq2 Refl Refl -> case coUnique b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSizeLe a1 b1) (CSizeLe a2 b2) = case coUnique a1 a2 of
    Eq2 Refl Refl -> case coUnique b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSizeOrdLtL d1) (CSizeOrdLtL d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSizeOrdLtL d1) (CSizeOrdLeL d2) = case coUnique d1 d2 of Eq2 eq _ -> case eq of {}
coUnique (CSizeOrdLeL d1) (CSizeOrdLtL d2) = case coUnique d1 d2 of Eq2 eq _ -> case eq of {}
coUnique (CSizeOrdLeL d1) (CSizeOrdLeL d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSizeOrdLtR d1) (CSizeOrdLtR d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSizeOrdLtR d1) (CSizeOrdLeR d2) = case coUnique d1 d2 of Eq2 eq _ -> case eq of {}
coUnique (CSizeOrdLeR d1) (CSizeOrdLtR d2) = case coUnique d1 d2 of Eq2 eq _ -> case eq of {}
coUnique (CSizeOrdLeR d1) (CSizeOrdLeR d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSizeSub a1 b1) (CSizeSub a2 b2) = case coUnique a1 a2 of
    Eq2 Refl Refl -> case coUnique b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSizeSubL d1) (CSizeSubL d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSizeSubR d1) (CSizeSubR d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CDelayed a1 b1) (CDelayed a2 b2) = case coUnique a1 a2 of
    Eq2 Refl Refl -> case coUnique b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CDelayedSize d1) (CDelayedSize d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CDelayedFn d1) (CDelayedFn d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSizeArr a1 b1) (CSizeArr a2 b2) = case coUnique a1 a2 of
    Eq2 Refl Refl -> case coUnique b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSizeArrDom d1) (CSizeArrDom d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
coUnique (CSizeArrCod d1) (CSizeArrCod d2) = case coUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl

-- | Nominal coercion argument list endpoints are unique in every context @g@.
coArgsUnique :: CoArgs sig g kos ts1 us1 -> CoArgs sig g kos ts2 us2 -> Eq2 ts1 ts2 us1 us2
coArgsUnique CoArgsNil CoArgsNil = Eq2 Refl Refl
coArgsUnique (CoArgsCons c1 r1) (CoArgsCons c2 r2) = case coUnique c1 c2 of
    Eq2 Refl Refl -> case coArgsUnique r1 r2 of
        Eq2 Refl Refl -> Eq2 Refl Refl

-- | Representational coercion endpoints are unique in every context @g@.
rcoUnique :: RCoHas sig g rco t1 t2 -> RCoHas sig g rco u1 u2 -> Eq2 t1 u1 t2 u2
rcoUnique (RCRefl _) (RCRefl _) = Eq2 Refl Refl
rcoUnique (RCVar l1) (RCVar l2) = case lookupEntryUnique l1 l2 of
    Refl -> Eq2 Refl Refl
rcoUnique (RCCoArrRR d1) (RCCoArrRR d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCCoArrLR d1) (RCCoArrLR d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCSym d1) (RCSym d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCTrans a1 b1) (RCTrans a2 b2) = case rcoUnique a1 a2 of
    Eq2 Refl _ -> case rcoUnique b1 b2 of
        Eq2 _ Refl -> Eq2 Refl Refl
rcoUnique (RCSub d1) (RCSub d2) = coUnique d1 d2
rcoUnique (RCNew l1 _) (RCNew l2 _) = case lookupUnique l1 l2 of
    Refl -> Eq2 Refl Refl
rcoUnique (RCArr _ p1 a1 b1) (RCArr _ p2 a2 b2) = case coUnique p1 p2 of
    Eq2 Refl Refl -> case rcoUnique a1 a2 of
        Eq2 Refl Refl -> case rcoUnique b1 b2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCAll _ _ d1) (RCAll _ _ d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCAllD _ m1 _ _ k1 _ _ _ _ b1) (RCAllD _ m2 _ _ k2 _ _ _ _ b2) = case coUnique m1 m2 of
    Eq2 Refl Refl -> case kcoUnique k1 k2 of
        Eq2 Refl Refl -> case rcoUnique b1 b2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCExists d1 _ _) (RCExists d2 _ _) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique RCReplay{} RCReplay{} = Eq2 Refl Refl
rcoUnique RCPackKind{} RCPackKind{} = Eq2 Refl Refl
rcoUnique RCPackKind{} RCPackField{} = Eq2 Refl Refl
rcoUnique RCPackField{} RCPackKind{} = Eq2 Refl Refl
rcoUnique RCPackField{} RCPackField{} = Eq2 Refl Refl
rcoUnique (RCPi _ _ _ _ _ d1) (RCPi _ _ _ _ _ d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCPiD _ p1 _ _ a1 _ _ _ _ b1) (RCPiD _ p2 _ _ a2 _ _ _ _ b2) = case coUnique p1 p2 of
    Eq2 Refl Refl -> case coUnique a1 a2 of
        Eq2 Refl Refl -> case rcoUnique b1 b2 of
            Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCCon _ _ ds1 _ _) (RCCon _ _ ds2 _ _) = case rcoArgsUnique ds1 ds2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCApp f1 a1 _ _) (RCApp f2 a2 _ _) = case rcoUnique f1 f2 of
    Eq2 Refl Refl -> case coUnique a1 a2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCFunDom v11 v12 d1) (RCFunDom v21 v22 d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> case funViewUnique v11 v21 of
        Eq2 Refl _ -> case funViewUnique v12 v22 of
            Eq2 Refl _ -> Eq2 Refl Refl
rcoUnique (RCFunInst v11 v12 d1 _) (RCFunInst v21 v22 d2 _) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> case funViewUnique v11 v21 of
        Eq2 _ Refl -> case funViewUnique v12 v22 of
            Eq2 _ Refl -> Eq2 Refl Refl
rcoUnique (RCDom d1) (RCDom d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCSoloField _ _ d1) (RCSoloField _ _ d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCCod d1) (RCCod d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCInst d1 _) (RCInst d2 _) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCInstK d1 _) (RCInstK d2 _) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCInstArr _ d1 _) (RCInstArr _ d2 _) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCPiDom d1) (RCPiDom d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCInstR d1 _) (RCInstR d2 _) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCCoInst d1 _) (RCCoInst d2 _) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCCoInstR d1 _) (RCCoInstR d2 _) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCField d1 e11 e12 ld1 lj1 _ _ _ i11 i12) (RCField d2 e21 e22 ld2 lj2 _ _ _ i21 i22) =
    case rcoUnique d1 d2 of
        Eq2 Refl Refl -> case e11 of
            Refl -> case e21 of
                Refl -> case e12 of
                    Refl -> case e22 of
                        Refl -> case lookupAlgUnique ld1 ld2 of
                            AlgEq Refl Refl -> case lookupUnique lj1 lj2 of
                                Refl -> case i11 of
                                    Refl -> case i21 of
                                        Refl -> case i12 of
                                            Refl -> case i22 of
                                                Refl -> Eq2 Refl Refl
rcoUnique (RCSizeArr a1 b1) (RCSizeArr a2 b2) = case coUnique a1 a2 of
    Eq2 Refl Refl -> case rcoUnique b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoUnique (RCSizeArrCod d1) (RCSizeArrCod d2) = case rcoUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl

-- | Representational coercion argument list endpoints are unique in every context @g@.
rcoArgsUnique :: RCoArgs sig g rargs rs1 ts1 us1 -> RCoArgs sig g rargs rs2 ts2 us2 -> Eq2 ts1 ts2 us1 us2
rcoArgsUnique RCoArgsNil RCoArgsNil = Eq2 Refl Refl
rcoArgsUnique (RCoArgsNom c1 r1) (RCoArgsNom c2 r2) = case coUnique c1 c2 of
    Eq2 Refl Refl -> case rcoArgsUnique r1 r2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoArgsUnique (RCoArgsRep c1 r1) (RCoArgsRep c2 r2) = case rcoUnique c1 c2 of
    Eq2 Refl Refl -> case rcoArgsUnique r1 r2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
rcoArgsUnique (RCoArgsPhant r1) (RCoArgsPhant r2) = case rcoArgsUnique r1 r2 of
    Eq2 Refl Refl -> Eq2 Refl Refl

-- | Directed sub-multiplicity coercion endpoints are unique in every context @g@.
subMultUnique :: SubMultHas sig g sc t1 t2 -> SubMultHas sig g sc u1 u2 -> Eq2 t1 u1 t2 u2
subMultUnique SMRefl SMRefl = Eq2 Refl Refl
subMultUnique (SMOne _ _ _ _) (SMOne _ _ _ _) = Eq2 Refl Refl
subMultUnique (SMArr _ _ _ _ _ _ a1 b1) (SMArr _ _ _ _ _ _ a2 b2) = case subMultUnique a1 a2 of
    Eq2 Refl Refl -> case subMultUnique b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
subMultUnique (SMAll _ _ _ _ d1) (SMAll _ _ _ _ d2) = case subMultUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
subMultUnique (SMPi _ _ _ _ _ _ d1) (SMPi _ _ _ _ _ _ d2) = case subMultUnique d1 d2 of
    Eq2 Refl Refl -> Eq2 Refl Refl
subMultUnique (SMTrans a1 b1) (SMTrans a2 b2) = case subMultUnique a1 a2 of
    Eq2 Refl _ -> case subMultUnique b1 b2 of
        Eq2 _ Refl -> Eq2 Refl Refl

-- | Size-ordering evidence predicates are unique in every context @g@.
sizeOrdUnique :: SizeOrdHas sig g ev p1 -> SizeOrdHas sig g ev p2 -> p1 :~: p2
sizeOrdUnique (SO_Var l1) (SO_Var l2) = case lookupEntryUnique l1 l2 of Refl -> Refl
sizeOrdUnique (SO_CastLt d1 a1 b1 _ _) (SO_CastLt d2 a2 b2 _ _) = case sizeOrdUnique d1 d2 of
    Refl -> case coUnique a1 a2 of
        Eq2 _ Refl -> case coUnique b1 b2 of
            Eq2 _ Refl -> Refl
sizeOrdUnique (SO_CastLt d1 _ _ _ _) (SO_CastLe d2 _ _ _ _) = case sizeOrdUnique d1 d2 of {}
sizeOrdUnique (SO_CastLe d1 _ _ _ _) (SO_CastLt d2 _ _ _ _) = case sizeOrdUnique d1 d2 of {}
sizeOrdUnique (SO_CastLe d1 a1 b1 _ _) (SO_CastLe d2 a2 b2 _ _) = case sizeOrdUnique d1 d2 of
    Refl -> case coUnique a1 a2 of
        Eq2 _ Refl -> case coUnique b1 b2 of
            Eq2 _ Refl -> Refl
sizeOrdUnique (SO_ReflLe _) (SO_ReflLe _) = Refl
sizeOrdUnique (SO_ZeroLe _) (SO_ZeroLe _) = Refl
sizeOrdUnique (SO_UpLt _) (SO_UpLt _) = Refl
sizeOrdUnique (SO_TransLe a1 b1) (SO_TransLe a2 b2) = case sizeOrdUnique a1 a2 of
    Refl -> case sizeOrdUnique b1 b2 of Refl -> Refl
sizeOrdUnique (SO_TransLt a1 b1) (SO_TransLt a2 b2) = case sizeOrdUnique a1 a2 of
    Refl -> case sizeOrdUnique b1 b2 of Refl -> Refl
sizeOrdUnique (SO_TransLtLe a1 b1) (SO_TransLtLe a2 b2) = case sizeOrdUnique a1 a2 of
    Refl -> case sizeOrdUnique b1 b2 of Refl -> Refl
sizeOrdUnique (SO_TransLeLt a1 b1) (SO_TransLeLt a2 b2) = case sizeOrdUnique a1 a2 of
    Refl -> case sizeOrdUnique b1 b2 of Refl -> Refl
sizeOrdUnique (SO_LtToLe d1) (SO_LtToLe d2) = case sizeOrdUnique d1 d2 of Refl -> Refl
sizeOrdUnique (SO_UpMonoLe d1) (SO_UpMonoLe d2) = case sizeOrdUnique d1 d2 of Refl -> Refl
sizeOrdUnique (SO_UpMonoLt d1) (SO_UpMonoLt d2) = case sizeOrdUnique d1 d2 of Refl -> Refl
sizeOrdUnique (SO_LtUp d1) (SO_LtUp d2) = case sizeOrdUnique d1 d2 of Refl -> Refl
sizeOrdUnique (SO_UpLe d1) (SO_UpLe d2) = case sizeOrdUnique d1 d2 of Refl -> Refl
sizeOrdUnique (SO_MaxL _ _) (SO_MaxL _ _) = Refl
sizeOrdUnique (SO_MaxR _ _) (SO_MaxR _ _) = Refl
sizeOrdUnique (SO_MaxLubLe a1 b1) (SO_MaxLubLe a2 b2) = case sizeOrdUnique a1 a2 of
    Refl -> case sizeOrdUnique b1 b2 of Refl -> Refl
sizeOrdUnique (SO_MaxLubLt a1 b1) (SO_MaxLubLt a2 b2) = case sizeOrdUnique a1 a2 of
    Refl -> case sizeOrdUnique b1 b2 of Refl -> Refl
sizeOrdUnique (SO_FinInf _) (SO_FinInf _) = Refl
sizeOrdUnique (SO_LeInf _) (SO_LeInf _) = Refl
sizeOrdUnique (SO_ExtZeroLe _) (SO_ExtZeroLe _) = Refl
sizeOrdUnique (SO_FinMonoLe d1) (SO_FinMonoLe d2) = case sizeOrdUnique d1 d2 of Refl -> Refl
sizeOrdUnique (SO_FinUnpackLe d1) (SO_FinUnpackLe d2) = case sizeOrdUnique d1 d2 of Refl -> Refl
sizeOrdUnique (SO_FinLt d1) (SO_FinLt d2) = case sizeOrdUnique d1 d2 of Refl -> Refl
sizeOrdUnique (SO_FinUnpackLt d1) (SO_FinUnpackLt d2) = case sizeOrdUnique d1 d2 of Refl -> Refl
sizeOrdUnique (SO_ExtLtToLe d1) (SO_ExtLtToLe d2) = case sizeOrdUnique d1 d2 of Refl -> Refl
sizeOrdUnique (SO_ExtUpLe d1) (SO_ExtUpLe d2) = case sizeOrdUnique d1 d2 of Refl -> Refl
sizeOrdUnique (SO_ExtLtToUpLe d1) (SO_ExtLtToUpLe d2) = case sizeOrdUnique d1 d2 of Refl -> Refl
sizeOrdUnique (SO_ExtMaxLubLe a1 b1) (SO_ExtMaxLubLe a2 b2) = case sizeOrdUnique a1 a2 of
    Refl -> case sizeOrdUnique b1 b2 of Refl -> Refl

-- | Size-subtyping evidence endpoints are unique in every context @g@.
sizeSubUnique :: SizeSubHas sig g sc a1 b1 -> SizeSubHas sig g sc a2 b2 -> Eq2 a1 a2 b1 b2
sizeSubUnique (SSubVarEv l1) (SSubVarEv l2) = case lookupEntryUnique l1 l2 of Refl -> Eq2 Refl Refl
sizeSubUnique (SSubCast _ c1 _ _ _) (SSubCast _ c2 _ _ _) = case coUnique c1 c2 of
    Eq2 _ Refl -> Eq2 Refl Refl
sizeSubUnique (SSubRefl _) (SSubRefl _) = Eq2 Refl Refl
sizeSubUnique (SSubTrans a1 b1) (SSubTrans a2 b2) = case sizeSubUnique a1 a2 of
    Eq2 Refl _ -> case sizeSubUnique b1 b2 of
        Eq2 _ Refl -> Eq2 Refl Refl
sizeSubUnique (SSubFun _ _ _ _ _ _ a1 b1) (SSubFun _ _ _ _ _ _ a2 b2) = case sizeSubUnique a1 a2 of
    Eq2 Refl Refl -> case sizeSubUnique b1 b2 of
        Eq2 Refl Refl -> Eq2 Refl Refl
sizeSubUnique SSubDelay{} SSubDelay{} = Eq2 Refl Refl

-- | A value does not step in any context @g@.
valueNoStep :: Value sig g e -> Step sig g e e' -> a
valueNoStep VMatch s = case s of {}
valueNoStep VMultOne s = case s of {}
valueNoStep VMultMany s = case s of {}
valueNoStep VMultMul s = case s of {}
valueNoStep VSize0 s = case s of {}
valueNoStep VSizeUp s = case s of {}
valueNoStep VSizeMax s = case s of {}
valueNoStep VSizeFin s = case s of {}
valueNoStep VSizeInfty s = case s of {}
valueNoStep VLam s = case s of {}
valueNoStep VLamR s = case s of {}
valueNoStep VTLam s = case s of {}
valueNoStep VCoLam s = case s of {}
valueNoStep VCoLamR s = case s of {}
valueNoStep VSizeOrdLam s = case s of {}
valueNoStep VSizeSubLam s = case s of {}
valueNoStep VDelay s = case s of {}
valueNoStep (VCoerceSize eq _) SCoerceSizeRefl = case eq of {}
valueNoStep (VCoerceSize eq _) SCoerceSizeTrans = case eq of {}
valueNoStep (VCoerceSize eq _) SCoerceSizeCast = case eq of {}
valueNoStep (VCoerceSize _ vv) (SCoerceSizeCong _ s) = valueNoStep vv s
valueNoStep (VCon ready) (SConField s) = readyNoFieldStep literalNoReduction ready s
valueNoStep VSolo s = case s of {}
valueNoStep VLit s = case s of {}
valueNoStep (VPack vp) (SPackCong s) = valueNoStep vp s
valueNoStep (VSubMult eq _) SSubMultRefl = case eq of {}
valueNoStep (VSubMult eq _) SSubMultTrans = case eq of {}
valueNoStep (VSubMult _ vv) (SSubMultCong _ s) = valueNoStep vv s
valueNoStep (VCastR CRVMatch) (SCastRCong _ s) = case s of {}
valueNoStep (VCastR CRVMultOne) (SCastRCong _ s) = case s of {}
valueNoStep (VCastR CRVMultMany) (SCastRCong _ s) = case s of {}
valueNoStep (VCastR CRVMultMul) (SCastRCong _ s) = case s of {}
valueNoStep (VCastR CRVSize0) (SCastRCong _ s) = case s of {}
valueNoStep (VCastR CRVSizeUp) (SCastRCong _ s) = case s of {}
valueNoStep (VCastR CRVSizeMax) (SCastRCong _ s) = case s of {}
valueNoStep (VCastR CRVSizeFin) (SCastRCong _ s) = case s of {}
valueNoStep (VCastR CRVSizeInfty) (SCastRCong _ s) = case s of {}
valueNoStep (VCastR CRVSolo) (SCastRCong _ s) = case s of {}
valueNoStep (VCastR CRVLit) (SCastRCong _ s) = case s of {}
valueNoStep (VCastR (CRVPack vp)) (SCastRCong _ (SPackCong s)) = valueNoStep vp s
valueNoStep (VCastR (CRVSubMult eq vv)) (SCastRCong _ s) = valueNoStep (VSubMult eq vv) s
valueNoStep (VCastR CRVDelay) (SCastRCong _ s) = case s of {}
valueNoStep (VCastR (CRVCoerceSize eq vv)) (SCastRCong _ s) = valueNoStep (VCoerceSize eq vv) s
valueNoStep (VCastR (CRVLam lv)) (SCastRCong _ s) = lamNoStep lv s
valueNoStep (VCastR (CRVLam lv)) SCastRNom = case lv of {}
valueNoStep (VCastR (CRVLam lv)) SCastRTrans = case lv of {}
valueNoStep (VCastR (CRVLam lv)) (SPushRCon _ _ _) = case lv of {}
valueNoStep (VCastR (CRVNew ready _ _ _)) (SCastRCong _ s) = valueNoStep (VCon ready) s
valueNoStep (VCastR (CRVNew _ neq d1 eq1)) (SPushRCon _ d2 eq2) = case rcoUnique d1 d2 of
    Eq2 _ Refl -> case eq1 of
        Refl -> case eq2 of
            Refl -> neqIrrefl neq
valueNoStep (VCastR (CRVCast ready _ _)) (SCastRCong _ s) = valueNoStep (VCon ready) s
valueNoStep (VCastR (CRVCast _ d1 eq1)) (SPushRCon _ d2 eq2) = case rcoUnique d1 d2 of
    Eq2 _ Refl -> case eq1 of
        Refl -> case eq2 of {}

-- | A stored literal does not take a field step.
literalNoReduction :: PrimFieldReduction sig g (ELit l) e -> a
literalNoReduction (FieldReduces s) = case s of {}

-- | An observed cast is already a value in the ordinary term semantics.
fieldReductionUnique :: PrimFieldReduction sig g e a -> PrimFieldReduction sig g e b -> a :~: b
fieldReductionUnique (FieldReduces s) (FieldReduces t) = stepUnique s t
fieldReductionUnique (FieldReduces s) (FieldDropsCast _) = valueNoStep (VCastR CRVLit) s
fieldReductionUnique (FieldDropsCast _) (FieldReduces s) = valueNoStep (VCastR CRVLit) s
fieldReductionUnique (FieldDropsCast _) (FieldDropsCast _) = Refl

-- | A lambda value does not step.
lamNoStep :: LamValue e -> Step sig g e e' -> a
lamNoStep LVLam s = case s of {}
lamNoStep LVLamR s = case s of {}
lamNoStep LVTLam s = case s of {}
lamNoStep LVCoLam s = case s of {}
lamNoStep LVCoLamR s = case s of {}
lamNoStep LVSizeOrdLam s = case s of {}
lamNoStep LVSizeSubLam s = case s of {}

-- | A delayed value inside a representational cast does not step.
castRDelayNoStep :: DelayValue sig g v -> Step sig g (ECastR v rco) e' -> a
castRDelayNoStep DVDelay s = valueNoStep (VCastR CRVDelay) s
castRDelayNoStep (DVCoerceDelay v) s = valueNoStep (VCastR (CRVCoerceSize Refl v)) s

-- | The step relation is deterministic in every context @g@.
stepUnique :: Step sig g e e1 -> Step sig g e e2 -> e1 :~: e2
stepUnique (SConField s) (SConField t) = case fieldStepUnique literalNoReduction fieldReductionUnique s t of Refl -> Refl
stepUnique SBeta SBeta = Refl
stepUnique SBeta (SAppL s) = valueNoStep VLam s
stepUnique (SAppL s) SBeta = valueNoStep VLam s
stepUnique SBetaR SBetaR = Refl
stepUnique SBetaR (SAppL s) = valueNoStep VLamR s
stepUnique (SAppL s) SBetaR = valueNoStep VLamR s
stepUnique SPushRApp SPushRApp = Refl
stepUnique SPushRApp (SAppL s) = valueNoStep (VCastR (CRVLam LVLam)) s
stepUnique (SAppL s) SPushRApp = valueNoStep (VCastR (CRVLam LVLam)) s
stepUnique SPushRAppR SPushRAppR = Refl
stepUnique SPushRAppR (SAppL s) = valueNoStep (VCastR (CRVLam LVLamR)) s
stepUnique (SAppL s) SPushRAppR = valueNoStep (VCastR (CRVLam LVLamR)) s
stepUnique (SPushRAppSM _ _) (SPushRAppSM _ _) = Refl
stepUnique (SPushRAppSM fsm vv) (SAppL s) = valueNoStep (VCastR (CRVSubMult (funSubMultAtom fsm) vv)) s
stepUnique (SAppL s) (SPushRAppSM fsm vv) = valueNoStep (VCastR (CRVSubMult (funSubMultAtom fsm) vv)) s
stepUnique (SPushRAppCS _) (SPushRAppCS _) = Refl
stepUnique (SPushRAppCS vv) (SAppL s) = valueNoStep (VCastR (CRVCoerceSize Refl vv)) s
stepUnique (SAppL s) (SPushRAppCS vv) = valueNoStep (VCastR (CRVCoerceSize Refl vv)) s
stepUnique (SCoerceSizeAppFun _) (SCoerceSizeAppFun _) = Refl
stepUnique (SCoerceSizeAppFun vv) (SAppL s) = valueNoStep (VCoerceSize Refl vv) s
stepUnique (SAppL s) (SCoerceSizeAppFun vv) = valueNoStep (VCoerceSize Refl vv) s
stepUnique (SSubMultAppOne _) (SSubMultAppOne _) = Refl
stepUnique (SSubMultAppOne vv) (SAppL s) = valueNoStep (VSubMult Refl vv) s
stepUnique (SAppL s) (SSubMultAppOne vv) = valueNoStep (VSubMult Refl vv) s
stepUnique (SSubMultAppArr _) (SSubMultAppArr _) = Refl
stepUnique (SSubMultAppArr vv) (SAppL s) = valueNoStep (VSubMult Refl vv) s
stepUnique (SAppL s) (SSubMultAppArr vv) = valueNoStep (VSubMult Refl vv) s
stepUnique (SSubMultAppPi _) (SSubMultAppPi _) = Refl
stepUnique (SSubMultAppPi vv) (SAppL s) = valueNoStep (VSubMult Refl vv) s
stepUnique (SAppL s) (SSubMultAppPi vv) = valueNoStep (VSubMult Refl vv) s
stepUnique (SAppL s) (SAppL t) = case stepUnique s t of
    Refl -> Refl
stepUnique STBeta STBeta = Refl
stepUnique STBeta (STAppL s) = valueNoStep VTLam s
stepUnique (STAppL s) STBeta = valueNoStep VTLam s
stepUnique (SSubMultTApp _) (SSubMultTApp _) = Refl
stepUnique (SSubMultTApp vv) (STAppL s) = valueNoStep (VSubMult Refl vv) s
stepUnique (STAppL s) (SSubMultTApp vv) = valueNoStep (VSubMult Refl vv) s
stepUnique (SPushRTApp _) (SPushRTApp _) = Refl
stepUnique (SPushRTApp _) (SPushRTAppArr shk _) = case shk of {}
stepUnique (SPushRTApp _) (STAppL s) = valueNoStep (VCastR (CRVLam LVTLam)) s
stepUnique (STAppL s) (SPushRTApp _) = valueNoStep (VCastR (CRVLam LVTLam)) s
stepUnique (SPushRTAppK _) (SPushRTAppK _) = Refl
stepUnique (SPushRTAppK _) (SPushRTAppArr shk _) = case shk of {}
stepUnique (SPushRTAppK _) (STAppL s) = valueNoStep (VCastR (CRVLam LVTLam)) s
stepUnique (STAppL s) (SPushRTAppK _) = valueNoStep (VCastR (CRVLam LVTLam)) s
stepUnique (SPushRTAppArr shk _) (SPushRTApp _) = case shk of {}
stepUnique (SPushRTAppArr shk _) (SPushRTAppK _) = case shk of {}
stepUnique (SPushRTAppArr _ _) (SPushRTAppArr _ _) = Refl
stepUnique (SPushRTAppArr _ _) (STAppL s) = valueNoStep (VCastR (CRVLam LVTLam)) s
stepUnique (STAppL s) (SPushRTAppArr _ _) = valueNoStep (VCastR (CRVLam LVTLam)) s
stepUnique (SPushRTAppSM _ _) (SPushRTAppSM _ _) = Refl
stepUnique (SPushRTAppSM _ _) (SPushRTAppArrSM _ shk _) = case shk of {}
stepUnique (SPushRTAppSM vv _) (STAppL s) = valueNoStep (VCastR (CRVSubMult Refl vv)) s
stepUnique (STAppL s) (SPushRTAppSM vv _) = valueNoStep (VCastR (CRVSubMult Refl vv)) s
stepUnique (SPushRTAppKSM _ _) (SPushRTAppKSM _ _) = Refl
stepUnique (SPushRTAppKSM _ _) (SPushRTAppArrSM _ shk _) = case shk of {}
stepUnique (SPushRTAppKSM vv _) (STAppL s) = valueNoStep (VCastR (CRVSubMult Refl vv)) s
stepUnique (STAppL s) (SPushRTAppKSM vv _) = valueNoStep (VCastR (CRVSubMult Refl vv)) s
stepUnique (SPushRTAppArrSM _ shk _) (SPushRTAppSM _ _) = case shk of {}
stepUnique (SPushRTAppArrSM _ shk _) (SPushRTAppKSM _ _) = case shk of {}
stepUnique (SPushRTAppArrSM _ _ _) (SPushRTAppArrSM _ _ _) = Refl
stepUnique (SPushRTAppArrSM vv _ _) (STAppL s) = valueNoStep (VCastR (CRVSubMult Refl vv)) s
stepUnique (STAppL s) (SPushRTAppArrSM vv _ _) = valueNoStep (VCastR (CRVSubMult Refl vv)) s
stepUnique (STAppL s) (STAppL t) = case stepUnique s t of
    Refl -> Refl
stepUnique SCoBeta SCoBeta = Refl
stepUnique SCoBetaR SCoBetaR = Refl
stepUnique SCoBeta (SCoAppL s) = valueNoStep VCoLam s
stepUnique SCoBetaR (SCoAppLR s) = valueNoStep VCoLamR s
stepUnique (SCoAppL s) SCoBeta = valueNoStep VCoLam s
stepUnique (SCoAppLR s) SCoBetaR = valueNoStep VCoLamR s
stepUnique SPushRCoApp SPushRCoApp = Refl
stepUnique SPushRCoAppR SPushRCoAppR = Refl
stepUnique SPushRCoApp (SCoAppL s) = valueNoStep (VCastR (CRVLam LVCoLam)) s
stepUnique SPushRCoAppR (SCoAppLR s) = valueNoStep (VCastR (CRVLam LVCoLamR)) s
stepUnique (SCoAppL s) SPushRCoApp = valueNoStep (VCastR (CRVLam LVCoLam)) s
stepUnique (SCoAppLR s) SPushRCoAppR = valueNoStep (VCastR (CRVLam LVCoLamR)) s
stepUnique (SCoAppL s) (SCoAppL t) = case stepUnique s t of
    Refl -> Refl
stepUnique (SCoAppLR s) (SCoAppLR t) = case stepUnique s t of
    Refl -> Refl
stepUnique (SUnpack _) (SUnpack _) = Refl
stepUnique (SSuspendScrut s) (SSuspendScrut t) = case stepUnique s t of Refl -> Refl
stepUnique (SSuspendPack _ _) (SSuspendPack _ _) = Refl
stepUnique (SSuspendCast _ _ _) (SSuspendCast _ _ _) = Refl
stepUnique (SSuspendScrut s) (SSuspendPack _ v) = valueNoStep (VPack v) s
stepUnique (SSuspendPack _ v) (SSuspendScrut s) = valueNoStep (VPack v) s
stepUnique (SSuspendScrut s) (SSuspendCast _ v _) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SSuspendCast _ v _) (SSuspendScrut s) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SObservedScrut s) (SObservedScrut t) = case stepUnique s t of Refl -> Refl
stepUnique (SObservedFieldScrut s) (SObservedFieldScrut t) = case stepUnique s t of Refl -> Refl
stepUnique (SNestedScrut s) (SNestedScrut t) = case stepUnique s t of Refl -> Refl
stepUnique (SOpenCaseScrut s) (SOpenCaseScrut t) = case stepUnique s t of Refl -> Refl
stepUnique (SObservedPack _) (SObservedPack _) = Refl
stepUnique (SObservedFieldPack _) (SObservedFieldPack _) = Refl
stepUnique (SNestedPack _) (SNestedPack _) = Refl
stepUnique (SOpenCasePack _) (SOpenCasePack _) = Refl
stepUnique (SObservedCast _ _) (SObservedCast _ _) = Refl
stepUnique (SObservedFieldCast _ _) (SObservedFieldCast _ _) = Refl
stepUnique (SNestedCast _ _) (SNestedCast _ _) = Refl
stepUnique (SOpenCaseCast _ _) (SOpenCaseCast _ _) = Refl
stepUnique (SObservedScrut s) (SObservedPack v) = valueNoStep (VPack v) s
stepUnique (SObservedFieldScrut s) (SObservedFieldPack v) = valueNoStep (VPack v) s
stepUnique (SNestedScrut s) (SNestedPack v) = valueNoStep (VPack v) s
stepUnique (SOpenCaseScrut s) (SOpenCasePack v) = valueNoStep (VPack v) s
stepUnique (SObservedPack v) (SObservedScrut s) = valueNoStep (VPack v) s
stepUnique (SObservedFieldPack v) (SObservedFieldScrut s) = valueNoStep (VPack v) s
stepUnique (SNestedPack v) (SNestedScrut s) = valueNoStep (VPack v) s
stepUnique (SOpenCasePack v) (SOpenCaseScrut s) = valueNoStep (VPack v) s
stepUnique (SObservedScrut s) (SObservedCast v _) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SObservedFieldScrut s) (SObservedFieldCast v _) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SNestedScrut s) (SNestedCast v _) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SOpenCaseScrut s) (SOpenCaseCast v _) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SObservedCast v _) (SObservedScrut s) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SObservedFieldCast v _) (SObservedFieldScrut s) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SNestedCast v _) (SNestedScrut s) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SOpenCaseCast v _) (SOpenCaseScrut s) = valueNoStep (VCastR (CRVPack v)) s
stepUnique SUnpackPack SUnpackPack = Refl
stepUnique (SPackCong s) (SPackCong t) = case stepUnique s t of
    Refl -> Refl
stepUnique SSubMultRefl SSubMultRefl = Refl
stepUnique SSubMultRefl (SSubMultCong eq _) = case eq of {}
stepUnique (SSubMultCong eq _) SSubMultRefl = case eq of {}
stepUnique SSubMultTrans SSubMultTrans = Refl
stepUnique SSubMultTrans (SSubMultCong eq _) = case eq of {}
stepUnique (SSubMultCong eq _) SSubMultTrans = case eq of {}
stepUnique (SSubMultCong _ s) (SSubMultCong _ t) = case stepUnique s t of
    Refl -> Refl
stepUnique SCastMatch SCastMatch = Refl
stepUnique SCastMatch (SCastCong _ s) = case s of {}
stepUnique (SCastCong _ s) SCastMatch = case s of {}
stepUnique SCastMatch (SCastLam l) = case l of {}
stepUnique (SCastLam l) SCastMatch = case l of {}
stepUnique SCastMultOne SCastMultOne = Refl
stepUnique SCastMultOne (SCastCong _ s) = case s of {}
stepUnique (SCastCong _ s) SCastMultOne = case s of {}
stepUnique SCastMultOne (SCastLam l) = case l of {}
stepUnique (SCastLam l) SCastMultOne = case l of {}
stepUnique SCastMultMany SCastMultMany = Refl
stepUnique SCastMultMany (SCastCong _ s) = case s of {}
stepUnique (SCastCong _ s) SCastMultMany = case s of {}
stepUnique SCastMultMany (SCastLam l) = case l of {}
stepUnique (SCastLam l) SCastMultMany = case l of {}
stepUnique SCastMultMul SCastMultMul = Refl
stepUnique SCastMultMul (SCastCong _ s) = case s of {}
stepUnique (SCastCong _ s) SCastMultMul = case s of {}
stepUnique SCastMultMul (SCastLam l) = case l of {}
stepUnique (SCastLam l) SCastMultMul = case l of {}
stepUnique SCastSize0 SCastSize0 = Refl
stepUnique SCastSize0 (SCastCong _ s) = case s of {}
stepUnique (SCastCong _ s) SCastSize0 = case s of {}
stepUnique SCastSize0 (SCastLam l) = case l of {}
stepUnique (SCastLam l) SCastSize0 = case l of {}
stepUnique SCastSizeUp SCastSizeUp = Refl
stepUnique SCastSizeUp (SCastCong _ s) = case s of {}
stepUnique (SCastCong _ s) SCastSizeUp = case s of {}
stepUnique SCastSizeUp (SCastLam l) = case l of {}
stepUnique (SCastLam l) SCastSizeUp = case l of {}
stepUnique SCastSizeMax SCastSizeMax = Refl
stepUnique SCastSizeMax (SCastCong _ s) = case s of {}
stepUnique (SCastCong _ s) SCastSizeMax = case s of {}
stepUnique SCastSizeMax (SCastLam l) = case l of {}
stepUnique (SCastLam l) SCastSizeMax = case l of {}
stepUnique SCastSizeFin SCastSizeFin = Refl
stepUnique SCastSizeFin (SCastCong _ s) = case s of {}
stepUnique (SCastCong _ s) SCastSizeFin = case s of {}
stepUnique SCastSizeFin (SCastLam l) = case l of {}
stepUnique (SCastLam l) SCastSizeFin = case l of {}
stepUnique SCastSizeInfty SCastSizeInfty = Refl
stepUnique SCastSizeInfty (SCastCong _ s) = case s of {}
stepUnique (SCastCong _ s) SCastSizeInfty = case s of {}
stepUnique SCastSizeInfty (SCastLam l) = case l of {}
stepUnique (SCastLam l) SCastSizeInfty = case l of {}
stepUnique SCastLit SCastLit = Refl
stepUnique SCastSolo SCastSolo = Refl
stepUnique SCastLit (SCastCong _ s) = case s of {}
stepUnique SCastSolo (SCastCong _ s) = case s of {}
stepUnique (SCastCong _ s) SCastLit = case s of {}
stepUnique (SCastCong _ s) SCastSolo = case s of {}
stepUnique SCastLit (SCastLam l) = case l of {}
stepUnique SCastSolo (SCastLam l) = case l of {}
stepUnique (SCastLam l) SCastLit = case l of {}
stepUnique (SCastLam l) SCastSolo = case l of {}
stepUnique (SCastPack _) (SCastPack _) = Refl
stepUnique (SCastPack vp) (SCastCong _ s) = valueNoStep (VPack vp) s
stepUnique (SCastCong _ s) (SCastPack vp) = valueNoStep (VPack vp) s
stepUnique (SCastPack _) (SCastLam lv) = case lv of {}
stepUnique (SCastLam lv) (SCastPack _) = case lv of {}
stepUnique (SCastSubMult _ _) (SCastSubMult _ _) = Refl
stepUnique (SCastSubMult eq vv) (SCastCong _ s) = valueNoStep (VSubMult eq vv) s
stepUnique (SCastCong _ s) (SCastSubMult eq vv) = valueNoStep (VSubMult eq vv) s
stepUnique (SCastSubMult _ _) (SCastLam lv) = case lv of {}
stepUnique (SCastLam lv) (SCastSubMult _ _) = case lv of {}
stepUnique SCastDelay SCastDelay = Refl
stepUnique SCastDelay (SCastCong _ s) = case s of {}
stepUnique (SCastCong _ s) SCastDelay = case s of {}
stepUnique SCastDelay (SCastLam lv) = case lv of {}
stepUnique (SCastLam lv) SCastDelay = case lv of {}
stepUnique (SCastCoerceSize _ _) (SCastCoerceSize _ _) = Refl
stepUnique (SCastCoerceSize eq vv) (SCastCong _ s) = valueNoStep (VCoerceSize eq vv) s
stepUnique (SCastCong _ s) (SCastCoerceSize eq vv) = valueNoStep (VCoerceSize eq vv) s
stepUnique (SCastCoerceSize _ _) (SCastLam lv) = case lv of {}
stepUnique (SCastLam lv) (SCastCoerceSize _ _) = case lv of {}
stepUnique (SCastCong _ s) (SCastCong _ t) = case stepUnique s t of
    Refl -> Refl
stepUnique (SCastCong _ s) (SCastLam v) = lamNoStep v s
stepUnique (SCastLam v) (SCastCong _ s) = lamNoStep v s
stepUnique (SCastCong _ s) (SCastCon ready _ _) = valueNoStep (VCon ready) s
stepUnique (SCastCon ready _ _) (SCastCong _ s) = valueNoStep (VCon ready) s
stepUnique (SCastCong eq _) SCastTrans = case eq of {}
stepUnique SCastTrans (SCastCong eq _) = case eq of {}
stepUnique (SCastCong eq _) SCastNomR = case eq of {}
stepUnique SCastNomR (SCastCong eq _) = case eq of {}
stepUnique (SCastCong _ s) (SPush _ _ ready _ _) = valueNoStep (VCon ready) s
stepUnique (SPush _ _ ready _ _) (SCastCong _ s) = valueNoStep (VCon ready) s
stepUnique (SCastLam _) (SCastLam _) = Refl
stepUnique (SCastLam v) (SCastCon _ _ _) = case v of {}
stepUnique (SCastCon _ _ _) (SCastLam v) = case v of {}
stepUnique (SCastLam v) SCastTrans = case v of {}
stepUnique SCastTrans (SCastLam v) = case v of {}
stepUnique (SCastLam v) SCastNomR = case v of {}
stepUnique SCastNomR (SCastLam v) = case v of {}
stepUnique (SCastLam v) (SPush _ _ _ _ _) = case v of {}
stepUnique (SPush _ _ _ _ _) (SCastLam v) = case v of {}
stepUnique (SCastCon _ _ _) (SCastCon _ _ _) = Refl
stepUnique (SCastCon _ d1 eq1) (SPush _ _ _ d2 eq2) = case coUnique d1 d2 of
    Eq2 _ Refl -> case eq1 of
        Refl -> case eq2 of {}
stepUnique (SPush _ _ _ d1 eq1) (SCastCon _ d2 eq2) = case coUnique d1 d2 of
    Eq2 _ Refl -> case eq1 of
        Refl -> case eq2 of {}
stepUnique SCastTrans SCastTrans = Refl
stepUnique SCastNomR SCastNomR = Refl
stepUnique (SPush ld1 lc1 _ d1 eq1) (SPush ld2 lc2 _ d2 eq2) = case lookupAlgUnique ld1 ld2 of
    AlgEq Refl Refl -> case lookupUnique lc1 lc2 of
        Refl -> case coUnique d1 d2 of
            Eq2 _ Refl -> case eq1 of
                Refl -> case eq2 of
                    Refl -> Refl
stepUnique (SCastRCong _ s) (SCastRCong _ t) = case stepUnique s t of
    Refl -> Refl
stepUnique (SCastRCong eq _) SCastRNom = case eq of {}
stepUnique SCastRNom (SCastRCong eq _) = case eq of {}
stepUnique (SCastRCong eq _) SCastRTrans = case eq of {}
stepUnique SCastRTrans (SCastRCong eq _) = case eq of {}
stepUnique (SCastRCong _ s) (SPushRCon ready _ _) = valueNoStep (VCon ready) s
stepUnique (SPushRCon ready _ _) (SCastRCong _ s) = valueNoStep (VCon ready) s
stepUnique SCastRNom SCastRNom = Refl
stepUnique SCastRTrans SCastRTrans = Refl
stepUnique (SPushRCon _ d1 eq1) (SPushRCon _ d2 eq2) = case rcoUnique d1 d2 of
    Eq2 _ Refl -> case eq1 of
        Refl -> case eq2 of
            Refl -> Refl
stepUnique SCaseMatchM SCaseMatchM = Refl
stepUnique SCaseMatchM (SCaseMatchScrut s) = valueNoStep VMatch s
stepUnique (SCaseMatchScrut s) SCaseMatchM = valueNoStep VMatch s
stepUnique SCaseMatchU SCaseMatchU = Refl
stepUnique SCaseMatchU (SCaseMatchScrut s) = valueNoStep VMatch s
stepUnique (SCaseMatchScrut s) SCaseMatchU = valueNoStep VMatch s
stepUnique SCaseMatchCastM SCaseMatchCastM = Refl
stepUnique SCaseMatchCastM (SCaseMatchScrut s) = valueNoStep (VCastR CRVMatch) s
stepUnique (SCaseMatchScrut s) SCaseMatchCastM = valueNoStep (VCastR CRVMatch) s
stepUnique SCaseMatchCastU SCaseMatchCastU = Refl
stepUnique SCaseMatchCastU (SCaseMatchScrut s) = valueNoStep (VCastR CRVMatch) s
stepUnique (SCaseMatchScrut s) SCaseMatchCastU = valueNoStep (VCastR CRVMatch) s
stepUnique (SCaseMatchScrut s) (SCaseMatchScrut t) = case stepUnique s t of Refl -> Refl
stepUnique (SCaseSoloScrut s) (SCaseSoloScrut t) = case stepUnique s t of Refl -> Refl
stepUnique (SCaseSoloScrut s) SCaseSolo = valueNoStep VSolo s
stepUnique SCaseSolo (SCaseSoloScrut t) = valueNoStep VSolo t
stepUnique SCaseSolo SCaseSolo = Refl
stepUnique (SCaseSoloScrut s) (SCaseSoloCast _) = valueNoStep (VCastR CRVSolo) s
stepUnique (SCaseSoloCast _) (SCaseSoloScrut t) = valueNoStep (VCastR CRVSolo) t
stepUnique (SCaseSoloCast _) (SCaseSoloCast _) = Refl
stepUnique (SIntAddLeft s) (SIntAddLeft t) = case fieldReductionUnique s t of Refl -> Refl
stepUnique (SIntAddRight s) (SIntAddRight t) = case fieldReductionUnique s t of Refl -> Refl
stepUnique (SIntAddLeft s) (SIntAddRight _) = literalNoReduction s
stepUnique (SIntAddRight _) (SIntAddLeft s) = literalNoReduction s
stepUnique (SIntAddLeft s) SIntAddValues = literalNoReduction s
stepUnique SIntAddValues (SIntAddLeft s) = literalNoReduction s
stepUnique (SIntAddRight s) SIntAddValues = literalNoReduction s
stepUnique SIntAddValues (SIntAddRight s) = literalNoReduction s
stepUnique SIntAddValues SIntAddValues = Refl
stepUnique SLitCase SLitCase = Refl
stepUnique (SLitCaseCast _) (SLitCaseCast _) = Refl
stepUnique SLitCase (SCaseLitScrut s) = valueNoStep VLit s
stepUnique (SCaseLitScrut s) SLitCase = valueNoStep VLit s
stepUnique (SLitCaseCast _) (SCaseLitScrut s) = valueNoStep (VCastR CRVLit) s
stepUnique (SCaseLitScrut s) (SLitCaseCast _) = valueNoStep (VCastR CRVLit) s
stepUnique (SCaseLitScrut s) (SCaseLitScrut t) = case stepUnique s t of Refl -> Refl
stepUnique (SCase _ l) (SCase _ m) = case lookupUnique l m of
    Refl -> Refl
stepUnique (SCase ready _) (SCaseScrut s) = valueNoStep (VCon ready) s
stepUnique (SCaseScrut s) (SCase ready _) = valueNoStep (VCon ready) s
stepUnique (SCaseScrut s) (SCaseScrut t) = case stepUnique s t of
    Refl -> Refl
stepUnique (SCaseR _ l) (SCaseR _ m) = case lookupUnique l m of
    Refl -> Refl
stepUnique (SCaseR ready _) (SCaseRScrut s) = valueNoStep (VCon ready) s
stepUnique (SCaseRScrut s) (SCaseR ready _) = valueNoStep (VCon ready) s
stepUnique (SCaseRScrut s) (SCaseRScrut t) = case stepUnique s t of
    Refl -> Refl
stepUnique SLet SLet = Refl
stepUnique SFix SFix = Refl
stepUnique SSizeOrdBeta SSizeOrdBeta = Refl
stepUnique SSizeOrdBeta (SSizeOrdAppL s) = valueNoStep VSizeOrdLam s
stepUnique (SSizeOrdAppL s) SSizeOrdBeta = valueNoStep VSizeOrdLam s
stepUnique (SPushRSizeOrdAppLt _) (SPushRSizeOrdAppLt _) = Refl
stepUnique (SPushRSizeOrdAppLt _) (SSizeOrdAppL s) = valueNoStep (VCastR (CRVLam LVSizeOrdLam)) s
stepUnique (SSizeOrdAppL s) (SPushRSizeOrdAppLt _) = valueNoStep (VCastR (CRVLam LVSizeOrdLam)) s
stepUnique (SPushRSizeOrdAppLe _) (SPushRSizeOrdAppLe _) = Refl
stepUnique (SPushRSizeOrdAppLe _) (SSizeOrdAppL s) = valueNoStep (VCastR (CRVLam LVSizeOrdLam)) s
stepUnique (SSizeOrdAppL s) (SPushRSizeOrdAppLe _) = valueNoStep (VCastR (CRVLam LVSizeOrdLam)) s
stepUnique (SSizeOrdAppL s) (SSizeOrdAppL t) = case stepUnique s t of Refl -> Refl
stepUnique SSizeSubBeta SSizeSubBeta = Refl
stepUnique SSizeSubBeta (SSizeSubAppL s) = valueNoStep VSizeSubLam s
stepUnique (SSizeSubAppL s) SSizeSubBeta = valueNoStep VSizeSubLam s
stepUnique (SPushRSizeSubApp _) (SPushRSizeSubApp _) = Refl
stepUnique (SPushRSizeSubApp _) (SSizeSubAppL s) = valueNoStep (VCastR (CRVLam LVSizeSubLam)) s
stepUnique (SSizeSubAppL s) (SPushRSizeSubApp _) = valueNoStep (VCastR (CRVLam LVSizeSubLam)) s
stepUnique (SSizeSubAppL s) (SSizeSubAppL t) = case stepUnique s t of Refl -> Refl
stepUnique SForceBeta SForceBeta = Refl
stepUnique SForceBeta (SForceCong s) = valueNoStep VDelay s
stepUnique (SForceCong s) SForceBeta = valueNoStep VDelay s
stepUnique (SForceSubDelay _) (SForceSubDelay _) = Refl
stepUnique (SForceSubDelay vv) (SForceCong s) = valueNoStep (VCoerceSize Refl vv) s
stepUnique (SForceCong s) (SForceSubDelay vv) = valueNoStep (VCoerceSize Refl vv) s
stepUnique (SPushRForce _ _) (SPushRForce _ _) = Refl
stepUnique (SPushRForce dv _) (SForceCong s) = castRDelayNoStep dv s
stepUnique (SForceCong s) (SPushRForce dv _) = castRDelayNoStep dv s
stepUnique (SForceCong s) (SForceCong t) = case stepUnique s t of Refl -> Refl
stepUnique SCoerceSizeRefl SCoerceSizeRefl = Refl
stepUnique SCoerceSizeRefl (SCoerceSizeCong eq _) = case eq of {}
stepUnique (SCoerceSizeCong eq _) SCoerceSizeRefl = case eq of {}
stepUnique SCoerceSizeTrans SCoerceSizeTrans = Refl
stepUnique SCoerceSizeTrans (SCoerceSizeCong eq _) = case eq of {}
stepUnique (SCoerceSizeCong eq _) SCoerceSizeTrans = case eq of {}
stepUnique SCoerceSizeCast SCoerceSizeCast = Refl
stepUnique SCoerceSizeCast (SCoerceSizeCong eq _) = case eq of {}
stepUnique (SCoerceSizeCong eq _) SCoerceSizeCast = case eq of {}
stepUnique (SCoerceSizeCong _ s) (SCoerceSizeCong _ t) = case stepUnique s t of Refl -> Refl

-- | Recover the target of an ordinary primitive observation.
primitiveTarget :: foreach (sig :: Sig) (g :: List Entry) (e :: Expr) -> PrimFieldReduction sig g e e' -> Is e'
primitiveTarget sig g e (FieldReduces s) = stepTarget sig g e s
primitiveTarget _ _ (ECastR (ELit l) _) (FieldDropsCast _) = Is (ELit l)

-- | Recover the retained target expression list of a single strict-field step.
fieldTarget :: foreach (sig :: Sig) (g :: List Entry) (es :: List Expr) -> FieldStep ELit (PrimFieldReduction sig g) ord es fs -> Is fs
fieldTarget sig g (e : es) (FieldHere (FieldReduces s)) = case stepTarget sig g e s of Is v -> Is (v : es)
fieldTarget _ _ (ECastR (ELit l) _ : es) (FieldHere (FieldDropsCast _)) = Is (ELit l : es)
fieldTarget sig g (e : es) (FieldPastPrim s) = case fieldTarget sig g es s of Is fs -> Is (e : fs)
fieldTarget sig g (e : es) (FieldPastLazy _ s) = case fieldTarget sig g es s of Is fs -> Is (e : fs)
fieldTarget sig g es (FieldPastErased _ s) = fieldTarget sig g es s

-- | Recover the target of an ordinary term reduction in context @g@.
stepTarget :: forall e'. foreach (sig :: Sig) (g :: List Entry) (e :: Expr) -> Step sig g e e' -> Is e'
stepTarget sig g e st = case st of
    SConField s -> case e of
        ECon d i ts ord xs kos es -> case fieldTarget sig g es s of Is fs -> Is (ECon d i ts ord xs kos fs)
    SBeta -> case e of EApp (ELam _ _ _ b) arg -> Is (substE Zero (termRepl arg) b)
    SBetaR -> case e of EApp (ELamR _ _ _ _ b) arg -> Is (substE Zero (termRepl arg) b)
    STBeta -> case e of ETApp (ETLam _ _ b) t -> Is (substE Zero (typeRepl t) b)
    SCoBeta -> case e of ECoApp (ECoLam _ _ b) co -> Is (substE Zero (coerRepl co) b)
    SCoBetaR -> case e of ECoAppR (ECoLamR _ _ b) co -> Is (substE Zero (repRepl co) b)
    SAppL st' -> case e of
        EApp f arg -> case stepTarget sig g f st' of
            Is f' -> Is (EApp f' arg)
    STAppL st' -> case e of
        ETApp e0 t -> case stepTarget sig g e0 st' of
            Is e' -> Is (ETApp e' t)
    SCoAppL st' -> case e of
        ECoApp f co -> case stepTarget sig g f st' of
            Is f' -> Is (ECoApp f' co)
    SCoAppLR st' -> case e of
        ECoAppR f co -> case stepTarget sig g f st' of
            Is f' -> Is (ECoAppR f' co)
    SCastCong _ st' -> case e of
        ECast e0 co -> case stepTarget sig g e0 st' of
            Is e' -> Is (ECast e' co)
    SCastLam _ -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastMatch -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastMultOne -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastMultMany -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastMultMul -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastSize0 -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastSizeUp -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastSizeMax -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastSizeFin -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastSizeInfty -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastLit -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastSolo -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastPack _ -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastSubMult _ _ -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastDelay -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SCastCoerceSize _ _ -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SUnpack _ -> case e of EUnpack _ schema p _ body -> Is (openPackBody (THidden p) (EPrivateField schema p p) body)
    SSuspendScrut s -> case e of EPrivateField schema orig cur -> case stepTarget sig g cur s of Is q -> Is (EPrivateField schema orig q)
    SSuspendPack _ _ -> case e of EPrivateField (TExists _ _ b) orig cur@(EPack _ w field) -> Is (ECastR field (RCoReplay (instTy b w) (instTy b (THidden orig)) orig cur))
    SSuspendCast _ _ _ -> case e of
        EPrivateField (TExists _ k b) orig cur@(ECastR (EPack (TExists f k1 b1) w field) gamma) -> case pushedParts f k1 b1 k b w field gamma of
            Is2 w2 e2 -> Is (ECastR e2 (RCoReplay (instTy b w2) (instTy b (THidden orig)) orig cur))
    SObservedScrut s -> case e of EObservedCase schema orig cur r arms -> case stepTarget sig g cur s of Is q -> Is (EObservedCase schema orig q r arms)
    SObservedFieldScrut s -> case e of EObservedField schema cur end -> case stepTarget sig g cur s of Is q -> Is (EObservedField schema q end)
    SObservedPack _ -> case e of EObservedCase schema orig cur@(EPack _ w field) r arms -> Is (ECase TMultMany field r (openPackArms w (EObservedField schema orig cur) arms))
    SObservedFieldPack _ -> case e of EObservedField _ (EPack _ _ field) _ -> Is field
    SObservedCast _ _ -> case e of EObservedCase schema@(TExists _ k2 b2) orig cur@(ECastR (EPack (TExists f k1 b1) w field) co) r arms -> case pushedParts f k1 b1 k2 b2 w field co of Is2 w2 e2 -> Is (ECase TMultMany e2 r (openPackArms w2 (EObservedField schema orig cur) arms))
    SObservedFieldCast _ _ -> case e of EObservedField (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w field) co) _ -> case pushedParts f k1 b1 k2 b2 w field co of Is2 _ e2 -> Is e2
    SNestedScrut s -> case e of EUnpackNested t p r arms -> case stepTarget sig g p s of Is q -> Is (EUnpackNested t q r arms)
    SNestedPack _ -> case e of EUnpackNested (TExists _ _ inner) (EPack _ w p) r arms -> Is (EUnpackCase (instTy inner w) p r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms))
    SNestedCast _ _ -> case e of EUnpackNested (TExists _ k2 inner) (ECastR (EPack (TExists f k1 b1) w p) co) r arms -> case pushedParts f k1 b1 k2 inner w p co of Is2 w2 e2 -> Is (EUnpackCase (instTy inner w2) e2 r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w2)) arms))
    SOpenCaseScrut s -> case e of EUnpackCase t p r arms -> case stepTarget sig g p s of Is p' -> Is (EUnpackCase t p' r arms)
    SOpenCasePack _ -> case e of EUnpackCase _ (EPack _ w p) r arms -> Is (ECase TMultMany p r (substEs Zero (typeRepl w) arms))
    SOpenCaseCast _ _ -> case e of EUnpackCase (TExists _ k2 b2) (ECastR (EPack (TExists f k1 b1) w p) co) r arms -> case pushedParts f k1 b1 k2 b2 w p co of Is2 w2 e2 -> Is (ECase TMultMany e2 r (substEs Zero (typeRepl w2) arms))
    SUnpackPack -> case e of EUnpackPack _ _ w payload body -> Is (openPackBody w payload body)
    SPackCong st' -> case e of
        EPack schema w payload -> case stepTarget sig g payload st' of
            Is payload' -> Is (EPack schema w payload')
    SSubMultRefl -> case e of ESubMult e0 _ -> Is e0
    SSubMultTrans -> case e of ESubMult e0 (SMCoTrans c1 c2) -> Is (ESubMult (ESubMult e0 c1) c2)
    SSubMultCong _ st' -> case e of
        ESubMult e0 sc -> case stepTarget sig g e0 st' of
            Is e' -> Is (ESubMult e' sc)
    SSubMultAppOne _ -> case e of EApp (ESubMult v _) arg -> Is (EApp v arg)
    SSubMultAppArr _ -> case e of EApp (ESubMult v (SMCoArr _ _ _ sc1 sc2)) arg -> Is (ESubMult (EApp v (ESubMult arg sc1)) sc2)
    SSubMultTApp _ -> case e of ETApp (ESubMult v (SMCoAll _ _ _ sc)) t -> Is (ESubMult (ETApp v t) (substSubMultCo Zero (typeRepl t) sc))
    SSubMultAppPi _ -> case e of EApp (ESubMult v (SMCoPi _ _ _ _ sc)) arg -> Is (ESubMult (EApp v arg) (substSubMultCo Zero (termRepl arg) sc))
    SCastCon _ _ _ -> case e of ECast v co -> Is (ECastR v (RCoSub co))
    SPush (LookupAlg ld alg) lc _ dco eq -> case e of
        ECast (ECon d j _ _ xs kos es) co -> case lookupVal sig ld of
            Is decl -> case alg of
                AlgInd -> case decl of
                    MkDecl ks cs -> case lookupVal cs lc of
                        Is (MkCon slots) -> case coEnds sig g co dco of
                            Is2 _ u2 -> case isConSpineVal (tConSpine u2) eq of
                                Is2 _ ts2 ->
                                    let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                                     in Is (ECon d j ts2 (slotOrder slots) (kpushXs slots c0 xs kos es) (kpushKos slots c0 xs kos es) (kpushEs slots c0 xs kos es))
                AlgCo -> case decl of
                    MkCoDecl ks cs -> case lookupVal cs lc of
                        Is (MkCon slots) -> case coEnds sig g co dco of
                            Is2 _ u2 -> case isConSpineVal (tConSpine u2) eq of
                                Is2 _ ts2 ->
                                    let c0 = kpushParams ks co (CoRefl (substParams [] (conPushTy ks slots))) Zero
                                     in Is (ECon d j ts2 (slotOrder slots) (kpushXs slots c0 xs kos es) (kpushKos slots c0 xs kos es) (kpushEs slots c0 xs kos es))
    SCastTrans -> case e of ECast (ECast v c1) c2 -> Is (ECast v (CoTrans c1 c2))
    SCastNomR -> case e of ECast (ECastR v rco) co -> Is (ECastR v (RCoTrans rco (RCoSub co)))
    SCastRCong _ st' -> case e of
        ECastR e0 rco -> case stepTarget sig g e0 st' of
            Is e' -> Is (ECastR e' rco)
    SCastRNom -> case e of ECastR (ECast v c1) r2 -> Is (ECastR v (RCoTrans (RCoSub c1) r2))
    SCastRTrans -> case e of ECastR (ECastR v r1) r2 -> Is (ECastR v (RCoTrans r1 r2))
    SPushRCon _ drco eq -> case e of
        ECastR (ECon d j _ ord xs kos es) rco -> case rcoEnds sig g rco drco of
            Is2 _ u2 -> case isConSpineVal (tConSpine u2) eq of
                Is2 _ ts2 -> Is (ECon d j ts2 ord (pushXsOrdR ord j rco xs Zero xs kos es) (pushKosOrdR ord j rco xs Zero kos es kos es) (pushEsOrdR ord j rco xs Zero kos es kos es))
    SPushRApp -> case e of
        EApp (ECastR v rco) arg -> Is (ECastR (EApp v (ECastR arg (RCoSym (RCoFunDom rco)))) (RCoFunInst rco arg))
    SPushRAppR -> case e of
        EApp (ECastR v rco) arg -> Is (ECastR (EApp v (ECastR arg (RCoSym (RCoFunDom rco)))) (RCoFunInst rco arg))
    SPushRAppSM _ _ -> case e of
        EApp (ECastR v rco) arg -> Is (ECastR (EApp v (ECastR arg (RCoSym (RCoFunDom rco)))) (RCoFunInst rco arg))
    SPushRAppCS _ -> case e of
        EApp (ECastR v rco) arg -> Is (ECastR (EApp v (ECastR arg (RCoSym (RCoFunDom rco)))) (RCoFunInst rco arg))
    SPushRTApp _ -> case e of
        ETApp (ECastR v rco) t -> Is (ECastR (ETApp v t) (RCoInst rco t))
    SPushRTAppK _ -> case e of
        ETApp (ECastR v rco) t -> Is (ECastR (ETApp v (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco)))))) (RCoInstK rco t))
    SPushRTAppArr _ _ -> case e of
        ETApp (ECastR v rco) t -> Is (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t))
    SPushRTAppSM _ _ -> case e of
        ETApp (ECastR v rco) t -> Is (ECastR (ETApp v t) (RCoInst rco t))
    SPushRTAppKSM _ _ -> case e of
        ETApp (ECastR v rco) t -> Is (ECastR (ETApp v (TTm (ECast (unreflect t) (CoSym (CoKindDom (KCoAllDom rco)))))) (RCoInstK rco t))
    SPushRTAppArrSM _ _ _ -> case e of
        ETApp (ECastR v rco) t -> Is (ECastR (ETApp v (TCast t (KCoSym (KCoAllDom rco)))) (RCoInstArr rco t))
    SPushRCoApp -> case e of
        ECoApp (ECastR v rco) co -> Is (ECastR (ECoApp v (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco))))) (RCoCoInst rco co))
    SPushRCoAppR -> case e of
        ECoAppR (ECastR v rco) co -> Is (ECastR (ECoAppR v (RCoTrans (RCoRCoArrL rco) (RCoTrans co (RCoSym (RCoRCoArrR rco))))) (RCoRCoInst rco co))
    SCaseMatchScrut st' -> case e of
        ECaseMatch e0 r m u -> case stepTarget sig g e0 st' of
            Is e' -> Is (ECaseMatch e' r m u)
    SCaseMatchM -> case e of
        ECaseMatch _ _ m _ -> Is m
    SCaseMatchCastM -> case e of
        ECaseMatch _ _ m _ -> Is m
    SCaseMatchU -> case e of
        ECaseMatch _ _ _ u -> Is u
    SCaseMatchCastU -> case e of
        ECaseMatch _ _ _ u -> Is u
    SCaseSoloScrut s -> case e of
        ECaseSolo producer arm -> case stepTarget sig g producer s of
            Is producer' -> Is (ECaseSolo producer' arm)
    SCaseSolo -> case e of ECaseSolo (ESolo field) arm -> Is (EApp arm field)
    SCaseSoloCast _ -> case e of
        ECaseSolo (ECastR (ESolo field) rco) arm -> Is (EApp arm (ECastR field (RCoSoloField rco)))
    SIntAddLeft s -> case e of
        EIntAdd w a b -> case primitiveTarget sig g a s of Is a' -> Is (EIntAdd w a' b)
    SIntAddRight s -> case e of
        EIntAdd w a b -> case primitiveTarget sig g b s of Is b' -> Is (EIntAdd w a b')
    SIntAddValues -> case e of
        EIntAdd w (ELit (LInt a)) (ELit (LInt b)) -> Is (ELit (LInt (addMachineInt w a b)))
    SCaseLitScrut st' -> case e of
        ECaseLit e0 r keys arms def -> case stepTarget sig g e0 st' of
            Is e' -> Is (ECaseLit e' r keys arms def)
    SLitCase -> case e of
        ECaseLit (ELit l) _ keys arms def -> Is (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) arms def))
    SLitCaseCast _ -> case e of
        ECaseLit (ECastR (ELit l) _) _ keys arms def -> Is (substE Zero (termRepl (ELit l)) (branchAt (findLit l keys) arms def))
    SCaseScrut st' -> case e of
        ECase q e0 r alts -> case stepTarget sig g e0 st' of
            Is e' -> Is (ECase q e' r alts)
    SCase _ la -> case e of
        ECase _ (ECon _ _ _ ord xs kos es) _ alts -> case lookupVal alts la of
            Is alt -> Is (applyOrd ord alt xs kos es)
    SCaseRScrut st' -> case e of
        ECaseR q i e0 co r alts -> case stepTarget sig g e0 st' of
            Is e' -> Is (ECaseR q i e' (CoTrans co (CoStep e0 e')) r alts)
    SCaseR _ la -> case e of
        ECaseR _ _ (ECon _ _ _ ord [] [] es) co _ alts -> case lookupVal alts la of
            Is alt -> Is (ECoApp (applyOrd ord alt [] [] es) co)
    SLet -> case e of ELet _ _ e0 b -> Is (substE Zero (termRepl e0) b)
    SFix -> case e of EFix a e0 -> Is (substE Zero (termRepl (EFix a e0)) e0)
    SSizeOrdBeta -> case e of ESizeOrdApp (ESizeOrdLam _ b) ev -> Is (substE Zero (sizeOrdRepl ev) b)
    SSizeSubBeta -> case e of ESizeSubApp (ESizeSubLam _ _ b) sc -> Is (substE Zero (sizeSubRepl sc) b)
    SSizeOrdAppL st' -> case e of
        ESizeOrdApp f ev -> case stepTarget sig g f st' of Is f' -> Is (ESizeOrdApp f' ev)
    SSizeSubAppL st' -> case e of
        ESizeSubApp f sc -> case stepTarget sig g f st' of Is f' -> Is (ESizeSubApp f' sc)
    SForceCong st' -> case e of
        EForce j ev d -> case stepTarget sig g d st' of Is d' -> Is (EForce j ev d')
    SForceBeta -> case e of EForce j ev (EDelay _ _ _ body) -> Is (ESizeOrdApp (ETApp body j) ev)
    SForceSubDelay _ -> case e of
        EForce j ev (ECoerceSize v (SubDelay s _ _ _ _ le pw)) ->
            Is (ECoerceSize (EForce j (SOrdTransLtLe s ev le) v) (instSizeSubDelay pw j ev))
    SCoerceSizeRefl -> case e of ECoerceSize e0 _ -> Is e0
    SCoerceSizeTrans -> case e of ECoerceSize e0 (SubTrans s1 s2) -> Is (ECoerceSize (ECoerceSize e0 s1) s2)
    SCoerceSizeCast -> case e of
        ECoerceSize e0 (SubCast sc co) -> Is (ECast (ECoerceSize (ECast e0 (CoSym (CoSizeSubL co))) sc) (CoSizeSubR co))
    SCoerceSizeCong _ st' -> case e of
        ECoerceSize e0 sc -> case stepTarget sig g e0 st' of Is e' -> Is (ECoerceSize e' sc)
    SCoerceSizeAppFun _ -> case e of
        EApp (ECoerceSize v (SubFun _ _ _ s1 s2)) arg -> Is (ECoerceSize (EApp v (ECoerceSize arg s1)) s2)
    SPushRSizeOrdAppLt _ -> case e of
        ESizeOrdApp (ECastR v rco) ev ->
            Is (ECastR (ESizeOrdApp v (SOrdCast ev (CoSizeOrdL (CoSym (CoSizeArrDom rco))) (CoSizeOrdR (CoSym (CoSizeArrDom rco))))) (RCoSizeArrCod rco))
    SPushRSizeOrdAppLe _ -> case e of
        ESizeOrdApp (ECastR v rco) ev ->
            Is (ECastR (ESizeOrdApp v (SOrdCast ev (CoSizeOrdL (CoSym (CoSizeArrDom rco))) (CoSizeOrdR (CoSym (CoSizeArrDom rco))))) (RCoSizeArrCod rco))
    SPushRSizeSubApp _ -> case e of
        ESizeSubApp (ECastR v rco) sc ->
            Is (ECastR (ESizeSubApp v (SubCast sc (CoSym (CoSizeArrDom rco)))) (RCoSizeArrCod rco))
    SPushRForce _ _ -> case e of
        EForce j ev (ECastR v rco) ->
            Is (ECastR (EForce j (SOrdCast ev (CoRefl j) (CoSym (CoDelayedSize rco))) v) (RCoApp (RCoSub (CoDelayedFn rco)) (CoRefl j)))
