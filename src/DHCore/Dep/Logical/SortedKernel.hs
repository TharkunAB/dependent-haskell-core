{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Sortedness of typed syntax and of result types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module folds the kernel judgments. Each function proves the sortedness of
the subject of one judgment:

> SortedIn g (toDescX x)

See Note [Sortedness of typed syntax] in "DHCore.Dep.Logical.SortedComb". The
structure follows "DHCore.Dep.Weaken": one case for each rule, with the same
explicit arguments. A premise in a larger context @en : g@ gives the
sortedness of the conclusion by 'sTail'. A premise in 'relCtx' @g@ is moved to
@g@ by 'relS': 'relEntry' keeps the class of each entry.

The fold takes a sorted context 'SortedCtx' @g@. It needs the context for two
reasons. A variable rule has the entry type as its result type. A binder rule
has a body judgment in a larger context, and 'SortedCtx' for that context
needs the sortedness of the new entry.

The fold for 'HasType' ('tyS') proves the sortedness of the type index too
('TyS'). So the result type of a typing rule is a theorem, not a hypothesis.
The cases of the result types are:

* A result type that is a premise, or that is part of the subject, is sorted
  by the premise.
* An instantiation ('instTm', 'instTy', 'instCo', 'instRCo') or a 'lowerTy' is
  sorted by "DHCore.Dep.Logical.SortedSubstAll". The body of the type is
  sorted from cutoff 1 (the binder variable is the variable 0). It is
  the part of the sorted type of the function.
* A body type that is mentioned only through its shifted copy ('TyUnpack',
  'TyUnpackPack') is sorted by 'sortedUnshift'.
* The body of an existential package is sorted in the context of the package,
  by inversion of the kinding rule 'KExists'. The kinding judgment of a
  package type has only this rule.

Size evidence and sub-multiplicity coercions have folds of their own. Both
give the sortedness of the right type.

The coercion premises use the hypothesis 'SortedHyp'. See Note [The SortedHyp
record] in "DHCore.Dep.Logical.SortedKernelSpec".
-}
module DHCore.Dep.Logical.SortedKernel (
    hkS (..),
    wfkS (..),
    tyS (..),
    TyS (..),
    kernelSorted (..),
) where

import DHCore.Dep.Context (Is (..), coEnds (..), rcoEnds (..), sizeSubEnds (..), subMultEnds (..), typeOfD (..))
import DHCore.Dep.Desc (Arg4 (..), Tm4 (..), VarSort (..), shiftTm4 (..))
import DHCore.Dep.Fresh (freshFlagTy (..))
import DHCore.Dep.Logical.SortedComb
import DHCore.Dep.Logical.SortedId
import DHCore.Dep.Logical.SortedIdEntry (SortedCtx (..), SortedEntry (..))
import DHCore.Dep.Logical.SortedIdKernel (clsList (..), clsOf (..))
import DHCore.Dep.Logical.SortedKernelSpec
import DHCore.Dep.Logical.SortedShift
import DHCore.Dep.Logical.SortedSubstAll (instCoSorted (..), instRCoSorted (..), instTmSorted (..), instTySorted (..), lowerTySorted (..))
import DHCore.Dep.Logical.SortedSubstKernel (sortedUnreflect (..))
import DHCore.Dep.Retained (mkRetFun (..))
import DHCore.Dep.Sig (
    Is2 (..),
    Sig,
 )
import DHCore.Dep.Syntax
import DHCore.Dep.Syntax.Desc (toDescCo (..), toDescE (..), toDescEs (..), toDescK (..), toDescKCo (..), toDescRArgs (..), toDescRCo (..), toDescSizeOrd (..), toDescSizeSub (..), toDescSubMultCo (..), toDescTy (..), toDescTys (..))
import DHCore.Dep.Syntax.DescLaws (toShiftTy (..))
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A constructor without fields is sorted.
k0 :: forall {tag} c tg. foreach (cs :: List Cls) -> SortedL c cs (DCon tg ([] :: List (Arg4 tag)))
k0 cs = sCon (argsNil cs)

-- | A field with one term.
aO :: forall {tag} c cs (t :: Tm4 tag) as. SortedL c cs t -> SortedArgs c cs as -> SortedArgs c cs (AOne t : as)
aO s r = argsCons (argOne s) r

-- | A field with one term under one binder.
aU :: forall {tag} c cs (t :: Tm4 tag) as. SortedL (Succ c) cs t -> SortedArgs c cs as -> SortedArgs c cs (AUnder (AOne t) : as)
aU s r = argsCons (argUnder (argOne s)) r

-- | A field with one term under two binders.
aUU :: forall {tag} c cs (t :: Tm4 tag) as. SortedL (Succ (Succ c)) cs t -> SortedArgs c cs as -> SortedArgs c cs (AUnder (AUnder (AOne t)) : as)
aUU s r = argsCons (argUnder (argUnder (argOne s))) r

-- | A field with a list of terms.
aM :: forall {tag} c cs (ts :: List (Tm4 tag)) as. SortedTms c cs ts -> SortedArgs c cs as -> SortedArgs c cs (AMany ts : as)
aM s r = argsCons (argMany s) r

-- | A field with a list of terms under one binder.
aUM :: forall {tag} c cs (ts :: List (Tm4 tag)) as. SortedTms (Succ c) cs ts -> SortedArgs c cs as -> SortedArgs c cs (AUnder (AMany ts) : as)
aUM s r = argsCons (argUnder (argMany s)) r

-- | A field with a list of terms under two binders.
aUUM :: forall {tag} c cs (ts :: List (Tm4 tag)) as. SortedTms (Succ (Succ c)) cs ts -> SortedArgs c cs as -> SortedArgs c cs (AUnder (AUnder (AMany ts)) : as)
aUUM s r = argsCons (argUnder (argUnder (argMany s))) r

-- | The tail of a list of terms under a binder.
tmsTail :: forall {tag} c cls cs (ts :: List (Tm4 tag)). SortedTms c (cls : cs) ts -> SortedTms (Succ c) cs ts
tmsTail (STmsCons _ r) = r

-- | The empty list of fields of a context.
nl :: forall {tag} c. foreach (g :: List Entry) -> SortedArgs c (clsList g) ([] :: List (Arg4 tag))
nl g = argsNil (clsList g)

-- | The type @TTm (EMatch Unmatchable)@ is sorted.
ttmU :: forall c. foreach (cs :: List Cls) -> SortedL c cs (toDescTy (TTm (EMatch Unmatchable)))
ttmU cs = sCon (aO (k0 cs) (argsNil cs))

-- | A new kind entry in a sorted context.
cTy :: forall g k. SortedL Zero (clsList g) (toDescK k) -> SortedCtx g -> SortedCtx (EType k : g)
cTy s cx = SCCons (SEType s) cx

-- | A new term entry in a sorted context.
cTm :: forall g a. SortedL Zero (clsList g) (toDescTy a) -> SortedCtx g -> SortedCtx (ETerm a : g)
cTm s cx = SCCons (SETerm s) cx

-- | A new retained term entry in a sorted context.
cRe :: forall g a. SortedL Zero (clsList g) (toDescTy a) -> SortedCtx g -> SortedCtx (ERet a : g)
cRe s cx = SCCons (SERet s) cx

-- | A new coercion entry in a sorted context.
cCo :: forall g t1 t2. SortedL Zero (clsList g) (toDescTy t1) -> SortedL Zero (clsList g) (toDescTy t2) -> SortedCtx g -> SortedCtx (ECoer t1 t2 : g)
cCo s1 s2 cx = SCCons (SECoer s1 s2) cx

-- | A new representational coercion entry in a sorted context.
cCoR :: forall g t1 t2. SortedL Zero (clsList g) (toDescTy t1) -> SortedL Zero (clsList g) (toDescTy t2) -> SortedCtx g -> SortedCtx (ECoerR t1 t2 : g)
cCoR s1 s2 cx = SCCons (SECoerR s1 s2) cx

-- | A new size ordering entry in a sorted context.
cSO :: forall g p. SortedL Zero (clsList g) (toDescTy p) -> SortedCtx g -> SortedCtx (ESizeOrd p : g)
cSO s cx = SCCons (SESizeOrd s) cx

-- | A new size subtyping entry in a sorted context.
cSS :: forall g a b. SortedL Zero (clsList g) (toDescTy a) -> SortedL Zero (clsList g) (toDescTy b) -> SortedCtx g -> SortedCtx (ESizeSub a b : g)
cSS s1 s2 cx = SCCons (SESizeSub s1 s2) cx

-- | A view of a boolean, so that a case on it refines the type.
type BoolView :: Bool -> Type
data BoolView e where
    BTrue :: BoolView True
    BFalse :: BoolView False

boolView :: foreach (e :: Bool) -> BoolView e
boolView True = BTrue
boolView False = BFalse

-- | The sortedness of a function type with a retained binder.
mkRetFunS ::
    foreach (cs :: List Cls) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    SortedL Zero cs (toDescTy mp) ->
    SortedL Zero cs (toDescTy a) ->
    SortedL (Succ Zero) cs (toDescTy b) ->
    SortedL Zero cs (toDescTy (mkRetFun tm vis mp a b))
mkRetFunS cs tm Required mp a b smp sa sb = case boolView (freshFlagTy Zero b) of
    BTrue -> sCon (aO (ttmU cs) (aO smp (aO sa (aO (lowerTySorted cs b sb) (argsNil cs)))))
    BFalse -> sCon (aO smp (aO sa (aU sb (argsNil cs))))
mkRetFunS cs _ Specified _ _ _ smp sa sb = sCon (aO smp (aO sa (aU sb (argsNil cs))))
mkRetFunS cs _ Inferred _ _ _ smp sa sb = sCon (aO smp (aO sa (aU sb (argsNil cs))))
mkRetFunS cs _ Dictionary _ _ _ smp sa sb = sCon (aO smp (aO sa (aU sb (argsNil cs))))

-- | The sortedness of an applied datatype.
tConAppS :: foreach (cs :: List Cls) (f :: Ty) (ts :: List Ty) -> SortedL Zero cs (toDescTy f) -> SortedTms Zero cs (toDescTys ts) -> SortedL Zero cs (toDescTy (applyTyArgs f ts))
tConAppS _ _ [] sf _ = sf
tConAppS cs f (t : ts) sf st = tConAppS cs (TApp f t) ts (sCon (aO sf (aO (tmsHead st) (argsNil cs)))) (tmsTl st)

-- | The marker type of a package kind is sorted.
markerS :: foreach (cs :: List Cls) (k :: Kind) -> SortedL Zero cs (toDescK k) -> SortedL Zero cs (toDescTy (TAll ModeP (TTm (EMatch Unmatchable)) k TMatchability))
markerS cs _ sk = sCon (aO (ttmU cs) (aO sk (aU (k0 cs) (argsNil cs))))

-- | The adjusted witness of a pushed package is sorted.
adjustWitnessS ::
    foreach (cs :: List Cls) (k2 :: Kind) (w :: Ty) (marker :: RCo) ->
    SortedL Zero cs (toDescTy w) ->
    SortedL Zero cs (toDescRCo marker) ->
    SortedL Zero cs (toDescTy (adjustPackWitness k2 w marker))
adjustWitnessS _ KType _ _ sw _ = sw
adjustWitnessS _ (KUnboxed _) _ _ sw _ = sw
adjustWitnessS cs (KTy _) w _ sw sm =
    sCon (aO (sCon (aO (sortedUnreflect w sw) (aO (sCon (aO (sCon (aO sm (argsNil cs))) (argsNil cs))) (argsNil cs)))) (argsNil cs))
adjustWitnessS cs (KFun _ _ _) _ _ sw sm = sCon (aO sw (aO (sCon (aO sm (argsNil cs))) (argsNil cs)))
adjustWitnessS cs (KCoFun _ _ _) _ _ sw sm = sCon (aO sw (aO (sCon (aO sm (argsNil cs))) (argsNil cs)))

-- | The witness of an observed package is sorted.
witnessS ::
    foreach (g :: List Entry) (terminal :: Expr) (schema :: Ty) ->
    PackedWitness sig g terminal schema w ->
    SortedIn g (toDescE terminal) ->
    SortedIn g (toDescTy schema) ->
    SortedIn g (toDescTy w)
witnessS _ (EPack _ _ _) _ (BareWitness _) st _ = argOneInv (argsHead (argsTail (sConInv st)))
witnessS g (ECastR (EPack (TExists f k1 b1) w e) co) (TExists _ k2 _) (CastWitness _ _) st ssch =
    let top = sConInv st
        sp = argOneInv (argsHead top)
        sco = argOneInv (argsHead (argsTail top))
        pa = sConInv sp
        ss1 = argOneInv (argsHead pa)
        sw = argOneInv (argsHead (argsTail pa))
        sk1 = argOneInv (argsHead (sConInv ss1))
        sk2 = argOneInv (argsHead (sConInv ssch))
        cs = clsList g
        sm = sCon (aO (markerS cs k1 sk1) (aO (markerS cs k2 sk2) (aO sp (aO sco (argsNil cs)))))
     in adjustWitnessS cs k2 w (RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) (EPack (TExists f k1 b1) w e) co) sw sm

-- | The hypotheses, one by one.
hCo :: SortedHyp -> CoHas sig g co t1 t2 -> SortedIn g (toDescCo co)
hCo (SortedHyp f _ _) d = f d

hRCo :: SortedHyp -> RCoHas sig g r t1 t2 -> SortedIn g (toDescRCo r)
hRCo (SortedHyp _ f _) d = f d

hKCo :: SortedHyp -> KCoHas sig g kco k1 k2 -> SortedIn g (toDescKCo kco)
hKCo (SortedHyp _ _ f) d = f d

-- | The subject of a typing result.
sj :: TyS g e a -> SortedIn g (toDescE e)
sj (TyS s _) = s

-- | A typing judgment has a sorted subject and a sorted type.
type TyS :: List Entry -> Expr -> Ty -> Type
data TyS g e a where
    TyS :: SortedIn g (toDescE e) -> SortedIn g (toDescTy a) -> TyS g e a

-- | A well-formed kind is sorted.
wfkS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (k :: Kind) -> WfKind sig g k -> SortedIn g (toDescK k)
wfkS _ _ g _ KType WfKType = k0 (clsList g)
wfkS _ _ g _ (KTy _) WfKPrimIndex = sCon (aO (k0 (clsList g)) (argsNil (clsList g)))
wfkS h sig g cx (KTy a) (WfKTy d) = sCon (aO (hkS h sig g cx a d) (nl g))
wfkS h sig g cx (KFun m k1 k2) (WfKFun dm d1 d2 _) =
    let s1 = wfkS h sig g cx k1 d1
     in sCon (aO (hkS h sig g cx m dm) (aO s1 (aU (sTail (wfkS h sig (EType k1 : g) (cTy s1 cx) k2 d2)) (nl g))))
wfkS h sig g cx (KCoFun t1 t2 k) (WfKCoFun d1 d2 dk _) =
    let s1 = hkS h sig g cx t1 d1
        s2 = hkS h sig g cx t2 d2
     in sCon (aO s1 (aO s2 (aU (sTail (wfkS h sig (ECoer t1 t2 : g) (cCo s1 s2 cx) k dk)) (nl g))))

-- | A kinding judgment has a sorted type.
hkS :: forall kk. SortedHyp -> foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (t :: Ty) -> HasKind sig g t kk -> SortedIn g (toDescTy t)
hkS _ _ g _ (TVar x) (KVarT l) = sVar g x l AccTy
hkS _ _ g _ (TVar x) (KVarTR l) = sVar g x l AccTy
hkS _ _ g _ (TVar x) (KVarR l) = sVar g x l AccTy
hkS _ _ g _ (TVar x) (KVarO l) = sVar g x l AccTy
hkS h sig g cx (THidden p) (KHidden _ d) = sCon (aO (relS g (sj (tyS h sig (relCtx g) (relSC g cx) p d))) (nl g))
hkS h sig g cx (TFam _ args) (KFamily _ ka) = sCon (aM (kargsS h sig g cx args ka) (nl g))
hkS _ _ g _ (TPrim _) KPrim = k0 (clsList g)
hkS h sig g cx (TArr _ m mp a _) (KArrPrim dm dmp da) =
    sCon (aO (hkS h sig g cx m dm) (aO (hkS h sig g cx mp dmp) (aO (hkS h sig g cx a da) (aO (k0 (clsList g)) (nl g)))))
hkS _ _ g _ TMatchability KMatchability = k0 (clsList g)
hkS _ _ g _ TMultiplicity KMultiplicity = k0 (clsList g)
hkS _ _ g _ TMultOne KMultOne = k0 (clsList g)
hkS _ _ g _ TMultMany KMultMany = k0 (clsList g)
hkS h sig g cx (TMultMul p q) (KMultMul dp dq) = sCon (aO (hkS h sig g cx p dp) (aO (hkS h sig g cx q dq) (nl g)))
hkS _ _ g _ TSize KSize = k0 (clsList g)
hkS _ _ g _ TExtSize KExtSize = k0 (clsList g)
hkS _ _ g _ TSize0 KSize0 = k0 (clsList g)
hkS h sig g cx (TSizeUp i) (KSizeUp di) = sCon (aO (hkS h sig g cx i di) (nl g))
hkS h sig g cx (TSizeMax i j) (KSizeMax di dj) = sCon (aO (hkS h sig g cx i di) (aO (hkS h sig g cx j dj) (nl g)))
hkS h sig g cx (TSizeFin i) (KSizeFin di) = sCon (aO (hkS h sig g cx i di) (nl g))
hkS _ _ g _ TSizeInfty KSizeInfty = k0 (clsList g)
hkS h sig g cx (TSizeLt _ i j) (KSizeLt di dj) = sCon (aO (hkS h sig g cx i di) (aO (hkS h sig g cx j dj) (nl g)))
hkS h sig g cx (TSizeLe _ i j) (KSizeLe di dj) = sCon (aO (hkS h sig g cx i di) (aO (hkS h sig g cx j dj) (nl g)))
hkS h sig g cx (TSizeSub a b) (KSizeSub da db) = sCon (aO (hkS h sig g cx a da) (aO (hkS h sig g cx b db) (nl g)))
hkS h sig g cx (TDelayed _ i f) (KDelayed di df) = sCon (aO (hkS h sig g cx i di) (aO (hkS h sig g cx f df) (nl g)))
hkS h sig g cx (TSizeArr p b) (KSizeArr dp db) = sCon (aO (hkS h sig g cx p dp) (aO (hkS h sig g cx b db) (nl g)))
hkS h sig g cx (TArr _ m mp a b) (KArr dm dmp da db) =
    sCon (aO (hkS h sig g cx m dm) (aO (hkS h sig g cx mp dmp) (aO (hkS h sig g cx a da) (aO (hkS h sig g cx b db) (nl g)))))
hkS h sig g cx (TAll _ m k b) (KAll dm dk db) =
    let sk = wfkS h sig g cx k dk
     in sCon (aO (hkS h sig g cx m dm) (aO sk (aU (sTail (hkS h sig (EType k : g) (cTy sk cx) b db)) (nl g))))
hkS h sig g cx (TExists _ k b) (KExists dk db) =
    let sk = wfkS h sig g cx k dk
     in sCon (aO sk (aU (sTail (hkS h sig (EType k : g) (cTy sk cx) b db)) (nl g)))
hkS h sig g cx (TPi _ _ mp a b) (KPi Refl dmp da db) =
    let sa = hkS h sig g cx a da
     in sCon (aO (hkS h sig g cx mp dmp) (aO sa (aU (sTail (hkS h sig (ERet a : g) (cRe sa cx) b db)) (nl g))))
hkS h sig g cx (TCoArr t1 t2 b) (KCoArr d1 d2 db) =
    let s1 = hkS h sig g cx t1 d1
        s2 = hkS h sig g cx t2 d2
     in sCon (aO s1 (aO s2 (aU (sTail (hkS h sig (ECoer t1 t2 : g) (cCo s1 s2 cx) b db)) (nl g))))
hkS h sig g cx (TCoArrR t1 t2 b) (KCoArrR d1 d2 db) =
    let s1 = hkS h sig g cx t1 d1
        s2 = hkS h sig g cx t2 d2
     in sCon (aO s1 (aO s2 (aU (sTail (hkS h sig (ECoerR t1 t2 : g) (cCoR s1 s2 cx) b db)) (nl g))))
hkS _ _ g _ (TCon _) (KCon _) = k0 (clsList g)
hkS h sig g cx (TApp f a) (KApp df da _) = sCon (aO (hkS h sig g cx f df) (aO (hkS h sig g cx a da) (nl g)))
hkS h sig g cx (TCApp f _) (KCApp df dco _) = sCon (aO (hkS h sig g cx f df) (aO (relS g (hCo h dco)) (nl g)))
hkS h sig g cx (TCast t _) (KCast _ dt dkco) = sCon (aO (hkS h sig g cx t dt) (aO (hKCo h dkco) (nl g)))
hkS h sig g cx (TPro _ _ ts fs) (KPro _ ka _ _ kf) = sCon (aM (kargsS h sig g cx ts ka) (aM (kfieldsS h sig g cx fs kf) (nl g)))
hkS h sig g cx (TTm e) (KTm d _) = sCon (aO (relS g (sj (tyS h sig (relCtx g) (relSC g cx) e d))) (nl g))

-- | The arguments of a datatype are sorted.
kargsS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (ts :: List Ty) -> KArgs sig g ts ks env -> SortedTms Zero (clsList g) (toDescTys ts)
kargsS _ _ g _ [] KArgsNil = tmsNil (clsList g)
kargsS h sig g cx (t : ts) (KArgsCons d r) = tmsCons (hkS h sig g cx t d) (kargsS h sig g cx ts r)

-- | The index terms of a promoted constructor are sorted.
kfieldsS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (fs :: List Ty) -> KFields sig g fs fts env -> SortedTms Zero (clsList g) (toDescTys fs)
kfieldsS _ _ g _ [] KFieldsNil = tmsNil (clsList g)
kfieldsS h sig g cx (t : fs) (KFieldsCons d r) = tmsCons (hkS h sig g cx t d) (kfieldsS h sig g cx fs r)

-- | A runtime type is sorted.
rtS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (t :: Ty) -> RuntimeType sig g t -> SortedIn g (toDescTy t)
rtS h sig g cx t (LiftedResult d) = hkS h sig g cx t d
rtS _ _ g _ (TPrim _) PrimitiveResult = k0 (clsList g)

-- | The alternatives of a literal match are sorted.
litS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (es :: List Expr) -> LitBranches sig g ks es t -> SortedTms Zero (clsList g) (toDescEs es)
litS _ _ g _ [] LBNil = tmsNil (clsList g)
litS h sig g cx (e : es) (LBCons d r) = tmsCons (sj (tyS h sig g cx e d)) (litS h sig g cx es r)

-- | The alternatives of an ordinary match are sorted.
altsS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (alts :: List Expr) -> AltsOk sig g q alts cs ts r -> SortedTms Zero (clsList g) (toDescEs alts)
altsS _ _ g _ [] AltsNil = tmsNil (clsList g)
altsS h sig g cx (alt : alts) (AltsCons _ d r) = tmsCons (sj (tyS h sig g cx alt d)) (altsS h sig g cx alts r)

-- | The alternatives of a retained match are sorted.
altsRS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (alts :: List Expr) -> AltsROk sig g q alts cs ts i d j r -> SortedTms Zero (clsList g) (toDescEs alts)
altsRS _ _ g _ [] AltsRNil = tmsNil (clsList g)
altsRS h sig g cx (alt : alts) (AltsRCons _ _ d r) = tmsCons (sj (tyS h sig g cx alt d)) (altsRS h sig g cx alts r)

-- | The slots of a constructor are sorted.
data SlotsSorted g xs kos es where
    SlotsSorted ::
        SortedTms Zero (clsList g) (toDescTys xs) ->
        SortedTms Zero (clsList g) (toDescRArgs kos) ->
        SortedTms Zero (clsList g) (toDescEs es) ->
        SlotsSorted g xs kos es

slotsS ::
    SortedHyp ->
    foreach (sig :: Sig) (g :: List Entry) ->
    SortedCtx g ->
    foreach (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    SlotsSorted g xs kos es
slotsS _ _ g _ [] [] [] SlotsNil = SlotsSorted (tmsNil (clsList g)) (tmsNil (clsList g)) (tmsNil (clsList g))
slotsS h sig g cx (x : xs) kos es (SlotsEx d r) = case slotsS h sig g cx xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted (tmsCons (hkS h sig g cx x d) sx) sk se
slotsS h sig g cx xs (RANom _ : kos) es (SlotsEq d r) = case slotsS h sig g cx xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted sx (tmsCons (sCon (aO (hCo h d) (nl g))) sk) se
slotsS h sig g cx xs (RARep _ : kos) es (SlotsEqR d r) = case slotsS h sig g cx xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted sx (tmsCons (sCon (aO (hRCo h d) (nl g))) sk) se
slotsS h sig g cx xs kos (e : es) (SlotsPrim d r) = case slotsS h sig g cx xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted sx sk (tmsCons (sj (tyS h sig g cx e d)) se)
slotsS h sig g cx xs (RASizeOrd ev : kos) es (SlotsSizeOrd d r) = case slotsS h sig g cx xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted sx (tmsCons (sCon (aO (sizeOrdS h sig g cx ev d) (nl g))) sk) se
slotsS h sig g cx xs kos (e : es) (SlotsField d r) = case slotsS h sig g cx xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted sx sk (tmsCons (sj (tyS h sig g cx e d)) se)

-- | A sub-multiplicity coercion and its right type are sorted.
data SubMultSorted g sc t2 where
    SubMultSorted :: SortedIn g (toDescSubMultCo sc) -> SortedIn g (toDescTy t2) -> SubMultSorted g sc t2

{- | A sub-multiplicity coercion is sorted, given the left type. A reflexive
coercion has no kinding premise, so the left type comes from the caller.
-}
subMultS ::
    SortedHyp ->
    foreach (sig :: Sig) (g :: List Entry) ->
    SortedCtx g ->
    foreach (sc :: SubMultCo) ->
    SortedIn g (toDescTy t1) ->
    SubMultHas sig g sc t1 t2 ->
    SubMultSorted g sc t2
subMultS _ _ g _ _ s1 SMRefl = SubMultSorted (sCon (aO s1 (nl g))) s1
subMultS h sig g cx (SMCoOne _ mf w a b) _ (SMOne km kw ka kb) =
    let smf = hkS h sig g cx mf km
        sw = hkS h sig g cx w kw
        sa = hkS h sig g cx a ka
        sb = rtS h sig g cx b kb
     in SubMultSorted
            (sCon (aO smf (aO sw (aO sa (aO sb (nl g))))))
            (sCon (aO smf (aO sw (aO sa (aO sb (nl g))))))
subMultS h sig g cx (SMCoArr _ mf mp sc1 sc2) _ (SMArr km kpi ka1 ka2 kb1 kb2 d1 d2) = case subMultEnds sig g sc1 d1 of
    Is2 a2 a1 -> case subMultEnds sig g sc2 d2 of
        Is2 b1 b2 -> case subMultS h sig g cx sc1 (hkS h sig g cx a2 ka2) d1 of
            SubMultSorted s1 _ -> case subMultS h sig g cx sc2 (rtS h sig g cx b1 kb1) d2 of
                SubMultSorted s2 _ ->
                    let smf = hkS h sig g cx mf km
                        smp = hkS h sig g cx mp kpi
                     in SubMultSorted
                            (sCon (aO smf (aO smp (aO s1 (aO s2 (nl g))))))
                            (sCon (aO smf (aO smp (aO (hkS h sig g cx a2 ka2) (aO (rtS h sig g cx b2 kb2) (nl g))))))
subMultS h sig g cx (SMCoAll _ mf k sc) _ (SMAll km wk kb1 kb2 d) = case subMultEnds sig (EType k : g) sc d of
    Is2 b1 b2 ->
        let sk = wfkS h sig g cx k wk
            cx1 :: SortedCtx (EType k : g)
            cx1 = cTy sk cx
         in case subMultS h sig (EType k : g) cx1 sc (hkS h sig (EType k : g) cx1 b1 kb1) d of
                SubMultSorted s _ ->
                    let smf = hkS h sig g cx mf km
                     in SubMultSorted
                            (sCon (aO smf (aO sk (aU (sTail s) (nl g)))))
                            (sCon (aO smf (aO sk (aU (sTail (hkS h sig (EType k : g) cx1 b2 kb2)) (nl g)))))
subMultS h sig g cx (SMCoPi _ _ mp a sc) _ (SMPi Refl Refl kmp ka kb1 kb2 d) = case subMultEnds sig (ERet a : g) sc d of
    Is2 b1 b2 ->
        let sa = hkS h sig g cx a ka
            cx1 :: SortedCtx (ERet a : g)
            cx1 = cRe sa cx
         in case subMultS h sig (ERet a : g) cx1 sc (hkS h sig (ERet a : g) cx1 b1 kb1) d of
                SubMultSorted s _ ->
                    let smp = hkS h sig g cx mp kmp
                     in SubMultSorted
                            (sCon (aO smp (aO sa (aU (sTail s) (nl g)))))
                            (sCon (aO smp (aO sa (aU (sTail (hkS h sig (ERet a : g) cx1 b2 kb2)) (nl g)))))
subMultS h sig g cx (SMCoTrans c1 c2) s1 (SMTrans d1 d2) = case subMultEnds sig g c1 d1 of
    Is2 _ _ -> case subMultS h sig g cx c1 s1 d1 of
        SubMultSorted sc1 s2 -> case subMultS h sig g cx c2 s2 d2 of
            SubMultSorted sc2 s3 -> SubMultSorted (sCon (aO sc1 (aO sc2 (nl g)))) s3

-- | Size ordering evidence is sorted.
sizeOrdS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (ev :: SizeOrdEv) -> SizeOrdHas sig g ev p -> SortedIn g (toDescSizeOrd ev)
sizeOrdS _ _ g _ (SOrdVar x) (SO_Var l) = sVar g x l AccSzO
sizeOrdS h sig g cx (SOrdCast ev _ _) (SO_CastLt d c1 c2 _ _) = sCon (aO (sizeOrdS h sig g cx ev d) (aO (hCo h c1) (aO (hCo h c2) (nl g))))
sizeOrdS h sig g cx (SOrdCast ev _ _) (SO_CastLe d c1 c2 _ _) = sCon (aO (sizeOrdS h sig g cx ev d) (aO (hCo h c1) (aO (hCo h c2) (nl g))))
sizeOrdS h sig g cx (SOrdReflLe _ i) (SO_ReflLe d) = sCon (aO (hkS h sig g cx i d) (nl g))
sizeOrdS h sig g cx (SOrdZeroLe i) (SO_ZeroLe d) = sCon (aO (hkS h sig g cx i d) (nl g))
sizeOrdS h sig g cx (SOrdUpLt i) (SO_UpLt d) = sCon (aO (hkS h sig g cx i d) (nl g))
sizeOrdS h sig g cx (SOrdTransLe _ e1 e2) (SO_TransLe d1 d2) = sCon (aO (sizeOrdS h sig g cx e1 d1) (aO (sizeOrdS h sig g cx e2 d2) (nl g)))
sizeOrdS h sig g cx (SOrdTransLt _ e1 e2) (SO_TransLt d1 d2) = sCon (aO (sizeOrdS h sig g cx e1 d1) (aO (sizeOrdS h sig g cx e2 d2) (nl g)))
sizeOrdS h sig g cx (SOrdTransLtLe _ e1 e2) (SO_TransLtLe d1 d2) = sCon (aO (sizeOrdS h sig g cx e1 d1) (aO (sizeOrdS h sig g cx e2 d2) (nl g)))
sizeOrdS h sig g cx (SOrdTransLeLt _ e1 e2) (SO_TransLeLt d1 d2) = sCon (aO (sizeOrdS h sig g cx e1 d1) (aO (sizeOrdS h sig g cx e2 d2) (nl g)))
sizeOrdS h sig g cx (SOrdLtToLe e) (SO_LtToLe d) = sCon (aO (sizeOrdS h sig g cx e d) (nl g))
sizeOrdS h sig g cx (SOrdUpMonoLe e) (SO_UpMonoLe d) = sCon (aO (sizeOrdS h sig g cx e d) (nl g))
sizeOrdS h sig g cx (SOrdUpMonoLt e) (SO_UpMonoLt d) = sCon (aO (sizeOrdS h sig g cx e d) (nl g))
sizeOrdS h sig g cx (SOrdLtUp e) (SO_LtUp d) = sCon (aO (sizeOrdS h sig g cx e d) (nl g))
sizeOrdS h sig g cx (SOrdUpLe e) (SO_UpLe d) = sCon (aO (sizeOrdS h sig g cx e d) (nl g))
sizeOrdS h sig g cx (SOrdMaxL i j) (SO_MaxL di dj) = sCon (aO (hkS h sig g cx i di) (aO (hkS h sig g cx j dj) (nl g)))
sizeOrdS h sig g cx (SOrdMaxR i j) (SO_MaxR di dj) = sCon (aO (hkS h sig g cx i di) (aO (hkS h sig g cx j dj) (nl g)))
sizeOrdS h sig g cx (SOrdMaxLubLe e1 e2) (SO_MaxLubLe d1 d2) = sCon (aO (sizeOrdS h sig g cx e1 d1) (aO (sizeOrdS h sig g cx e2 d2) (nl g)))
sizeOrdS h sig g cx (SOrdMaxLubLt _ e1 e2) (SO_MaxLubLt d1 d2) = sCon (aO (sizeOrdS h sig g cx e1 d1) (aO (sizeOrdS h sig g cx e2 d2) (nl g)))
sizeOrdS h sig g cx (SOrdFinInf i) (SO_FinInf d) = sCon (aO (hkS h sig g cx i d) (nl g))
sizeOrdS h sig g cx (SOrdLeInf x) (SO_LeInf d) = sCon (aO (hkS h sig g cx x d) (nl g))
sizeOrdS h sig g cx (SOrdExtZeroLe x) (SO_ExtZeroLe d) = sCon (aO (hkS h sig g cx x d) (nl g))
sizeOrdS h sig g cx (SOrdFinMonoLe e) (SO_FinMonoLe d) = sCon (aO (sizeOrdS h sig g cx e d) (nl g))
sizeOrdS h sig g cx (SOrdFinUnpackLe e) (SO_FinUnpackLe d) = sCon (aO (sizeOrdS h sig g cx e d) (nl g))
sizeOrdS h sig g cx (SOrdFinLt e) (SO_FinLt d) = sCon (aO (sizeOrdS h sig g cx e d) (nl g))
sizeOrdS h sig g cx (SOrdFinUnpackLt e) (SO_FinUnpackLt d) = sCon (aO (sizeOrdS h sig g cx e d) (nl g))
sizeOrdS h sig g cx (SOrdExtLtToLe e) (SO_ExtLtToLe d) = sCon (aO (sizeOrdS h sig g cx e d) (nl g))
sizeOrdS h sig g cx (SOrdExtUpLe e) (SO_ExtUpLe d) = sCon (aO (sizeOrdS h sig g cx e d) (nl g))
sizeOrdS h sig g cx (SOrdExtLtToUpLe e) (SO_ExtLtToUpLe d) = sCon (aO (sizeOrdS h sig g cx e d) (nl g))
sizeOrdS h sig g cx (SOrdExtMaxLubLe e1 e2) (SO_ExtMaxLubLe d1 d2) = sCon (aO (sizeOrdS h sig g cx e1 d1) (aO (sizeOrdS h sig g cx e2 d2) (nl g)))

-- | Size subtyping evidence and its right type are sorted.
data SizeSubSorted g sc b where
    SizeSubSorted :: SortedIn g (toDescSizeSub sc) -> SortedIn g (toDescTy b) -> SizeSubSorted g sc b

-- | Size subtyping evidence is sorted.
sizeSubS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (sc :: SizeSubEv) -> SizeSubHas sig g sc a b -> SizeSubSorted g sc b
sizeSubS _ _ g cx (SSubVar x) (SSubVarEv l) = case lookupSorted g l cx of
    SESizeSub _ sb -> SizeSubSorted (sVar g x l AccSzS) sb
sizeSubS h sig g cx (SubCast sc co) (SSubCast d dco _ _ kb2) = case coEnds sig g co dco of
    Is2 _ (TSizeSub _ b2) -> case sizeSubS h sig g cx sc d of
        SizeSubSorted s _ -> SizeSubSorted (sCon (aO s (aO (hCo h dco) (nl g)))) (hkS h sig g cx b2 kb2)
sizeSubS h sig g cx (SubRefl a) (SSubRefl d) = let sa = hkS h sig g cx a d in SizeSubSorted (sCon (aO sa (nl g))) sa
sizeSubS h sig g cx (SubTrans s1 s2) (SSubTrans d1 d2) = case sizeSubS h sig g cx s1 d1 of
    SizeSubSorted t1 _ -> case sizeSubS h sig g cx s2 d2 of
        SizeSubSorted t2 sc -> SizeSubSorted (sCon (aO t1 (aO t2 (nl g)))) sc
sizeSubS h sig g cx (SubFun _ mf mp s1 s2) (SSubFun dmf dmp _ ka2 _ kb2 d1 d2) = case sizeSubEnds sig g s1 d1 of
    Is2 a2 _ -> case sizeSubEnds sig g s2 d2 of
        Is2 _ b2 -> case sizeSubS h sig g cx s1 d1 of
            SizeSubSorted t1 _ -> case sizeSubS h sig g cx s2 d2 of
                SizeSubSorted t2 _ ->
                    let smf = hkS h sig g cx mf dmf
                        smp = hkS h sig g cx mp dmp
                     in SizeSubSorted
                            (sCon (aO smf (aO smp (aO t1 (aO t2 (nl g))))))
                            (sCon (aO smf (aO smp (aO (hkS h sig g cx a2 ka2) (aO (hkS h sig g cx b2 kb2) (nl g))))))
sizeSubS h sig g cx (SubDelay s i k f hh le pw) (SSubDelay di dk df dh dle dpw) =
    let sk = hkS h sig g cx k dk
        skd = sCon (aO (k0 (clsList g)) (nl g))
        cx1 :: SortedCtx (EType (KTy TSize) : g)
        cx1 = cTy skd cx
        sv = sVar (EType (KTy TSize) : g) Zero EHere AccTy
        sbound = sCon (aO sv (aO (case toShiftTy Zero k of Refl -> sortedShift0 (toDescTy k) sk) (nl (EType (KTy TSize) : g))))
        cx2 :: SortedCtx (ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero k)) : EType (KTy TSize) : g)
        cx2 = cSO sbound cx1
     in case sizeSubS h sig (ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero k)) : EType (KTy TSize) : g) cx2 pw dpw of
            SizeSubSorted sp _ ->
                SizeSubSorted
                    (sCon (aO (hkS h sig g cx i di) (aO sk (aO (hkS h sig g cx f df) (aO (hkS h sig g cx hh dh) (aO (sizeOrdS h sig g cx le dle) (aUU (sTail (sTail sp)) (nl g))))))))
                    (sCon (aO sk (aO (hkS h sig g cx hh dh) (nl g))))

-- | A typing judgment has a sorted expression and a sorted type.
tyS :: forall res. SortedHyp -> foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (e :: Expr) -> HasType sig g e res -> TyS g e res
tyS _ _ g cx (EVar x) (TyVar l) = case lookupSorted g l cx of
    SETerm s -> TyS (sVar g x l AccEx) s
tyS _ _ g cx (EVar x) (TyVarR l) = case lookupSorted g l cx of
    SERet s -> TyS (sVar g x l AccEx) s
tyS _ _ g cx (EVar x) (TyVarTR l) = case lookupSorted g l cx of
    SETypeR s -> TyS (sVar g x l AccEx) s
tyS _ _ g _ (EMatch _) TyMatch = TyS (k0 (clsList g)) (k0 (clsList g))
tyS _ _ g _ EMultOne TyMultOne = TyS (k0 (clsList g)) (k0 (clsList g))
tyS _ _ g _ EMultMany TyMultMany = TyS (k0 (clsList g)) (k0 (clsList g))
tyS h sig g cx (EMultMul p q) (TyMultMul dp dq) =
    TyS (sCon (aO (sj (tyS h sig g cx p dp)) (aO (sj (tyS h sig g cx q dq)) (nl g)))) (k0 (clsList g))
tyS _ _ g _ ESize0 TySize0 = TyS (k0 (clsList g)) (k0 (clsList g))
tyS h sig g cx (ESizeUp i) (TySizeUp d) = TyS (sCon (aO (sj (tyS h sig g cx i d)) (nl g))) (k0 (clsList g))
tyS h sig g cx (ESizeMax i j) (TySizeMax di dj) =
    TyS (sCon (aO (sj (tyS h sig g cx i di)) (aO (sj (tyS h sig g cx j dj)) (nl g)))) (k0 (clsList g))
tyS h sig g cx (ESizeFin i) (TySizeFin d) = TyS (sCon (aO (sj (tyS h sig g cx i d)) (nl g))) (k0 (clsList g))
tyS _ _ g _ ESizeInfty TySizeInfty = TyS (k0 (clsList g)) (k0 (clsList g))
tyS _ _ g _ (ELit _) TyLit = TyS (k0 (clsList g)) (k0 (clsList g))
tyS h sig g cx (ELam _ mp a e) (TyLam dmp da de _) =
    let smp = hkS h sig g cx mp dmp
        sa = hkS h sig g cx a da
     in case typeOfD sig (ETerm a : g) e de of
            Is b -> case tyS h sig (ETerm a : g) (cTm sa cx) e de of
                TyS se sb ->
                    TyS
                        (sCon (aO smp (aO sa (aU (sTail se) (nl g)))))
                        (sCon (aO (ttmU (clsList g)) (aO smp (aO sa (aO (lowerTySorted (clsList g) b (sTail sb)) (nl g))))))
tyS h sig g cx (ELamR tm vis mp a e) (TyLamR dmp da db de) =
    let smp = hkS h sig g cx mp dmp
        sa = hkS h sig g cx a da
        cx1 :: SortedCtx (ERet a : g)
        cx1 = cRe sa cx
     in case typeOfD sig (ERet a : g) e de of
            Is b -> case tyS h sig (ERet a : g) cx1 e de of
                TyS se _ ->
                    TyS
                        (sCon (aO smp (aO sa (aU (sTail se) (nl g)))))
                        (mkRetFunS (clsList g) tm vis mp a b smp sa (sTail (hkS h sig (ERet a : g) cx1 b db)))
tyS h sig g cx (EApp f e) (TyApp df de) = case tyS h sig g cx f df of
    TyS sf tf ->
        TyS
            (sCon (aO sf (aO (sj (tyS h sig g cx e de)) (nl g))))
            (argOneInv (argsHead (argsTail (argsTail (argsTail (sConInv tf))))))
tyS h sig g cx (EApp f e) (TyAppR df de) = case typeOfD sig g f df of
    Is (TPi _ _ _ _ b) -> case tyS h sig g cx f df of
        TyS sf tf -> case tyS h sig g cx e de of
            TyS se _ ->
                TyS
                    (sCon (aO sf (aO se (nl g))))
                    (instTmSorted (clsList g) b e (argUnderOneInv (argsHead (argsTail (argsTail (sConInv tf))))) se)
tyS h sig g cx (ETLam _ k e) (TyTLam dk db de) =
    let sk = wfkS h sig g cx k dk
        cx1 :: SortedCtx (EType k : g)
        cx1 = cTy sk cx
     in case typeOfD sig (EType k : g) e de of
            Is b -> case tyS h sig (EType k : g) cx1 e de of
                TyS se _ ->
                    TyS
                        (sCon (aO sk (aU (sTail se) (nl g))))
                        (sCon (aO (ttmU (clsList g)) (aO sk (aU (sTail (hkS h sig (EType k : g) cx1 b db)) (nl g)))))
tyS h sig g cx (ETApp e t) (TyTApp de dt) = case typeOfD sig g e de of
    Is (TAll _ _ _ b) -> case tyS h sig g cx e de of
        TyS se te ->
            let st = hkS h sig g cx t dt
             in TyS
                    (sCon (aO se (aO st (nl g))))
                    (instTySorted (clsList g) b t (argUnderOneInv (argsHead (argsTail (argsTail (sConInv te))))) st)
tyS h sig g cx (ECoLam t1 t2 e) (TyCoLam d1 d2 db de) =
    let s1 = hkS h sig g cx t1 d1
        s2 = hkS h sig g cx t2 d2
        cx1 :: SortedCtx (ECoer t1 t2 : g)
        cx1 = cCo s1 s2 cx
     in case typeOfD sig (ECoer t1 t2 : g) e de of
            Is b -> case tyS h sig (ECoer t1 t2 : g) cx1 e de of
                TyS se _ ->
                    TyS
                        (sCon (aO s1 (aO s2 (aU (sTail se) (nl g)))))
                        (sCon (aO s1 (aO s2 (aU (sTail (hkS h sig (ECoer t1 t2 : g) cx1 b db)) (nl g)))))
tyS h sig g cx (ECoLamR t1 t2 e) (TyCoLamR d1 d2 db de) =
    let s1 = hkS h sig g cx t1 d1
        s2 = hkS h sig g cx t2 d2
        cx1 :: SortedCtx (ECoerR t1 t2 : g)
        cx1 = cCoR s1 s2 cx
     in case typeOfD sig (ECoerR t1 t2 : g) e de of
            Is b -> case tyS h sig (ECoerR t1 t2 : g) cx1 e de of
                TyS se _ ->
                    TyS
                        (sCon (aO s1 (aO s2 (aU (sTail se) (nl g)))))
                        (sCon (aO s1 (aO s2 (aU (sTail (hkS h sig (ECoerR t1 t2 : g) cx1 b db)) (nl g)))))
tyS h sig g cx (EPack schema w e) (TyPack ds dw de) =
    let ss = hkS h sig g cx schema ds
     in TyS (sCon (aO ss (aO (hkS h sig g cx w dw) (aO (sj (tyS h sig g cx e de)) (nl g))))) ss
tyS h sig g cx (EUnpack mp schema@(TExists _ k b) p r body) (TyUnpack dmp _ ds dp db) = case ds of
    KExists wk hb ->
        let sk = wfkS h sig g cx k wk
            cx1 :: SortedCtx (EType k : g)
            cx1 = cTy sk cx
            sb = hkS h sig (EType k : g) cx1 b hb
         in case tyS h sig (ETerm b : EType k : g) (cTm sb cx1) body db of
                TyS sbody sbt -> case toShiftTy Zero (shiftTy Zero r) of
                    Refl -> case toShiftTy Zero r of
                        Refl ->
                            let sr = sortedUnshift Zero (toDescTy r) (sortedUnshift (Succ Zero) (shiftTm4 Zero (toDescTy r)) (sTail (sTail sbt)))
                             in TyS
                                    ( sCon
                                        ( aO
                                            (hkS h sig g cx mp dmp)
                                            (aO (hkS h sig g cx schema ds) (aO (sj (tyS h sig g cx p dp)) (aO sr (aUU (sTail (sTail sbody)) (nl g)))))
                                        )
                                    )
                                    sr
tyS h sig g cx (EPrivateField schema@(TExists _ _ b) orig cur) (TyPrivateField _ ds dorig dcur _) =
    let ss = hkS h sig g cx schema ds
        so = sj (tyS h sig g cx orig dorig)
     in TyS
            (sCon (aO ss (aO so (aO (sj (tyS h sig g cx cur dcur)) (nl g)))))
            (instTySorted (clsList g) b (THidden orig) (argUnderOneInv (argsHead (argsTail (sConInv ss)))) (sCon (aO so (nl g))))
tyS h sig g cx (EObservedCase schema@(TExists _ k b) orig cur r arms) (TyObservedCase (Is _) (Is _) ds dorig dcur _ _ _ rt da) = case ds of
    KExists wk hb ->
        let sk = wfkS h sig g cx k wk
            cx1 :: SortedCtx (EType k : g)
            cx1 = cTy sk cx
            sb = hkS h sig (EType k : g) cx1 b hb
            sr = rtS h sig g cx r rt
         in TyS
                ( sCon
                    ( aO
                        (hkS h sig g cx schema ds)
                        (aO (sj (tyS h sig g cx orig dorig)) (aO (sj (tyS h sig g cx cur dcur)) (aO sr (aUUM (tmsTail (tmsTail (altsS h sig (ETerm b : EType k : g) (cTm sb cx1) arms da))) (nl g)))))
                    )
                )
                sr
tyS h sig g cx (EObservedField schema@(TExists _ _ b) cur terminal) (TyObservedField obs dcur dterm _) = case tyS h sig g cx cur dcur of
    TyS scur tcur -> case tyS h sig g cx terminal dterm of
        TyS sterm _ -> case witnessOfPack terminal schema obs of
            Is w ->
                TyS
                    (sCon (aO tcur (aO scur (aO sterm (nl g)))))
                    (instTySorted (clsList g) b w (argUnderOneInv (argsHead (argsTail (sConInv tcur)))) (witnessS g terminal schema obs sterm tcur))
tyS h sig g cx (EUnpackNested schema@(TExists _ k1 (TExists _ k2 _)) pkg r arms) (TyUnpackNested (Is _) (Is _) ds dp _ _ rt da) = case ds of
    KExists wk1 hb1 -> case hb1 of
        KExists wk2 _ ->
            let sk1 = wfkS h sig g cx k1 wk1
                cx1 :: SortedCtx (EType k1 : g)
                cx1 = cTy sk1 cx
                sk2 = wfkS h sig (EType k1 : g) cx1 k2 wk2
                sr = rtS h sig g cx r rt
             in TyS
                    ( sCon
                        ( aO
                            (hkS h sig g cx schema ds)
                            (aO (sj (tyS h sig g cx pkg dp)) (aO sr (aUUM (tmsTail (tmsTail (altsS h sig (EType k2 : EType k1 : g) (cTy sk2 cx1) arms da))) (nl g))))
                        )
                    )
                    sr
tyS h sig g cx (EUnpackCase schema@(TExists _ k _) pkg r arms) (TyUnpackCase (Is _) (Is _) ds dp _ _ rt da) = case ds of
    KExists wk _ ->
        let sk = wfkS h sig g cx k wk
            sr = rtS h sig g cx r rt
         in TyS
                (sCon (aO (hkS h sig g cx schema ds) (aO (sj (tyS h sig g cx pkg dp)) (aO sr (aUM (tmsTail (altsS h sig (EType k : g) (cTy sk cx) arms da)) (nl g))))))
                sr
tyS h sig g cx (EUnpackPack mp schema@(TExists _ k b) w payload body) (TyUnpackPack dmp (Is r) dp db) = case dp of
    TyPack ds _ _ -> case ds of
        KExists wk hb ->
            let sk = wfkS h sig g cx k wk
                cx1 :: SortedCtx (EType k : g)
                cx1 = cTy sk cx
                sb = hkS h sig (EType k : g) cx1 b hb
                args = sConInv (sj (tyS h sig g cx (EPack schema w payload) dp))
                rest1 = argsTail args
                rest2 = argsTail rest1
             in case tyS h sig (ETerm b : EType k : g) (cTm sb cx1) body db of
                    TyS sbody sbt -> case toShiftTy Zero (shiftTy Zero r) of
                        Refl -> case toShiftTy Zero r of
                            Refl ->
                                let sr = sortedUnshift Zero (toDescTy r) (sortedUnshift (Succ Zero) (shiftTm4 Zero (toDescTy r)) (sTail (sTail sbt)))
                                 in TyS
                                        ( sCon
                                            ( aO
                                                (hkS h sig g cx mp dmp)
                                                ( aO
                                                    (argOneInv (argsHead args))
                                                    (aO (argOneInv (argsHead rest1)) (aO (argOneInv (argsHead rest2)) (aUU (sTail (sTail sbody)) (nl g))))
                                                )
                                            )
                                        )
                                        sr
tyS h sig g cx (ECoApp f co) (TyCoApp df dco) = case typeOfD sig g f df of
    Is (TCoArr _ _ b) -> case tyS h sig g cx f df of
        TyS sf tf ->
            let sco = hCo h dco
             in TyS
                    (sCon (aO sf (aO sco (nl g))))
                    (instCoSorted (clsList g) b co (argUnderOneInv (argsHead (argsTail (argsTail (sConInv tf))))) sco)
tyS h sig g cx (ECoAppR f co) (TyCoAppR df dco) = case typeOfD sig g f df of
    Is (TCoArrR _ _ b) -> case tyS h sig g cx f df of
        TyS sf tf ->
            let sco = hRCo h dco
             in TyS
                    (sCon (aO sf (aO sco (nl g))))
                    (instRCoSorted (clsList g) b co (argUnderOneInv (argsHead (argsTail (argsTail (sConInv tf))))) sco)
tyS h sig g cx (ECast e _) (TyCastPrim de dco) =
    TyS (sCon (aO (sj (tyS h sig g cx e de)) (aO (hCo h dco) (nl g)))) (k0 (clsList g))
tyS h sig g cx (ECast e co) (TyCast de dco dk) = case coEnds sig g co dco of
    Is2 _ t2 -> TyS (sCon (aO (sj (tyS h sig g cx e de)) (aO (hCo h dco) (nl g)))) (hkS h sig g cx t2 dk)
tyS h sig g cx (ECastR e _) (TyCastRPrim de dco) =
    TyS (sCon (aO (sj (tyS h sig g cx e de)) (aO (hRCo h dco) (nl g)))) (k0 (clsList g))
tyS h sig g cx (ECastR e rco) (TyCastR de dco dk) = case rcoEnds sig g rco dco of
    Is2 _ t2 -> TyS (sCon (aO (sj (tyS h sig g cx e de)) (aO (hRCo h dco) (nl g)))) (hkS h sig g cx t2 dk)
tyS h sig g cx (ESubMult e sc) (TySubMult de dsc) = case tyS h sig g cx e de of
    TyS se te -> case subMultS h sig g cx sc te dsc of
        SubMultSorted s t2 -> TyS (sCon (aO se (aO s (nl g)))) t2
tyS h sig g cx (ECon d _ ts _ xs kos es) (TyCon _ _ ka slotsOk) = case slotsS h sig g cx xs kos es slotsOk of
    SlotsSorted sx sk se ->
        let kts = kargsS h sig g cx ts ka
         in TyS (sCon (aM kts (aM sx (aM sk (aM se (nl g)))))) (tConAppS (clsList g) (TCon d) ts (k0 (clsList g)) kts)
tyS h sig g cx (ECaseMatch e r m u) (TyCaseMatch de rt dm du) =
    let sr = rtS h sig g cx r rt
     in TyS (sCon (aO (sj (tyS h sig g cx e de)) (aO sr (aO (sj (tyS h sig g cx m dm)) (aO (sj (tyS h sig g cx u du)) (nl g)))))) sr
tyS h sig g cx (ECaseLit e r _ arms def) (TyCaseLit de rt _ lb df) = case typeOfD sig g e de of
    Is (TPrim p) ->
        let sr = rtS h sig g cx r rt
            cx1 :: SortedCtx (ETerm (TPrim p) : g)
            cx1 = cTm (k0 (clsList g)) cx
         in TyS
                ( sCon
                    ( aO
                        (sj (tyS h sig g cx e de))
                        (aO sr (aUM (tmsTail (litS h sig (ETerm (TPrim p) : g) cx1 arms lb)) (aU (sTail (sj (tyS h sig (ETerm (TPrim p) : g) cx1 def df))) (nl g))))
                    )
                )
                sr
tyS h sig g cx (ECase q e r alts) (TyCase dq de _ _ rt da) =
    let sr = rtS h sig g cx r rt
     in TyS (sCon (aO (hkS h sig g cx q dq) (aO (sj (tyS h sig g cx e de)) (aO sr (aM (altsS h sig g cx alts da) (nl g)))))) sr
tyS h sig g cx (ECaseR q i e co r alts) (TyCaseR dq de di dco _ _ dr da) =
    let sr = hkS h sig g cx r dr
     in TyS
            ( sCon
                ( aO
                    (hkS h sig g cx q dq)
                    (aO (hkS h sig g cx i di) (aO (sj (tyS h sig g cx e de)) (aO (hCo h dco) (aO sr (aM (altsRS h sig g cx alts da) (nl g))))))
                )
            )
            sr
tyS h sig g cx (ELet mp a e b) (TyLet dmp da de db _ _) =
    let sa = hkS h sig g cx a da
     in case typeOfD sig (ETerm a : g) b db of
            Is r -> case tyS h sig (ETerm a : g) (cTm sa cx) b db of
                TyS sb sbt ->
                    TyS
                        (sCon (aO (hkS h sig g cx mp dmp) (aO sa (aO (sj (tyS h sig g cx e de)) (aU (sTail sb) (nl g))))))
                        (lowerTySorted (clsList g) r (sTail sbt))
tyS h sig g cx (EFix a e) (TyFix da de) =
    let sa = hkS h sig g cx a da
     in TyS (sCon (aO sa (aU (sTail (sj (tyS h sig (ETerm a : g) (cTm sa cx) e de))) (nl g)))) sa
tyS h sig g cx (EAbsurd r co) (TyAbsurd dco _ dr) =
    let sr = hkS h sig g cx r dr
     in TyS (sCon (aO sr (aO (hCo h dco) (nl g)))) sr
tyS h sig g cx (ESizeOrdLam p e) (TySizeOrdLam _ dp (Is r) dr de) =
    let sp = hkS h sig g cx p dp
     in TyS
            (sCon (aO sp (aU (sTail (sj (tyS h sig (ESizeOrd p : g) (cSO sp cx) e de))) (nl g))))
            (sCon (aO sp (aO (hkS h sig g cx r dr) (nl g))))
tyS h sig g cx (ESizeSubLam a b e) (TySizeSubLam da db (Is r) dr de) =
    let sa = hkS h sig g cx a da
        sb = hkS h sig g cx b db
     in TyS
            (sCon (aO sa (aO sb (aU (sTail (sj (tyS h sig (ESizeSub a b : g) (cSS sa sb cx) e de))) (nl g)))))
            (sCon (aO (sCon (aO sa (aO sb (nl g)))) (aO (hkS h sig g cx r dr) (nl g))))
tyS h sig g cx (ESizeOrdApp f ev) (TySizeOrdApp df dev) = case tyS h sig g cx f df of
    TyS sf tf -> TyS (sCon (aO sf (aO (sizeOrdS h sig g cx ev dev) (nl g)))) (argOneInv (argsHead (argsTail (sConInv tf))))
tyS h sig g cx (ESizeSubApp f sc) (TySizeSubApp df dsc) = case tyS h sig g cx f df of
    TyS sf tf -> case sizeSubS h sig g cx sc dsc of
        SizeSubSorted s _ -> TyS (sCon (aO sf (aO s (nl g)))) (argOneInv (argsHead (argsTail (sConInv tf))))
tyS h sig g cx (EDelay _ i f body) (TyDelay di df db) =
    let si = hkS h sig g cx i di
        sf = hkS h sig g cx f df
     in TyS (sCon (aO si (aO sf (aO (sj (tyS h sig g cx body db)) (nl g))))) (sCon (aO si (aO sf (nl g))))
tyS h sig g cx (EForce j ev d) (TyForce dd dj dev) = case tyS h sig g cx d dd of
    TyS sd td ->
        let sjj = hkS h sig g cx j dj
         in TyS
                (sCon (aO sjj (aO (sizeOrdS h sig g cx ev dev) (aO sd (nl g)))))
                (sCon (aO (argOneInv (argsHead (argsTail (sConInv td)))) (aO sjj (nl g))))
tyS h sig g cx (ECoerceSize e sc) (TyCoerceSize de dsc) = case sizeSubS h sig g cx sc dsc of
    SizeSubSorted s sb -> TyS (sCon (aO (sj (tyS h sig g cx e de)) (aO s (nl g)))) sb

-- | The fold gives the 'KernelSorted' record.
kernelSorted :: SortedHyp -> KernelSorted
kernelSorted h =
    KernelSorted
        (\sig g cx t d -> hkS h sig g cx t d)
        (\sig g cx e d -> sj (tyS h sig g cx e d))
        (\sig g cx k d -> wfkS h sig g cx k d)
        (\sig g cx e d -> case tyS h sig g cx e d of TyS _ st -> st)
