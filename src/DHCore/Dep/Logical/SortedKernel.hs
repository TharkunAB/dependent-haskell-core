{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Subject sortedness of typed syntax]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module folds the kernel judgments. Each function proves the sortedness of
the subject of one judgment:

> SortedIn g (toDescX x)

See Note [Sortedness of typed syntax] in "DHCore.Dep.Logical.SortedComb". The
structure follows "DHCore.Dep.Weaken": one case for each rule, with the same
explicit arguments. A premise in a larger context @en : g@ gives the
sortedness of the conclusion by 'sTail'. A premise in 'relCtx' @g@ is moved to
@g@ by 'relS': 'relEntry' keeps the class of each entry.

The coercion premises and the result types use the hypothesis 'SortedHyp'.
See Note [The SortedHyp record] in "DHCore.Dep.Logical.SortedKernelSpec".
Size evidence and sub-multiplicity coercions have folds of their own.
-}
module DHCore.Dep.Logical.SortedKernel (
    hkS (..),
    wfkS (..),
    tyS (..),
    kernelSorted (..),
) where

import DHCore.Dep.Context (Is (..), subMultEnds (..), typeOfD (..))
import DHCore.Dep.Desc (Arg4 (..), Tm4 (..), VarSort (..))
import DHCore.Dep.Logical.SortedComb
import DHCore.Dep.Logical.SortedId
import DHCore.Dep.Logical.SortedIdKernel (clsList (..), clsOf (..))
import DHCore.Dep.Logical.SortedKernelSpec
import DHCore.Dep.Sig (
    Is2 (..),
    Sig,
 )
import DHCore.Dep.Syntax
import DHCore.Dep.Syntax.Desc (toDescCo (..), toDescE (..), toDescEs (..), toDescK (..), toDescKCo (..), toDescRArgs (..), toDescRCo (..), toDescSizeOrd (..), toDescSizeSub (..), toDescSubMultCo (..), toDescTy (..), toDescTys (..))
import DHCore.Dep.Typing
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

-- | The arguments of a sorted constructor are sorted.
sConInv :: forall {tag} c cs (tg :: tag) (as :: List (Arg4 tag)). SortedL c cs (DCon tg as) -> SortedArgs c cs as
sConInv SortNil = SArgsNil
sConInv (SortCons (OccCon4 o) r) = SArgsCons o (sConInv r)

-- | The first field of sorted fields.
argsHead :: forall {tag} c cs (a :: Arg4 tag) as. SortedArgs c cs (a : as) -> SortedArg c cs a
argsHead SArgsNil = SArgNil
argsHead (SArgsCons (OccArgsCons4 o _) r) = SArgCons o (argsHead r)

-- | The other fields of sorted fields.
argsTail :: forall {tag} c cs (a :: Arg4 tag) as. SortedArgs c cs (a : as) -> SortedArgs c cs as
argsTail SArgsNil = SArgsNil
argsTail (SArgsCons (OccArgsCons4 _ os) r) = SArgsCons os (argsTail r)

-- | The term of a sorted field with one term.
argOneInv :: forall {tag} c cs (t :: Tm4 tag). SortedArg c cs (AOne t) -> SortedL c cs t
argOneInv SArgNil = SortNil
argOneInv (SArgCons (OccOne4 o) r) = SortCons o (argOneInv r)

-- | 'relEntry' keeps the class of an entry.
clsRelEntry :: foreach (en :: Entry) -> clsOf (relEntry en) :~: clsOf en
clsRelEntry (EType KType) = Refl
clsRelEntry (EType (KUnboxed _)) = Refl
clsRelEntry (EType (KTy _)) = Refl
clsRelEntry (EType (KFun _ _ _)) = Refl
clsRelEntry (EType (KCoFun _ _ _)) = Refl
clsRelEntry (ETerm _) = Refl
clsRelEntry (ERet _) = Refl
clsRelEntry (ETypeR _) = Refl
clsRelEntry (ECoer _ _) = Refl
clsRelEntry (ECoerR _ _) = Refl
clsRelEntry (ESizeOrd _) = Refl
clsRelEntry (ESizeSub _ _) = Refl

-- | 'relCtx' keeps the classes of a context.
clsRel :: foreach (g :: List Entry) -> clsList (relCtx g) :~: clsList g
clsRel [] = Refl
clsRel (en : g) = case clsRelEntry en of
    Refl -> case clsRel g of
        Refl -> Refl

-- | Sortedness in 'relCtx' @g@ is sortedness in @g@.
relS :: forall {tag} (t :: Tm4 tag). foreach (g :: List Entry) -> SortedIn (relCtx g) t -> SortedIn g t
relS g s = case clsRel g of
    Refl -> s

-- | The hypotheses, one by one.
hCo :: SortedHyp -> CoHas sig g co t1 t2 -> SortedIn g (toDescCo co)
hCo (SortedHyp f _ _ _) d = f d

hRCo :: SortedHyp -> RCoHas sig g r t1 t2 -> SortedIn g (toDescRCo r)
hRCo (SortedHyp _ f _ _) d = f d

hKCo :: SortedHyp -> KCoHas sig g kco k1 k2 -> SortedIn g (toDescKCo kco)
hKCo (SortedHyp _ _ f _) d = f d

hTy :: SortedHyp -> HasType sig g e a -> SortedIn g (toDescTy a)
hTy (SortedHyp _ _ _ f) d = f d

-- | A well-formed kind is sorted.
wfkS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) (k :: Kind) -> WfKind sig g k -> SortedIn g (toDescK k)
wfkS _ _ g KType WfKType = k0 (clsList g)
wfkS _ _ g (KTy _) WfKPrimIndex = sCon (aO (k0 (clsList g)) (argsNil (clsList g)))
wfkS h sig g (KTy a) (WfKTy d) = sCon (aO (hkS h sig g a d) (argsNil (clsList g)))
wfkS h sig g (KFun m k1 k2) (WfKFun dm d1 d2 _) =
    sCon (aO (hkS h sig g m dm) (aO (wfkS h sig g k1 d1) (aU (sTail (wfkS h sig (EType k1 : g) k2 d2)) (argsNil (clsList g)))))
wfkS h sig g (KCoFun t1 t2 k) (WfKCoFun d1 d2 dk _) =
    sCon (aO (hkS h sig g t1 d1) (aO (hkS h sig g t2 d2) (aU (sTail (wfkS h sig (ECoer t1 t2 : g) k dk)) (argsNil (clsList g)))))

-- | A kinding judgment has a sorted type.
hkS :: forall k. SortedHyp -> foreach (sig :: Sig) (g :: List Entry) (t :: Ty) -> HasKind sig g t k -> SortedIn g (toDescTy t)
hkS _ _ g (TVar x) (KVarT l) = sVar g x l AccTy
hkS _ _ g (TVar x) (KVarTR l) = sVar g x l AccTy
hkS _ _ g (TVar x) (KVarR l) = sVar g x l AccTy
hkS _ _ g (TVar x) (KVarO l) = sVar g x l AccTy
hkS h sig g (THidden p) (KHidden _ d) = sCon (aO (relS g (tyS h sig (relCtx g) p d)) (argsNil (clsList g)))
hkS h sig g (TFam _ args) (KFamily _ ka) = sCon (aM (kargsS h sig g args ka) (argsNil (clsList g)))
hkS _ _ g (TPrim _) KPrim = k0 (clsList g)
hkS h sig g (TArr _ m mp a _) (KArrPrim dm dmp da) =
    sCon (aO (hkS h sig g m dm) (aO (hkS h sig g mp dmp) (aO (hkS h sig g a da) (aO (k0 (clsList g)) (argsNil (clsList g))))))
hkS _ _ g TMatchability KMatchability = k0 (clsList g)
hkS _ _ g TMultiplicity KMultiplicity = k0 (clsList g)
hkS _ _ g TMultOne KMultOne = k0 (clsList g)
hkS _ _ g TMultMany KMultMany = k0 (clsList g)
hkS h sig g (TMultMul p q) (KMultMul dp dq) = sCon (aO (hkS h sig g p dp) (aO (hkS h sig g q dq) (argsNil (clsList g))))
hkS _ _ g TSize KSize = k0 (clsList g)
hkS _ _ g TExtSize KExtSize = k0 (clsList g)
hkS _ _ g TSize0 KSize0 = k0 (clsList g)
hkS h sig g (TSizeUp i) (KSizeUp di) = sCon (aO (hkS h sig g i di) (argsNil (clsList g)))
hkS h sig g (TSizeMax i j) (KSizeMax di dj) = sCon (aO (hkS h sig g i di) (aO (hkS h sig g j dj) (argsNil (clsList g))))
hkS h sig g (TSizeFin i) (KSizeFin di) = sCon (aO (hkS h sig g i di) (argsNil (clsList g)))
hkS _ _ g TSizeInfty KSizeInfty = k0 (clsList g)
hkS h sig g (TSizeLt _ i j) (KSizeLt di dj) = sCon (aO (hkS h sig g i di) (aO (hkS h sig g j dj) (argsNil (clsList g))))
hkS h sig g (TSizeLe _ i j) (KSizeLe di dj) = sCon (aO (hkS h sig g i di) (aO (hkS h sig g j dj) (argsNil (clsList g))))
hkS h sig g (TSizeSub a b) (KSizeSub da db) = sCon (aO (hkS h sig g a da) (aO (hkS h sig g b db) (argsNil (clsList g))))
hkS h sig g (TDelayed _ i f) (KDelayed di df) = sCon (aO (hkS h sig g i di) (aO (hkS h sig g f df) (argsNil (clsList g))))
hkS h sig g (TSizeArr p b) (KSizeArr dp db) = sCon (aO (hkS h sig g p dp) (aO (hkS h sig g b db) (argsNil (clsList g))))
hkS h sig g (TArr _ m mp a b) (KArr dm dmp da db) =
    sCon (aO (hkS h sig g m dm) (aO (hkS h sig g mp dmp) (aO (hkS h sig g a da) (aO (hkS h sig g b db) (argsNil (clsList g))))))
hkS h sig g (TAll _ m k b) (KAll dm dk db) =
    sCon (aO (hkS h sig g m dm) (aO (wfkS h sig g k dk) (aU (sTail (hkS h sig (EType k : g) b db)) (argsNil (clsList g)))))
hkS h sig g (TExists _ k b) (KExists dk db) =
    sCon (aO (wfkS h sig g k dk) (aU (sTail (hkS h sig (EType k : g) b db)) (argsNil (clsList g))))
hkS h sig g (TPi _ _ mp a b) (KPi Refl dmp da db) =
    sCon (aO (hkS h sig g mp dmp) (aO (hkS h sig g a da) (aU (sTail (hkS h sig (ERet a : g) b db)) (argsNil (clsList g)))))
hkS h sig g (TCoArr t1 t2 b) (KCoArr d1 d2 db) =
    sCon (aO (hkS h sig g t1 d1) (aO (hkS h sig g t2 d2) (aU (sTail (hkS h sig (ECoer t1 t2 : g) b db)) (argsNil (clsList g)))))
hkS h sig g (TCoArrR t1 t2 b) (KCoArrR d1 d2 db) =
    sCon (aO (hkS h sig g t1 d1) (aO (hkS h sig g t2 d2) (aU (sTail (hkS h sig (ECoerR t1 t2 : g) b db)) (argsNil (clsList g)))))
hkS _ _ g (TCon _) (KCon _) = k0 (clsList g)
hkS h sig g (TApp f a) (KApp df da _) = sCon (aO (hkS h sig g f df) (aO (hkS h sig g a da) (argsNil (clsList g))))
hkS h sig g (TCApp f _) (KCApp df dco _) = sCon (aO (hkS h sig g f df) (aO (relS g (hCo h dco)) (argsNil (clsList g))))
hkS h sig g (TCast t _) (KCast _ dt dkco) = sCon (aO (hkS h sig g t dt) (aO (hKCo h dkco) (argsNil (clsList g))))
hkS h sig g (TPro _ _ ts fs) (KPro _ ka _ _ kf) = sCon (aM (kargsS h sig g ts ka) (aM (kfieldsS h sig g fs kf) (argsNil (clsList g))))
hkS h sig g (TTm e) (KTm d _) = sCon (aO (relS g (tyS h sig (relCtx g) e d)) (argsNil (clsList g)))

-- | The arguments of a datatype are sorted.
kargsS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) (ts :: List Ty) -> KArgs sig g ts ks env -> SortedTms Zero (clsList g) (toDescTys ts)
kargsS _ _ g [] KArgsNil = tmsNil (clsList g)
kargsS h sig g (t : ts) (KArgsCons d r) = tmsCons (hkS h sig g t d) (kargsS h sig g ts r)

-- | The index terms of a promoted constructor are sorted.
kfieldsS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) (fs :: List Ty) -> KFields sig g fs fts env -> SortedTms Zero (clsList g) (toDescTys fs)
kfieldsS _ _ g [] KFieldsNil = tmsNil (clsList g)
kfieldsS h sig g (t : fs) (KFieldsCons d r) = tmsCons (hkS h sig g t d) (kfieldsS h sig g fs r)

-- | A runtime type is sorted.
rtS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) (t :: Ty) -> RuntimeType sig g t -> SortedIn g (toDescTy t)
rtS h sig g t (LiftedResult d) = hkS h sig g t d
rtS _ _ g (TPrim _) PrimitiveResult = k0 (clsList g)

-- | The alternatives of a literal match are sorted.
litS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) (es :: List Expr) -> LitBranches sig g ks es t -> SortedTms Zero (clsList g) (toDescEs es)
litS _ _ g [] LBNil = tmsNil (clsList g)
litS h sig g (e : es) (LBCons d r) = tmsCons (tyS h sig g e d) (litS h sig g es r)

-- | The alternatives of an ordinary match are sorted.
altsS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) -> AltsOk sig g q alts cs ts r -> SortedTms Zero (clsList g) (toDescEs alts)
altsS _ _ g [] AltsNil = tmsNil (clsList g)
altsS h sig g (alt : alts) (AltsCons _ d r) = tmsCons (tyS h sig g alt d) (altsS h sig g alts r)

-- | The alternatives of a retained match are sorted.
altsRS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) -> AltsROk sig g q alts cs ts i d j r -> SortedTms Zero (clsList g) (toDescEs alts)
altsRS _ _ g [] AltsRNil = tmsNil (clsList g)
altsRS h sig g (alt : alts) (AltsRCons _ _ d r) = tmsCons (tyS h sig g alt d) (altsRS h sig g alts r)

-- | The slots of a constructor are sorted.
data SlotsSorted g xs kos es where
    SlotsSorted ::
        SortedTms Zero (clsList g) (toDescTys xs) ->
        SortedTms Zero (clsList g) (toDescRArgs kos) ->
        SortedTms Zero (clsList g) (toDescEs es) ->
        SlotsSorted g xs kos es

slotsS ::
    SortedHyp ->
    foreach (sig :: Sig) (g :: List Entry) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    SlotsSorted g xs kos es
slotsS _ _ g [] [] [] SlotsNil = SlotsSorted (tmsNil (clsList g)) (tmsNil (clsList g)) (tmsNil (clsList g))
slotsS h sig g (x : xs) kos es (SlotsEx d r) = case slotsS h sig g xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted (tmsCons (hkS h sig g x d) sx) sk se
slotsS h sig g xs (RANom _ : kos) es (SlotsEq d r) = case slotsS h sig g xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted sx (tmsCons (sCon (aO (hCo h d) (argsNil (clsList g)))) sk) se
slotsS h sig g xs (RARep _ : kos) es (SlotsEqR d r) = case slotsS h sig g xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted sx (tmsCons (sCon (aO (hRCo h d) (argsNil (clsList g)))) sk) se
slotsS h sig g xs kos (e : es) (SlotsPrim d r) = case slotsS h sig g xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted sx sk (tmsCons (tyS h sig g e d) se)
slotsS h sig g xs (RASizeOrd ev : kos) es (SlotsSizeOrd d r) = case slotsS h sig g xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted sx (tmsCons (sCon (aO (sizeOrdS h sig g ev d) (argsNil (clsList g)))) sk) se
slotsS h sig g xs kos (e : es) (SlotsField d r) = case slotsS h sig g xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted sx sk (tmsCons (tyS h sig g e d) se)

-- | A sub-multiplicity coercion and its right type are sorted.
data SubMultSorted g sc t2 where
    SubMultSorted :: SortedIn g (toDescSubMultCo sc) -> SortedIn g (toDescTy t2) -> SubMultSorted g sc t2

{- | A sub-multiplicity coercion is sorted, given the left type. A reflexive
coercion has no kinding premise, so the left type comes from the caller.
-}
subMultS ::
    SortedHyp ->
    foreach (sig :: Sig) (g :: List Entry) (sc :: SubMultCo) ->
    SortedIn g (toDescTy t1) ->
    SubMultHas sig g sc t1 t2 ->
    SubMultSorted g sc t2
subMultS _ _ g (SMCoRefl _) s1 SMRefl = SubMultSorted (sCon (aO s1 (argsNil (clsList g)))) s1
subMultS h sig g (SMCoOne _ mf w a b) _ (SMOne km kw ka kb) =
    let smf = hkS h sig g mf km
        sw = hkS h sig g w kw
        sa = hkS h sig g a ka
        sb = rtS h sig g b kb
     in SubMultSorted
            (sCon (aO smf (aO sw (aO sa (aO sb (argsNil (clsList g)))))))
            (sCon (aO smf (aO sw (aO sa (aO sb (argsNil (clsList g)))))))
subMultS h sig g (SMCoArr _ mf mp sc1 sc2) _ (SMArr km kpi ka1 ka2 kb1 kb2 d1 d2) = case subMultEnds sig g sc1 d1 of
    Is2 a2 a1 -> case subMultEnds sig g sc2 d2 of
        Is2 b1 b2 -> case subMultS h sig g sc1 (hkS h sig g a2 ka2) d1 of
            SubMultSorted s1 _ -> case subMultS h sig g sc2 (rtS h sig g b1 kb1) d2 of
                SubMultSorted s2 _ ->
                    let smf = hkS h sig g mf km
                        smp = hkS h sig g mp kpi
                     in SubMultSorted
                            (sCon (aO smf (aO smp (aO s1 (aO s2 (argsNil (clsList g)))))))
                            (sCon (aO smf (aO smp (aO (hkS h sig g a2 ka2) (aO (rtS h sig g b2 kb2) (argsNil (clsList g)))))))
subMultS h sig g (SMCoAll _ mf k sc) _ (SMAll km wk kb1 kb2 d) = case subMultEnds sig (EType k : g) sc d of
    Is2 b1 b2 -> case subMultS h sig (EType k : g) sc (hkS h sig (EType k : g) b1 kb1) d of
        SubMultSorted s _ ->
            let smf = hkS h sig g mf km
                sk = wfkS h sig g k wk
             in SubMultSorted
                    (sCon (aO smf (aO sk (aU (sTail s) (argsNil (clsList g))))))
                    (sCon (aO smf (aO sk (aU (sTail (hkS h sig (EType k : g) b2 kb2)) (argsNil (clsList g))))))
subMultS h sig g (SMCoPi _ _ mp a sc) _ (SMPi Refl Refl kmp ka kb1 kb2 d) = case subMultEnds sig (ERet a : g) sc d of
    Is2 b1 b2 -> case subMultS h sig (ERet a : g) sc (hkS h sig (ERet a : g) b1 kb1) d of
        SubMultSorted s _ ->
            let smp = hkS h sig g mp kmp
                sa = hkS h sig g a ka
             in SubMultSorted
                    (sCon (aO smp (aO sa (aU (sTail s) (argsNil (clsList g))))))
                    (sCon (aO smp (aO sa (aU (sTail (hkS h sig (ERet a : g) b2 kb2)) (argsNil (clsList g))))))
subMultS h sig g (SMCoTrans c1 c2) s1 (SMTrans d1 d2) = case subMultEnds sig g c1 d1 of
    Is2 _ _ -> case subMultS h sig g c1 s1 d1 of
        SubMultSorted sc1 s2 -> case subMultS h sig g c2 s2 d2 of
            SubMultSorted sc2 s3 -> SubMultSorted (sCon (aO sc1 (aO sc2 (argsNil (clsList g))))) s3

-- | Size ordering evidence is sorted.
sizeOrdS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) (ev :: SizeOrdEv) -> SizeOrdHas sig g ev p -> SortedIn g (toDescSizeOrd ev)
sizeOrdS _ _ g (SOrdVar x) (SO_Var l) = sVar g x l AccSzO
sizeOrdS h sig g (SOrdCast ev _ _) (SO_CastLt d c1 c2 _ _) = sCon (aO (sizeOrdS h sig g ev d) (aO (hCo h c1) (aO (hCo h c2) (argsNil (clsList g)))))
sizeOrdS h sig g (SOrdCast ev _ _) (SO_CastLe d c1 c2 _ _) = sCon (aO (sizeOrdS h sig g ev d) (aO (hCo h c1) (aO (hCo h c2) (argsNil (clsList g)))))
sizeOrdS h sig g (SOrdReflLe _ i) (SO_ReflLe d) = sCon (aO (hkS h sig g i d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdZeroLe i) (SO_ZeroLe d) = sCon (aO (hkS h sig g i d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdUpLt i) (SO_UpLt d) = sCon (aO (hkS h sig g i d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdTransLe _ e1 e2) (SO_TransLe d1 d2) = sCon (aO (sizeOrdS h sig g e1 d1) (aO (sizeOrdS h sig g e2 d2) (argsNil (clsList g))))
sizeOrdS h sig g (SOrdTransLt _ e1 e2) (SO_TransLt d1 d2) = sCon (aO (sizeOrdS h sig g e1 d1) (aO (sizeOrdS h sig g e2 d2) (argsNil (clsList g))))
sizeOrdS h sig g (SOrdTransLtLe _ e1 e2) (SO_TransLtLe d1 d2) = sCon (aO (sizeOrdS h sig g e1 d1) (aO (sizeOrdS h sig g e2 d2) (argsNil (clsList g))))
sizeOrdS h sig g (SOrdTransLeLt _ e1 e2) (SO_TransLeLt d1 d2) = sCon (aO (sizeOrdS h sig g e1 d1) (aO (sizeOrdS h sig g e2 d2) (argsNil (clsList g))))
sizeOrdS h sig g (SOrdLtToLe e) (SO_LtToLe d) = sCon (aO (sizeOrdS h sig g e d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdUpMonoLe e) (SO_UpMonoLe d) = sCon (aO (sizeOrdS h sig g e d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdUpMonoLt e) (SO_UpMonoLt d) = sCon (aO (sizeOrdS h sig g e d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdLtUp e) (SO_LtUp d) = sCon (aO (sizeOrdS h sig g e d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdUpLe e) (SO_UpLe d) = sCon (aO (sizeOrdS h sig g e d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdMaxL i j) (SO_MaxL di dj) = sCon (aO (hkS h sig g i di) (aO (hkS h sig g j dj) (argsNil (clsList g))))
sizeOrdS h sig g (SOrdMaxR i j) (SO_MaxR di dj) = sCon (aO (hkS h sig g i di) (aO (hkS h sig g j dj) (argsNil (clsList g))))
sizeOrdS h sig g (SOrdMaxLubLe e1 e2) (SO_MaxLubLe d1 d2) = sCon (aO (sizeOrdS h sig g e1 d1) (aO (sizeOrdS h sig g e2 d2) (argsNil (clsList g))))
sizeOrdS h sig g (SOrdMaxLubLt _ e1 e2) (SO_MaxLubLt d1 d2) = sCon (aO (sizeOrdS h sig g e1 d1) (aO (sizeOrdS h sig g e2 d2) (argsNil (clsList g))))
sizeOrdS h sig g (SOrdFinInf i) (SO_FinInf d) = sCon (aO (hkS h sig g i d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdLeInf x) (SO_LeInf d) = sCon (aO (hkS h sig g x d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdExtZeroLe x) (SO_ExtZeroLe d) = sCon (aO (hkS h sig g x d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdFinMonoLe e) (SO_FinMonoLe d) = sCon (aO (sizeOrdS h sig g e d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdFinUnpackLe e) (SO_FinUnpackLe d) = sCon (aO (sizeOrdS h sig g e d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdFinLt e) (SO_FinLt d) = sCon (aO (sizeOrdS h sig g e d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdFinUnpackLt e) (SO_FinUnpackLt d) = sCon (aO (sizeOrdS h sig g e d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdExtLtToLe e) (SO_ExtLtToLe d) = sCon (aO (sizeOrdS h sig g e d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdExtUpLe e) (SO_ExtUpLe d) = sCon (aO (sizeOrdS h sig g e d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdExtLtToUpLe e) (SO_ExtLtToUpLe d) = sCon (aO (sizeOrdS h sig g e d) (argsNil (clsList g)))
sizeOrdS h sig g (SOrdExtMaxLubLe e1 e2) (SO_ExtMaxLubLe d1 d2) = sCon (aO (sizeOrdS h sig g e1 d1) (aO (sizeOrdS h sig g e2 d2) (argsNil (clsList g))))

-- | Size subtyping evidence is sorted.
sizeSubS :: SortedHyp -> foreach (sig :: Sig) (g :: List Entry) (sc :: SizeSubEv) -> SizeSubHas sig g sc a b -> SortedIn g (toDescSizeSub sc)
sizeSubS _ _ g (SSubVar x) (SSubVarEv l) = sVar g x l AccSzS
sizeSubS h sig g (SubCast sc _) (SSubCast d dco _ _ _) = sCon (aO (sizeSubS h sig g sc d) (aO (hCo h dco) (argsNil (clsList g))))
sizeSubS h sig g (SubRefl a) (SSubRefl d) = sCon (aO (hkS h sig g a d) (argsNil (clsList g)))
sizeSubS h sig g (SubTrans s1 s2) (SSubTrans d1 d2) = sCon (aO (sizeSubS h sig g s1 d1) (aO (sizeSubS h sig g s2 d2) (argsNil (clsList g))))
sizeSubS h sig g (SubFun _ mf mp s1 s2) (SSubFun dmf dmp _ _ _ _ d1 d2) =
    sCon (aO (hkS h sig g mf dmf) (aO (hkS h sig g mp dmp) (aO (sizeSubS h sig g s1 d1) (aO (sizeSubS h sig g s2 d2) (argsNil (clsList g))))))
sizeSubS h sig g (SubDelay s i k f hh le pw) (SSubDelay di dk df dh dle dpw) =
    let sp = sizeSubS h sig (ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero k)) : EType (KTy TSize) : g) pw dpw
     in sCon (aO (hkS h sig g i di) (aO (hkS h sig g k dk) (aO (hkS h sig g f df) (aO (hkS h sig g hh dh) (aO (sizeOrdS h sig g le dle) (aUU (sTail (sTail sp)) (argsNil (clsList g))))))))

-- | A typing judgment has a sorted expression.
tyS :: forall a. SortedHyp -> foreach (sig :: Sig) (g :: List Entry) (e :: Expr) -> HasType sig g e a -> SortedIn g (toDescE e)
tyS _ _ g (EVar x) (TyVar l) = sVar g x l AccEx
tyS _ _ g (EVar x) (TyVarR l) = sVar g x l AccEx
tyS _ _ g (EVar x) (TyVarTR l) = sVar g x l AccEx
tyS _ _ g (EMatch _) TyMatch = k0 (clsList g)
tyS _ _ g EMultOne TyMultOne = k0 (clsList g)
tyS _ _ g EMultMany TyMultMany = k0 (clsList g)
tyS h sig g (EMultMul p q) (TyMultMul dp dq) = sCon (aO (tyS h sig g p dp) (aO (tyS h sig g q dq) (argsNil (clsList g))))
tyS _ _ g ESize0 TySize0 = k0 (clsList g)
tyS h sig g (ESizeUp i) (TySizeUp d) = sCon (aO (tyS h sig g i d) (argsNil (clsList g)))
tyS h sig g (ESizeMax i j) (TySizeMax di dj) = sCon (aO (tyS h sig g i di) (aO (tyS h sig g j dj) (argsNil (clsList g))))
tyS h sig g (ESizeFin i) (TySizeFin d) = sCon (aO (tyS h sig g i d) (argsNil (clsList g)))
tyS _ _ g ESizeInfty TySizeInfty = k0 (clsList g)
tyS _ _ g (ELit _) TyLit = k0 (clsList g)
tyS h sig g (ELam _ mp a e) (TyLam dmp da de _) =
    sCon (aO (hkS h sig g mp dmp) (aO (hkS h sig g a da) (aU (sTail (tyS h sig (ETerm a : g) e de)) (argsNil (clsList g)))))
tyS h sig g (ELamR _ _ mp a e) (TyLamR dmp da _ de) =
    sCon (aO (hkS h sig g mp dmp) (aO (hkS h sig g a da) (aU (sTail (tyS h sig (ERet a : g) e de)) (argsNil (clsList g)))))
tyS h sig g (EApp f e) (TyApp df de) = sCon (aO (tyS h sig g f df) (aO (tyS h sig g e de) (argsNil (clsList g))))
tyS h sig g (EApp f e) (TyAppR df de) = sCon (aO (tyS h sig g f df) (aO (tyS h sig g e de) (argsNil (clsList g))))
tyS h sig g (ETLam _ k e) (TyTLam dk _ de) = sCon (aO (wfkS h sig g k dk) (aU (sTail (tyS h sig (EType k : g) e de)) (argsNil (clsList g))))
tyS h sig g (ETApp e t) (TyTApp de dt) = sCon (aO (tyS h sig g e de) (aO (hkS h sig g t dt) (argsNil (clsList g))))
tyS h sig g (ECoLam t1 t2 e) (TyCoLam d1 d2 _ de) =
    sCon (aO (hkS h sig g t1 d1) (aO (hkS h sig g t2 d2) (aU (sTail (tyS h sig (ECoer t1 t2 : g) e de)) (argsNil (clsList g)))))
tyS h sig g (ECoLamR t1 t2 e) (TyCoLamR d1 d2 _ de) =
    sCon (aO (hkS h sig g t1 d1) (aO (hkS h sig g t2 d2) (aU (sTail (tyS h sig (ECoerR t1 t2 : g) e de)) (argsNil (clsList g)))))
tyS h sig g (EPack schema w e) (TyPack ds dw de) =
    sCon (aO (hkS h sig g schema ds) (aO (hkS h sig g w dw) (aO (tyS h sig g e de) (argsNil (clsList g)))))
tyS h sig g (EUnpack mp schema@(TExists _ k b) p r body) d@(TyUnpack dmp _ ds dp db) =
    sCon (aO (hkS h sig g mp dmp) (aO (hkS h sig g schema ds) (aO (tyS h sig g p dp) (aO (hTy h d) (aUU (sTail (sTail (tyS h sig (ETerm b : EType k : g) body db))) (argsNil (clsList g)))))))
tyS h sig g (EPrivateField schema orig cur) (TyPrivateField _ ds dorig dcur _) =
    sCon (aO (hkS h sig g schema ds) (aO (tyS h sig g orig dorig) (aO (tyS h sig g cur dcur) (argsNil (clsList g)))))
tyS h sig g (EObservedCase schema@(TExists _ k b) orig cur r arms) (TyObservedCase (Is _) (Is _) ds dorig dcur _ _ _ rt da) =
    sCon (aO (hkS h sig g schema ds) (aO (tyS h sig g orig dorig) (aO (tyS h sig g cur dcur) (aO (rtS h sig g r rt) (aUUM (tmsTail (tmsTail (altsS h sig (ETerm b : EType k : g) arms da))) (argsNil (clsList g)))))))
tyS h sig g (EObservedField _ cur terminal) (TyObservedField _ dcur dterm _) =
    sCon (aO (hTy h dcur) (aO (tyS h sig g cur dcur) (aO (tyS h sig g terminal dterm) (argsNil (clsList g)))))
tyS h sig g (EUnpackNested schema@(TExists _ k1 (TExists _ k2 _)) pkg r arms) (TyUnpackNested (Is _) (Is _) ds dp _ _ rt da) =
    sCon (aO (hkS h sig g schema ds) (aO (tyS h sig g pkg dp) (aO (rtS h sig g r rt) (aUUM (tmsTail (tmsTail (altsS h sig (EType k2 : EType k1 : g) arms da))) (argsNil (clsList g))))))
tyS h sig g (EUnpackCase schema@(TExists _ k _) pkg r arms) (TyUnpackCase (Is _) (Is _) ds dp _ _ rt da) =
    sCon (aO (hkS h sig g schema ds) (aO (tyS h sig g pkg dp) (aO (rtS h sig g r rt) (aUM (tmsTail (altsS h sig (EType k : g) arms da)) (argsNil (clsList g))))))
tyS h sig g (EUnpackPack mp schema@(TExists _ k b) w payload body) d@(TyUnpackPack dmp (Is _) dp db) =
    let args = sConInv (tyS h sig g (EPack schema w payload) dp)
        rest1 = argsTail args
        rest2 = argsTail rest1
     in sCon
            ( aO
                (hkS h sig g mp dmp)
                ( aO
                    (argOneInv (argsHead args))
                    ( aO
                        (argOneInv (argsHead rest1))
                        (aO (argOneInv (argsHead rest2)) (aUU (sTail (sTail (tyS h sig (ETerm b : EType k : g) body db))) (argsNil (clsList g))))
                    )
                )
            )
tyS h sig g (ECoApp f co) (TyCoApp df dco) = sCon (aO (tyS h sig g f df) (aO (hCo h dco) (argsNil (clsList g))))
tyS h sig g (ECoAppR f co) (TyCoAppR df dco) = sCon (aO (tyS h sig g f df) (aO (hRCo h dco) (argsNil (clsList g))))
tyS h sig g (ECast e _) (TyCastPrim de dco) = sCon (aO (tyS h sig g e de) (aO (hCo h dco) (argsNil (clsList g))))
tyS h sig g (ECast e _) (TyCast de dco _) = sCon (aO (tyS h sig g e de) (aO (hCo h dco) (argsNil (clsList g))))
tyS h sig g (ECastR e _) (TyCastRPrim de dco) = sCon (aO (tyS h sig g e de) (aO (hRCo h dco) (argsNil (clsList g))))
tyS h sig g (ECastR e _) (TyCastR de dco _) = sCon (aO (tyS h sig g e de) (aO (hRCo h dco) (argsNil (clsList g))))
tyS h sig g (ESubMult e sc) (TySubMult de dsc) = case subMultS h sig g sc (hTy h de) dsc of
    SubMultSorted s _ -> sCon (aO (tyS h sig g e de) (aO s (argsNil (clsList g))))
tyS h sig g (ECon _ _ ts _ xs kos es) (TyCon _ _ ka slotsOk) = case slotsS h sig g xs kos es slotsOk of
    SlotsSorted sx sk se -> sCon (aM (kargsS h sig g ts ka) (aM sx (aM sk (aM se (argsNil (clsList g))))))
tyS h sig g (ECaseMatch e r m u) (TyCaseMatch de rt dm du) =
    sCon (aO (tyS h sig g e de) (aO (rtS h sig g r rt) (aO (tyS h sig g m dm) (aO (tyS h sig g u du) (argsNil (clsList g))))))
tyS h sig g (ECaseLit e r _ arms def) (TyCaseLit de rt _ lb df) = case typeOfD sig g e de of
    Is (TPrim p) ->
        sCon (aO (tyS h sig g e de) (aO (rtS h sig g r rt) (aUM (tmsTail (litS h sig (ETerm (TPrim p) : g) arms lb)) (aU (sTail (tyS h sig (ETerm (TPrim p) : g) def df)) (argsNil (clsList g))))))
tyS h sig g (ECase q e r alts) (TyCase dq de _ _ rt da) =
    sCon (aO (hkS h sig g q dq) (aO (tyS h sig g e de) (aO (rtS h sig g r rt) (aM (altsS h sig g alts da) (argsNil (clsList g))))))
tyS h sig g (ECaseR q i e co r alts) (TyCaseR dq de di dco _ _ dr da) =
    sCon (aO (hkS h sig g q dq) (aO (hkS h sig g i di) (aO (tyS h sig g e de) (aO (hCo h dco) (aO (hkS h sig g r dr) (aM (altsRS h sig g alts da) (argsNil (clsList g))))))))
tyS h sig g (ELet mp a e b) (TyLet dmp da de db _ _) =
    sCon (aO (hkS h sig g mp dmp) (aO (hkS h sig g a da) (aO (tyS h sig g e de) (aU (sTail (tyS h sig (ETerm a : g) b db)) (argsNil (clsList g))))))
tyS h sig g (EFix a e) (TyFix da de) = sCon (aO (hkS h sig g a da) (aU (sTail (tyS h sig (ETerm a : g) e de)) (argsNil (clsList g))))
tyS h sig g (EAbsurd r co) (TyAbsurd dco _ dr) = sCon (aO (hkS h sig g r dr) (aO (hCo h dco) (argsNil (clsList g))))
tyS h sig g (ESizeOrdLam p e) (TySizeOrdLam _ dp _ _ de) =
    sCon (aO (hkS h sig g p dp) (aU (sTail (tyS h sig (ESizeOrd p : g) e de)) (argsNil (clsList g))))
tyS h sig g (ESizeSubLam a b e) (TySizeSubLam da db _ _ de) =
    sCon (aO (hkS h sig g a da) (aO (hkS h sig g b db) (aU (sTail (tyS h sig (ESizeSub a b : g) e de)) (argsNil (clsList g)))))
tyS h sig g (ESizeOrdApp f ev) (TySizeOrdApp df dev) = sCon (aO (tyS h sig g f df) (aO (sizeOrdS h sig g ev dev) (argsNil (clsList g))))
tyS h sig g (ESizeSubApp f sc) (TySizeSubApp df dsc) = sCon (aO (tyS h sig g f df) (aO (sizeSubS h sig g sc dsc) (argsNil (clsList g))))
tyS h sig g (EDelay _ i f body) (TyDelay di df db) = sCon (aO (hkS h sig g i di) (aO (hkS h sig g f df) (aO (tyS h sig g body db) (argsNil (clsList g)))))
tyS h sig g (EForce j ev d) (TyForce dd dj dev) = sCon (aO (hkS h sig g j dj) (aO (sizeOrdS h sig g ev dev) (aO (tyS h sig g d dd) (argsNil (clsList g)))))
tyS h sig g (ECoerceSize e sc) (TyCoerceSize de dsc) = sCon (aO (tyS h sig g e de) (aO (sizeSubS h sig g sc dsc) (argsNil (clsList g))))

-- | The fold gives the 'KernelSorted' record.
kernelSorted :: SortedHyp -> KernelSorted
kernelSorted h = KernelSorted (hkS h) (tyS h) (wfkS h)
