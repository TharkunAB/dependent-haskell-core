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

The coercion folds use the typing or kinding premises of each rule.
The lifted context is sorted from the premise that checks its new entry.
A kinded constructor application supplies the evidence for phantom
arguments. Checked calls and matches supply the evidence for the
components of their reconstructed endpoints.
-}
module DHCore.Dep.Logical.SortedKernel (
    hkS (..),
    wfkS (..),
    tyS (..),
    TyS (..),
    kernelSorted (..),
) where

import DHCore.Dep.Context (Is (..), coEnds (..), coEndsArgs (..), kcoEnds (..), rcoArgsEnds (..), rcoEnds (..), sizeSubEnds (..), subMultEnds (..), typeOfD (..))
import DHCore.Dep.Desc (Arg4 (..), Tm4 (..), VarSort (..), shiftTm4 (..))
import DHCore.Dep.Family.Equation (FamilyRule (..), nextVar (..), patternArgs (..), patternArgsFrom (..), remainingVars (..))
import DHCore.Dep.Family.Pattern (FamilyPat (..))
import DHCore.Dep.Fresh (freshFlagTy (..))
import DHCore.Dep.Logical.SortedComb
import DHCore.Dep.Logical.SortedId
import DHCore.Dep.Logical.SortedIdEntry (SortedCtx (..), SortedEntry (..))
import DHCore.Dep.Logical.SortedIdKernel (clsList (..), clsOf (..))
import DHCore.Dep.Logical.SortedKernelSpec
import DHCore.Dep.Logical.SortedShift
import DHCore.Dep.Logical.SortedSubstAll (dummyTySorted (..), instCoSorted (..), instRCoSorted (..), instTmSorted (..), instTySorted (..), lowerTySorted (..))
import DHCore.Dep.Logical.SortedSubstKernel (sortedUnreflect (..))
import DHCore.Dep.Retained (mkRetFun (..))
import DHCore.Dep.Sig (
    Decl (..),
    Is2 (..),
    Sig,
    lookupVal (..),
 )
import DHCore.Dep.Syntax
import DHCore.Dep.Syntax.Desc (SynTag (STSolo), toDescCo (..), toDescCos (..), toDescE (..), toDescEs (..), toDescK (..), toDescKCo (..), toDescRArgs (..), toDescRCo (..), toDescSizeOrd (..), toDescSizeSub (..), toDescSubMultCo (..), toDescTy (..), toDescTys (..))
import DHCore.Dep.Syntax.DescLaws (toShiftTy (..))
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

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

-- | A Solo type is sorted when its field type is sorted.
soloTyS :: foreach (g :: List Entry) -> SortedIn g field -> SortedIn g (DCon STSolo [AOne field])
soloTyS g sa = sCon (aO sa (nl g))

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

-- | Recover the sorted head and arguments of a sorted application spine.
tConAppInv ::
    foreach (cs :: List Cls) (f :: Ty) (ts :: List Ty) ->
    SortedL Zero cs (toDescTy (applyTyArgs f ts)) ->
    Tuple2 (SortedL Zero cs (toDescTy f)) (SortedTms Zero cs (toDescTys ts))
tConAppInv cs _ [] s = (s, tmsNil cs)
tConAppInv cs f (t : ts) s = case tConAppInv cs (TApp f t) ts s of
    (sa, sts) ->
        let args = sConInv sa
         in (argOneInv (argsHead args), tmsCons (argOneInv (argsHead (argsTail args))) sts)

-- | Remove ordinary applications from a sorted expression spine.
applyArgsHeadS ::
    forall cs.
    foreach (f :: Expr) (args :: List Expr) ->
    SortedL Zero cs (toDescE (applyArgs f args)) ->
    SortedL Zero cs (toDescE f)
applyArgsHeadS _ [] s = s
applyArgsHeadS f (e : es) s =
    argOneInv (argsHead (sConInv (applyArgsHeadS (EApp f e) es s)))

-- | Reverse the checked captures into de Bruijn order.
revAppendS ::
    forall cs.
    foreach (ts :: List Ty) (acc :: List Ty) ->
    SortedTms Zero cs (toDescTys ts) ->
    SortedTms Zero cs (toDescTys acc) ->
    SortedTms Zero cs (toDescTys (revAppendTys ts acc))
revAppendS [] _ _ sa = sa
revAppendS (t : ts) acc st sa =
    revAppendS ts (t : acc) (tmsTl st) (tmsCons (tmsHead st) sa)

-- | A captured type is sorted. An out-of-range index gives the closed dummy.
familyCaptureS ::
    foreach (cs :: List Cls) (ts :: List Ty) (n :: Nat) ->
    SortedTms Zero cs (toDescTys ts) ->
    SortedL Zero cs (toDescTy (substParams ts (TVar n)))
familyCaptureS cs [] _ _ = dummyTySorted Zero cs
familyCaptureS _ (_ : _) Zero s = tmsHead s
familyCaptureS cs (_ : ts) (Succ n) s = familyCaptureS cs ts n (tmsTl s)

-- | Substitution into an application spine preserves sortedness.
familyAppS ::
    foreach (cs :: List Cls) (captures :: List Ty) (f :: Ty) (args :: List Ty) ->
    SortedL Zero cs (toDescTy (substParams captures f)) ->
    SortedTms Zero cs (toDescTys (substParamsList captures args)) ->
    SortedL Zero cs (toDescTy (substParams captures (applyTyArgs f args)))
familyAppS _ _ _ [] sf _ = sf
familyAppS cs captures f (t : ts) sf st =
    familyAppS cs captures (TApp f t) ts (sCon (aO sf (aO (tmsHead st) (argsNil cs)))) (tmsTl st)

-- | Each family pattern instantiates to a sorted type.
familyPatsS ::
    foreach (cs :: List Cls) (captures :: List Ty) (n :: Nat) (ps :: List FamilyPat) ->
    SortedTms Zero cs (toDescTys captures) ->
    SortedTms Zero cs (toDescTys (substParamsList captures (patternArgs n ps)))
familyPatsS cs captures n ps sc = familyPatsFromS cs captures (nextVar n ps) ps sc

-- | Each capture in the remaining index range gives a sorted type.
familyPatsFromS ::
    foreach (cs :: List Cls) (captures :: List Ty) (n :: Nat) (ps :: List FamilyPat) ->
    SortedTms Zero cs (toDescTys captures) ->
    SortedTms Zero cs (toDescTys (substParamsList captures (patternArgsFrom n ps)))
familyPatsFromS cs _ _ [] _ = tmsNil cs
familyPatsFromS cs captures n (Capture : ps) sc =
    let n' = remainingVars n Capture
     in tmsCons (familyCaptureS cs captures n' sc) (familyPatsFromS cs captures n' ps sc)
familyPatsFromS cs captures n (Constructor d xs : ps) sc =
    let st = familyAppS cs captures (TCon d) (patternArgsFrom n xs) (k0 cs) (familyPatsFromS cs captures n xs sc)
     in tmsCons st (familyPatsFromS cs captures (remainingVars n (Constructor d xs)) ps sc)
familyPatsFromS cs captures n (Promoted d i xs : ps) sc =
    let st = sCon (aM (tmsNil cs) (aM (familyPatsFromS cs captures n xs sc) (argsNil cs)))
     in tmsCons st (familyPatsFromS cs captures (remainingVars n (Promoted d i xs)) ps sc)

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

-- | The subject of a typing result.
sj :: TyS g e a -> SortedIn g (toDescE e)
sj (TyS s _) = s

-- | A typing judgment has a sorted subject and a sorted type.
type TyS :: List Entry -> Expr -> Ty -> Type
data TyS g e a where
    TyS :: SortedIn g (toDescE e) -> SortedIn g (toDescTy a) -> TyS g e a

-- | A well-formed kind is sorted.
wfkS :: foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (k :: Kind) -> WfKind sig g k -> SortedIn g (toDescK k)
wfkS _ g _ KType WfKType = k0 (clsList g)
wfkS _ g _ (KTy _) WfKPrimIndex = sCon (aO (k0 (clsList g)) (argsNil (clsList g)))
wfkS sig g cx (KTy a) (WfKTy d) = sCon (aO (hkS sig g cx a d) (nl g))
wfkS sig g cx (KFun m k1 k2) (WfKFun dm d1 d2 _) =
    let s1 = wfkS sig g cx k1 d1
     in sCon (aO (hkS sig g cx m dm) (aO s1 (aU (sTail (wfkS sig (EType k1 : g) (cTy s1 cx) k2 d2)) (nl g))))
wfkS sig g cx (KCoFun t1 t2 k) (WfKCoFun d1 d2 dk _) =
    let s1 = hkS sig g cx t1 d1
        s2 = hkS sig g cx t2 d2
     in sCon (aO s1 (aO s2 (aU (sTail (wfkS sig (ECoer t1 t2 : g) (cCo s1 s2 cx) k dk)) (nl g))))

-- | A kind coercion is sorted.
kcoS :: forall k1 k2. foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (kco :: KCo) -> KCoHas sig g kco k1 k2 -> SortedIn g (toDescKCo kco)
kcoS sig g cx (KCoRefl k) (KCRefl d) = sCon (aO (wfkS sig g cx k d) (nl g))
kcoS sig g cx (KCoSym kc) (KCSym d) = sCon (aO (kcoS sig g cx kc d) (nl g))
kcoS sig g cx (KCoTrans kc1 kc2) (KCTrans d1 d2) =
    sCon (aO (kcoS sig g cx kc1 d1) (aO (kcoS sig g cx kc2 d2) (nl g)))
kcoS sig g cx (KCoTy co) (KCTy _ _ d) = sCon (aO (coS sig g cx co d) (nl g))
kcoS sig g cx (KCoFunK cm kc1 kc2) (KCFun _ dm _ _ d1 wk1 _ _ _ _ _ d2) =
    case kcoEnds sig g kc1 d1 of
        Is2 k1 _ ->
            let sk1 = wfkS sig g cx k1 wk1
                body = kcoS sig (EType k1 : g) (cTy sk1 cx) kc2 d2
             in sCon (aO (coS sig g cx cm dm) (aO (kcoS sig g cx kc1 d1) (aU (sTail body) (nl g))))
kcoS sig g cx (KCoCoFun e1 e2 kc) (KCCoFun dt1 ds1 _ _ _ _ _ _ d1 d2 d _) =
    case coEnds sig g e1 d1 of
        Is2 t1 _ -> case coEnds sig g e2 d2 of
            Is2 s1 _ ->
                let st1 = hkS sig g cx t1 dt1
                    ss1 = hkS sig g cx s1 ds1
                    body = kcoS sig (ECoer t1 s1 : g) (cCo st1 ss1 cx) kc d
                 in sCon (aO (coS sig g cx e1 d1) (aO (coS sig g cx e2 d2) (aU (sTail body) (nl g))))
kcoS sig g cx (KCoAllDom r) (KCAllDom d) = sCon (aO (rcoS sig g cx r d) (nl g))

-- | Nominal coercion arguments are sorted.
coArgsS ::
    forall ts1 ts2.
    foreach (sig :: Sig) (g :: List Entry) ->
    SortedCtx g ->
    foreach (cs :: List Co) ->
    CoArgs sig g cs ts1 ts2 ->
    SortedTms Zero (clsList g) (toDescCos cs)
coArgsS _ g _ [] CoArgsNil = tmsNil (clsList g)
coArgsS sig g cx (co : cs) (CoArgsCons d ds) =
    tmsCons (coS sig g cx co d) (coArgsS sig g cx cs ds)

{- | Representational coercion arguments are sorted. Phantom arguments
get their evidence from the sorted types at the two endpoints.
-}
rcoArgsS ::
    forall rs ts1 ts2.
    foreach (sig :: Sig) (g :: List Entry) ->
    SortedCtx g ->
    foreach (args :: List RArg) ->
    RCoArgs sig g args rs ts1 ts2 ->
    SortedTms Zero (clsList g) (toDescTys ts1) ->
    SortedTms Zero (clsList g) (toDescTys ts2) ->
    SortedTms Zero (clsList g) (toDescRArgs args)
rcoArgsS _ g _ [] RCoArgsNil _ _ = tmsNil (clsList g)
rcoArgsS sig g cx (RANom co : args) (RCoArgsNom d ds) s1 s2 =
    tmsCons (sCon (aO (coS sig g cx co d) (nl g))) (rcoArgsS sig g cx args ds (tmsTl s1) (tmsTl s2))
rcoArgsS sig g cx (RARep r : args) (RCoArgsRep d ds) s1 s2 =
    tmsCons (sCon (aO (rcoS sig g cx r d) (nl g))) (rcoArgsS sig g cx args ds (tmsTl s1) (tmsTl s2))
rcoArgsS sig g cx (RAPhant _ _ : args) (RCoArgsPhant ds) s1 s2 =
    tmsCons (sCon (aO (tmsHead s1) (aO (tmsHead s2) (nl g)))) (rcoArgsS sig g cx args ds (tmsTl s1) (tmsTl s2))

-- | A representational coercion is sorted.
rcoS :: forall t1 t2. foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (r :: RCo) -> RCoHas sig g r t1 t2 -> SortedIn g (toDescRCo r)
rcoS _ g _ (RCoVar x) (RCVar l) = sVar g x l AccRCo
rcoS sig g cx (RCoRefl t) (RCRefl d) = sCon (aO (hkS sig g cx t d) (nl g))
rcoS sig g cx (RCoSym r) (RCSym d) = sCon (aO (rcoS sig g cx r d) (nl g))
rcoS sig g cx (RCoTrans r1 r2) (RCTrans d1 d2) =
    sCon (aO (rcoS sig g cx r1 d1) (aO (rcoS sig g cx r2 d2) (nl g)))
rcoS sig g cx (RCoSub co) (RCSub d) = sCon (aO (coS sig g cx co d) (nl g))
rcoS sig g cx (RCoNew _ ts) (RCNew _ d) = sCon (aM (kargsS sig g cx ts d) (nl g))
rcoS sig g cx (RCoArr _ mf cpi r1 r2) (RCArr dm dpi d1 d2) =
    sCon (aO (hkS sig g cx mf dm) (aO (coS sig g cx cpi dpi) (aO (rcoS sig g cx r1 d1) (aO (rcoS sig g cx r2 d2) (nl g)))))
rcoS sig g cx (RCoAll _ mf k r) (RCAll dm dk d) =
    let sk = wfkS sig g cx k dk
        sr = rcoS sig (EType k : g) (cTy sk cx) r d
     in sCon (aO (hkS sig g cx mf dm) (aO sk (aU (sTail sr) (nl g))))
rcoS sig g cx (RCoAllD _ cm kco r) (RCAllD _ dm _ _ dk wk1 _ _ _ d) =
    case kcoEnds sig g kco dk of
        Is2 k _ ->
            let sk = wfkS sig g cx k wk1
                sr = rcoS sig (EType k : g) (cTy sk cx) r d
             in sCon (aO (coS sig g cx cm dm) (aO (kcoS sig g cx kco dk) (aU (sTail sr) (nl g))))
rcoS sig g cx (RCoExists _ r) (RCExists d _ _) = sCon (aO (rcoS sig g cx r d) (nl g))
rcoS sig g cx (RCoReplay _ _ orig current) (RCReplay _ obs do' dc dw _) =
    case typeOfD sig g orig do' of
        Is schema@(TExists _ _ b) -> case witnessOfPack current schema obs of
            Is w -> case tyS sig g cx orig do' of
                TyS so ss ->
                    let sb = argUnderOneInv (argsHead (argsTail (sConInv ss)))
                        sw = hkS sig g cx w dw
                        sh = sCon (aO so (nl g))
                        sl = instTySorted (clsList g) b w sb sw
                        sr = instTySorted (clsList g) b (THidden orig) sb sh
                     in sCon (aO sl (aO sr (aO so (aO (sj (tyS sig g cx current dc)) (nl g)))))
rcoS sig g cx (RCoPackPush _ _ p@(EPack (TExists _ k1 _) _ _) r) (RCPackKind _ dp dk dr) =
    case rcoEnds sig g r dr of
        Is2 _ target@(TExists _ k2 _) -> case tyS sig g cx p dp of
            TyS sp st ->
                let cs = clsList g
                    sk1 = argOneInv (argsHead (sConInv st))
                    sk2 = argOneInv (argsHead (sConInv (hkS sig g cx target dk)))
                 in sCon (aO (markerS cs k1 sk1) (aO (markerS cs k2 sk2) (aO sp (aO (rcoS sig g cx r dr) (nl g)))))
rcoS sig g cx (RCoPackPush _ _ p@(EPack (TExists _ k1 b1) w _) r) (RCPackField _ dp dk dr) =
    case rcoEnds sig g r dr of
        Is2 _ target@(TExists _ k2 b2) -> case tyS sig g cx p dp of
            TyS sp st ->
                let cs = clsList g
                    a1 = sConInv st
                    a2 = sConInv (hkS sig g cx target dk)
                    sk1 = argOneInv (argsHead a1)
                    sk2 = argOneInv (argsHead a2)
                    sb1 = argUnderOneInv (argsHead (argsTail a1))
                    sb2 = argUnderOneInv (argsHead (argsTail a2))
                    sw = argOneInv (argsHead (argsTail (sConInv sp)))
                    sco = rcoS sig g cx r dr
                    marker = RCoPackPush (TAll ModeP (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) k2 TMatchability) p r
                    sm = sCon (aO (markerS cs k1 sk1) (aO (markerS cs k2 sk2) (aO sp (aO sco (nl g)))))
                    sl = instTySorted cs b1 w sb1 sw
                    sr = instTySorted cs b2 (adjustPackWitness k2 w marker) sb2 (adjustWitnessS cs k2 w marker sw sm)
                 in sCon (aO sl (aO sr (aO sp (aO sco (nl g)))))
rcoS sig g cx (RCoPi _ _ _ mp a r) (RCPi _ dmp da _ _ d) =
    let sa = hkS sig g cx a da
        sr = rcoS sig (ERet a : g) (cRe sa cx) r d
     in sCon (aO (hkS sig g cx mp dmp) (aO sa (aU (sTail sr) (nl g))))
rcoS sig g cx (RCoPiD _ _ _ cm ca r) (RCPiD _ dm _ _ d1 da _ _ _ d2) =
    case coEnds sig g ca d1 of
        Is2 a _ ->
            let sa = hkS sig g cx a da
                sr = rcoS sig (ERet a : g) (cRe sa cx) r d2
             in sCon (aO (coS sig g cx cm dm) (aO (coS sig g cx ca d1) (aU (sTail sr) (nl g))))
rcoS sig g cx (RCoCon d args) (RCCon _ _ ds d1 d2) =
    case rcoArgsEnds sig g args ds of
        Is2 ts1 ts2 ->
            let cs = clsList g
             in case tConAppInv cs (TCon d) ts1 (hkS sig g cx (tConApp d ts1) d1) of
                    (_, s1) -> case tConAppInv cs (TCon d) ts2 (hkS sig g cx (tConApp d ts2) d2) of
                        (_, s2) -> sCon (aM (rcoArgsS sig g cx args ds s1 s2) (nl g))
rcoS sig g cx (RCoApp r co) (RCApp dr dc _ _) =
    sCon (aO (rcoS sig g cx r dr) (aO (coS sig g cx co dc) (nl g)))
rcoS sig g cx (RCoDom r) (RCDom d) = sCon (aO (rcoS sig g cx r d) (nl g))
rcoS sig g cx (RCoSoloField r) (RCSoloField _ _ d) = sCon (aO (rcoS sig g cx r d) (nl g))
rcoS sig g cx (RCoCod r) (RCCod d) = sCon (aO (rcoS sig g cx r d) (nl g))
rcoS sig g cx (RCoInst r t) (RCInst dr dt) =
    sCon (aO (rcoS sig g cx r dr) (aO (hkS sig g cx t dt) (nl g)))
rcoS sig g cx (RCoInstK r t) (RCInstK dr dt) =
    sCon (aO (rcoS sig g cx r dr) (aO (hkS sig g cx t dt) (nl g)))
rcoS sig g cx (RCoInstArr r t) (RCInstArr _ dr dt) =
    sCon (aO (rcoS sig g cx r dr) (aO (hkS sig g cx t dt) (nl g)))
rcoS sig g cx (RCoFunDom r) (RCFunDom _ _ d) = sCon (aO (rcoS sig g cx r d) (nl g))
rcoS sig g cx (RCoFunInst r e) (RCFunInst _ _ dr de) =
    sCon (aO (rcoS sig g cx r dr) (aO (sj (tyS sig g cx e de)) (nl g)))
rcoS sig g cx (RCoPiDom r) (RCPiDom d) = sCon (aO (rcoS sig g cx r d) (nl g))
rcoS sig g cx (RCoInstR r e) (RCInstR dr de) =
    sCon (aO (rcoS sig g cx r dr) (aO (sj (tyS sig g cx e de)) (nl g)))
rcoS sig g cx (RCoCoInst r co) (RCCoInst dr dc) =
    sCon (aO (rcoS sig g cx r dr) (aO (coS sig g cx co dc) (nl g)))
rcoS sig g cx (RCoRCoArrL r) (RCCoArrLR d) = sCon (aO (rcoS sig g cx r d) (nl g))
rcoS sig g cx (RCoRCoArrR r) (RCCoArrRR d) = sCon (aO (rcoS sig g cx r d) (nl g))
rcoS sig g cx (RCoRCoInst r1 r2) (RCCoInstR d1 d2) =
    sCon (aO (rcoS sig g cx r1 d1) (aO (rcoS sig g cx r2 d2) (nl g)))
rcoS sig g cx (RCoField _ _ xs kos es r) (RCField dr _ _ _ _ _ _ ds _ _) =
    case slotsS sig g cx xs kos es ds of
        SlotsSorted sx sk se -> sCon (aM sx (aM sk (aM se (aO (rcoS sig g cx r dr) (nl g)))))
rcoS sig g cx (RCoSizeArr co r) (RCSizeArr dc dr) =
    sCon (aO (coS sig g cx co dc) (aO (rcoS sig g cx r dr) (nl g)))
rcoS sig g cx (RCoSizeArrCod r) (RCSizeArrCod d) = sCon (aO (rcoS sig g cx r d) (nl g))

-- | A nominal coercion is sorted.
coS :: forall t1 t2. foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (co :: Co) -> CoHas sig g co t1 t2 -> SortedIn g (toDescCo co)
coS sig g cx (CoRefl t) (CRefl d) = sCon (aO (hkS sig g cx t d) (nl g))
coS sig g cx (CoSym co) (CSym d) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoTrans c1 c2) (CTrans d1 d2) =
    sCon (aO (coS sig g cx c1 d1) (aO (coS sig g cx c2 d2) (nl g)))
coS _ g _ (CoVar x) (CVar l) = sVar g x l AccCo
coS sig g cx (CoFamily _ _ ts _) (CFamily lf lr ka _) =
    case lookupVal sig lf of
        Is (MkFamilyDecl _ _ rules) -> case lookupVal rules lr of
            Is (MkFamilyRule _ ps _) ->
                let cs = clsList g
                    st = kargsS sig g cx ts ka
                    sr = revAppendS ts [] st (tmsNil cs)
                 in sCon (aM st (aM (familyPatsS cs (revTys ts) Zero ps sr) (nl g)))
coS sig g cx (CoFamilyCong _ cs) (CFamilyCong _ d _ _) =
    sCon (aM (coArgsS sig g cx cs d) (nl g))
coS sig g cx (CoCon _ cs) (CCon d _ _) =
    sCon (aM (coArgsS sig g cx cs d) (nl g))
coS sig g cx (CoApp cf ca) (CApp df da _ _) =
    sCon (aO (coS sig g cx cf df) (aO (coS sig g cx ca da) (nl g)))
coS sig g cx (CoCApp cf c1 c2) (CCApp df k1 k2) =
    case k1 of
        KCApp _ d1 _ -> case k2 of
            KCApp _ d2 _ ->
                let rg = relCtx g
                    rc = relSC g cx
                 in sCon (aO (coS sig g cx cf df) (aO (relS g (coS sig rg rc c1 d1)) (aO (relS g (coS sig rg rc c2 d2)) (nl g))))
coS sig g cx (CoAppL co) (CAppL _ _ d) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoAppR co) (CAppR _ _ d) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoPro _ _ ts cs) (CPro d k1 _) =
    case k1 of
        KPro _ ka _ _ _ -> sCon (aM (kargsS sig g cx ts ka) (aM (coArgsS sig g cx cs d) (nl g)))
coS sig g cx (CoStep e e') (CStep _ d' d) =
    let rg = relCtx g
        rc = relSC g cx
     in sCon (aO (relS g (sj (tyS sig rg rc e d))) (aO (relS g (sj (tyS sig rg rc e' d'))) (nl g)))
coS sig g cx (CoNth _ co) (CNthCon d _ _ _ _) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoNth _ co) (CNthPro d _ _) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoCaseR q i k1 k2 r s cs) (CCaseR di dr ds dc dt1 dt2) =
    case coEnds sig g i di of
        Is2 i1 i2 -> case coEnds sig g r dr of
            Is2 r1 r2 -> case coEnds sig g s ds of
                Is2 s1 s2 -> case coEndsArgs sig g cs dc of
                    Is2 as bs ->
                        let rg = relCtx g
                            rc = relSC g cx
                            st1 = relS g (sj (tyS sig rg rc (retainedCaseTerm q i1 k1 r1 s1 as) dt1))
                            st2 = relS g (sj (tyS sig rg rc (retainedCaseTerm q i2 k2 r2 s2 bs) dt2))
                            fields1 = sConInv st1
                            fields2 = sConInv st2
                            sq = argOneInv (argsHead fields1)
                            sk1 = argOneInv (argsHead (argsTail (argsTail (argsTail fields1))))
                            sk2 = argOneInv (argsHead (argsTail (argsTail (argsTail fields2))))
                         in sCon (aO sq (aO (coS sig g cx i di) (aO sk1 (aO sk2 (aO (coS sig g cx r dr) (aO (coS sig g cx s ds) (aM (coArgsS sig g cx cs dc) (nl g))))))))
coS sig g cx (CoCase q r s cs) (CCase dr ds dc dt _) =
    case coEnds sig g r dr of
        Is2 r1 _ -> case coEnds sig g s ds of
            Is2 s1 _ -> case coEndsArgs sig g cs dc of
                Is2 as _ ->
                    let st = relS g (sj (tyS sig (relCtx g) (relSC g cx) (caseTerm q r1 s1 as) dt))
                        sq = argOneInv (argsHead (sConInv st))
                     in sCon (aO sq (aO (coS sig g cx r dr) (aO (coS sig g cx s ds) (aM (coArgsS sig g cx cs dc) (nl g)))))
coS sig g cx (CoCall f cs) (CCall dc d _) =
    case coEndsArgs sig g cs dc of
        Is2 ts _ ->
            let args = unreflects ts
                st = relS g (sj (tyS sig (relCtx g) (relSC g cx) (applyArgs f args) d))
             in sCon (aO (applyArgsHeadS f args st) (aM (coArgsS sig g cx cs dc) (nl g)))
coS sig g cx (CoMultMul c1 c2) (CMultMul d1 d2) =
    sCon (aO (coS sig g cx c1 d1) (aO (coS sig g cx c2 d2) (nl g)))
coS sig g cx (CoSelMult co) (CSelMult _ _ d) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoSelMultR co) (CSelMultR _ _ d) = sCon (aO (rcoS sig g cx co d) (nl g))
coS sig g cx (CoArr _ mf cp ca cb) (CArr dm dp da db) =
    sCon (aO (hkS sig g cx mf dm) (aO (coS sig g cx cp dp) (aO (coS sig g cx ca da) (aO (coS sig g cx cb db) (nl g)))))
coS sig g cx (CoAll _ mf k co) (CAll dm dk d) =
    let sk = wfkS sig g cx k dk
        sb = coS sig (EType k : g) (cTy sk cx) co d
     in sCon (aO (hkS sig g cx mf dm) (aO sk (aU (sTail sb) (nl g))))
coS sig g cx (CoAllD _ cm kc co) (CAllD _ dm _ _ dk wk _ _ _ d) =
    case kcoEnds sig g kc dk of
        Is2 k _ ->
            let sk = wfkS sig g cx k wk
                sb = coS sig (EType k : g) (cTy sk cx) co d
             in sCon (aO (coS sig g cx cm dm) (aO (kcoS sig g cx kc dk) (aU (sTail sb) (nl g))))
coS sig g cx (CoExists _ co) (CExists d _ _) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoPi _ _ _ mp a co) (CPi _ dmp da _ _ d) =
    let sa = hkS sig g cx a da
        sb = coS sig (ERet a : g) (cRe sa cx) co d
     in sCon (aO (hkS sig g cx mp dmp) (aO sa (aU (sTail sb) (nl g))))
coS sig g cx (CoPiD _ _ _ cm ca cb) (CPiD _ dm _ _ d1 da _ _ _ d2) =
    case coEnds sig g ca d1 of
        Is2 a _ ->
            let sa = hkS sig g cx a da
                sb = coS sig (ERet a : g) (cRe sa cx) cb d2
             in sCon (aO (coS sig g cx cm dm) (aO (coS sig g cx ca d1) (aU (sTail sb) (nl g))))
coS sig g cx (CoCoArr c1 c2 cb) (CCoArr dt ds _ _ _ _ d1 d2 db _) =
    case coEnds sig g c1 d1 of
        Is2 t _ -> case coEnds sig g c2 d2 of
            Is2 s _ ->
                let st = hkS sig g cx t dt
                    ss = hkS sig g cx s ds
                    sb = coS sig (ECoer t s : g) (cCo st ss cx) cb db
                 in sCon (aO (coS sig g cx c1 d1) (aO (coS sig g cx c2 d2) (aU (sTail sb) (nl g))))
coS sig g cx (CoPiDom co) (CPiDom d) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoDom co) (CDom _ _ d) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoCod co) (CCod d) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoInst c1 c2) (CInst d1 d2 _ _) =
    sCon (aO (coS sig g cx c1 d1) (aO (coS sig g cx c2 d2) (nl g)))
coS sig g cx (CoInstR c1 c2) (CInstR d1 d2 _ _) =
    sCon (aO (coS sig g cx c1 d1) (aO (coS sig g cx c2 d2) (nl g)))
coS sig g cx (CoCoInst co c1 c2) (CCoInst d d1 d2) =
    sCon (aO (coS sig g cx co d) (aO (coS sig g cx c1 d1) (aO (coS sig g cx c2 d2) (nl g))))
coS sig g cx (CoGReflFun t kc) (CGReflFun d) =
    case d of
        KCast _ dt dk -> sCon (aO (hkS sig g cx t dt) (aO (kcoS sig g cx kc dk) (nl g)))
coS sig g cx (CoGRefl t co) (CGRefl dt dc _) =
    sCon (aO (hkS sig g cx t dt) (aO (coS sig g cx co dc) (nl g)))
coS sig g cx (CoFieldR _ _ xs kos es r) (CFieldR dr _ _ _ _ _ _ ds _ _) =
    case slotsS sig g cx xs kos es ds of
        SlotsSorted sx sk se -> sCon (aM sx (aM sk (aM se (aO (rcoS sig g cx r dr) (nl g)))))
coS sig g cx (CoCoArrL co) (CCoArrL d) = sCon (aO (rcoS sig g cx co d) (nl g))
coS sig g cx (CoCoArrR co) (CCoArrR d) = sCon (aO (rcoS sig g cx co d) (nl g))
coS sig g cx (CoKindDom kc) (CKindDom d) = sCon (aO (kcoS sig g cx kc d) (nl g))
coS sig g cx (CoLam _ mp ca cb) (CLam dm d1 da _ db _ _ _ _) =
    case coEnds sig g ca d1 of
        Is2 a _ ->
            let sa = hkS sig g cx a da
                sb = coS sig (ETerm a : g) (cTm sa cx) cb db
             in sCon (aO (hkS sig g cx mp dm) (aO (coS sig g cx ca d1) (aU (sTail sb) (nl g))))
coS sig g cx (CoLamR _ _ _ mp ca cb) (CLamR _ dm d1 da _ db _ _ _ _) =
    case coEnds sig g ca d1 of
        Is2 a _ ->
            let sa = hkS sig g cx a da
                sb = coS sig (ERet a : g) (cRe sa cx) cb db
             in sCon (aO (hkS sig g cx mp dm) (aO (coS sig g cx ca d1) (aU (sTail sb) (nl g))))
coS sig g cx (CoTLam _ kc cb) (CTLam _ dk wk _ db _ _ _ _) =
    case kcoEnds sig g kc dk of
        Is2 k _ ->
            let sk = wfkS sig g cx k wk
                sb = coS sig (EType k : g) (cTy sk cx) cb db
             in sCon (aO (kcoS sig g cx kc dk) (aU (sTail sb) (nl g)))
coS sig g cx (CoCoLam c1 c2 cb) (CCoLam dt ds _ _ d1 d2 db _ _ _ _ _) =
    case coEnds sig g c1 d1 of
        Is2 t _ -> case coEnds sig g c2 d2 of
            Is2 s _ ->
                let st = hkS sig g cx t dt
                    ss = hkS sig g cx s ds
                    sb = coS sig (ECoer t s : g) (cCo st ss cx) cb db
                 in sCon (aO (coS sig g cx c1 d1) (aO (coS sig g cx c2 d2) (aU (sTail sb) (nl g))))
coS sig g cx (CoFix ca cb) (CFix dc da _ db _ _) =
    case coEnds sig g ca dc of
        Is2 a _ ->
            let sa = hkS sig g cx a da
                sb = coS sig (ETerm a : g) (cTm sa cx) cb db
             in sCon (aO (coS sig g cx ca dc) (aU (sTail sb) (nl g)))
coS sig g cx (CoLet mp ca ce cb) (CLet dm dc da _ de _ _ db _ _ _ _ _ _) =
    case coEnds sig g ca dc of
        Is2 a _ ->
            let sa = hkS sig g cx a da
                sb = coS sig (ETerm a : g) (cTm sa cx) cb db
             in sCon (aO (hkS sig g cx mp dm) (aO (coS sig g cx ca dc) (aO (coS sig g cx ce de) (aU (sTail sb) (nl g)))))
coS sig g cx (CoAbsurd r c1 c2) (CAbsurd dr _ _ d1 _ d2 _) =
    let rg = relCtx g
        rc = relSC g cx
     in sCon (aO (coS sig g cx r dr) (aO (relS g (coS sig rg rc c1 d1)) (aO (relS g (coS sig rg rc c2 d2)) (nl g))))
coS sig g cx (CoSizeUp co) (CSizeUp d) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoSizeUpDom co) (CSizeUpDom d) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoSizeMax c1 c2) (CSizeMax d1 d2) =
    sCon (aO (coS sig g cx c1 d1) (aO (coS sig g cx c2 d2) (nl g)))
coS sig g cx (CoSizeFin co) (CSizeFin d) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoSizeFinDom co) (CSizeFinDom d) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoSizeLt _ c1 c2) (CSizeLt d1 d2) =
    sCon (aO (coS sig g cx c1 d1) (aO (coS sig g cx c2 d2) (nl g)))
coS sig g cx (CoSizeLe _ c1 c2) (CSizeLe d1 d2) =
    sCon (aO (coS sig g cx c1 d1) (aO (coS sig g cx c2 d2) (nl g)))
coS sig g cx (CoSizeOrdL co) (CSizeOrdLtL d) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoSizeOrdR co) (CSizeOrdLtR d) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoSizeOrdL co) (CSizeOrdLeL d) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoSizeOrdR co) (CSizeOrdLeR d) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoSizeSub c1 c2) (CSizeSub d1 d2) =
    sCon (aO (coS sig g cx c1 d1) (aO (coS sig g cx c2 d2) (nl g)))
coS sig g cx (CoSizeSubL co) (CSizeSubL d) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoSizeSubR co) (CSizeSubR d) = sCon (aO (coS sig g cx co d) (nl g))
coS sig g cx (CoDelayed _ c1 c2) (CDelayed d1 d2) =
    sCon (aO (coS sig g cx c1 d1) (aO (coS sig g cx c2 d2) (nl g)))
coS sig g cx (CoDelayedSize co) (CDelayedSize d) = sCon (aO (rcoS sig g cx co d) (nl g))
coS sig g cx (CoDelayedFn co) (CDelayedFn d) = sCon (aO (rcoS sig g cx co d) (nl g))
coS sig g cx (CoSizeArr c1 c2) (CSizeArr d1 d2) =
    sCon (aO (coS sig g cx c1 d1) (aO (coS sig g cx c2 d2) (nl g)))
coS sig g cx (CoSizeArrDom co) (CSizeArrDom d) = sCon (aO (rcoS sig g cx co d) (nl g))
coS sig g cx (CoSizeArrCod co) (CSizeArrCod d) = sCon (aO (coS sig g cx co d) (nl g))

-- | A kinding judgment has a sorted type.
hkS :: forall kk. foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (t :: Ty) -> HasKind sig g t kk -> SortedIn g (toDescTy t)
hkS _ g _ (TVar x) (KVarT l) = sVar g x l AccTy
hkS _ g _ (TVar x) (KVarTR l) = sVar g x l AccTy
hkS _ g _ (TVar x) (KVarR l) = sVar g x l AccTy
hkS _ g _ (TVar x) (KVarO l) = sVar g x l AccTy
hkS sig g cx (THidden p) (KHidden _ d) = sCon (aO (relS g (sj (tyS sig (relCtx g) (relSC g cx) p d))) (nl g))
hkS sig g cx (TFam _ args) (KFamily _ ka) = sCon (aM (kargsS sig g cx args ka) (nl g))
hkS sig g cx (TSolo a) (KSolo ka) = soloTyS g (hkS sig g cx a ka)
hkS sig g cx (TArr _ m mp a (TSolo b)) (KArrSolo dm dmp da db) =
    sCon (aO (hkS sig g cx m dm) (aO (hkS sig g cx mp dmp) (aO (hkS sig g cx a da) (aO (soloTyS g (hkS sig g cx b db)) (nl g)))))
hkS _ g _ (TPrim _) KPrim = k0 (clsList g)
hkS sig g cx (TArr _ m mp a _) (KArrPrim dm dmp da) =
    sCon (aO (hkS sig g cx m dm) (aO (hkS sig g cx mp dmp) (aO (hkS sig g cx a da) (aO (k0 (clsList g)) (nl g)))))
hkS _ g _ TMatchability KMatchability = k0 (clsList g)
hkS _ g _ TMultiplicity KMultiplicity = k0 (clsList g)
hkS _ g _ TMultOne KMultOne = k0 (clsList g)
hkS _ g _ TMultMany KMultMany = k0 (clsList g)
hkS sig g cx (TMultMul p q) (KMultMul dp dq) = sCon (aO (hkS sig g cx p dp) (aO (hkS sig g cx q dq) (nl g)))
hkS _ g _ TSize KSize = k0 (clsList g)
hkS _ g _ TExtSize KExtSize = k0 (clsList g)
hkS _ g _ TSize0 KSize0 = k0 (clsList g)
hkS sig g cx (TSizeUp i) (KSizeUp di) = sCon (aO (hkS sig g cx i di) (nl g))
hkS sig g cx (TSizeMax i j) (KSizeMax di dj) = sCon (aO (hkS sig g cx i di) (aO (hkS sig g cx j dj) (nl g)))
hkS sig g cx (TSizeFin i) (KSizeFin di) = sCon (aO (hkS sig g cx i di) (nl g))
hkS _ g _ TSizeInfty KSizeInfty = k0 (clsList g)
hkS sig g cx (TSizeLt _ i j) (KSizeLt di dj) = sCon (aO (hkS sig g cx i di) (aO (hkS sig g cx j dj) (nl g)))
hkS sig g cx (TSizeLe _ i j) (KSizeLe di dj) = sCon (aO (hkS sig g cx i di) (aO (hkS sig g cx j dj) (nl g)))
hkS sig g cx (TSizeSub a b) (KSizeSub da db) = sCon (aO (hkS sig g cx a da) (aO (hkS sig g cx b db) (nl g)))
hkS sig g cx (TDelayed _ i f) (KDelayed di df) = sCon (aO (hkS sig g cx i di) (aO (hkS sig g cx f df) (nl g)))
hkS sig g cx (TSizeArr p b) (KSizeArr dp db) = sCon (aO (hkS sig g cx p dp) (aO (hkS sig g cx b db) (nl g)))
hkS sig g cx (TArr _ m mp a b) (KArr dm dmp da db) =
    sCon (aO (hkS sig g cx m dm) (aO (hkS sig g cx mp dmp) (aO (hkS sig g cx a da) (aO (hkS sig g cx b db) (nl g)))))
hkS sig g cx (TAll _ m k b) (KAll dm dk db) =
    let sk = wfkS sig g cx k dk
     in sCon (aO (hkS sig g cx m dm) (aO sk (aU (sTail (hkS sig (EType k : g) (cTy sk cx) b db)) (nl g))))
hkS sig g cx (TExists _ k b) (KExists dk db) =
    let sk = wfkS sig g cx k dk
     in sCon (aO sk (aU (sTail (hkS sig (EType k : g) (cTy sk cx) b db)) (nl g)))
hkS sig g cx (TPi _ _ mp a b) (KPi Refl dmp da db) =
    let sa = hkS sig g cx a da
     in sCon (aO (hkS sig g cx mp dmp) (aO sa (aU (sTail (hkS sig (ERet a : g) (cRe sa cx) b db)) (nl g))))
hkS sig g cx (TCoArr t1 t2 b) (KCoArr d1 d2 db) =
    let s1 = hkS sig g cx t1 d1
        s2 = hkS sig g cx t2 d2
     in sCon (aO s1 (aO s2 (aU (sTail (hkS sig (ECoer t1 t2 : g) (cCo s1 s2 cx) b db)) (nl g))))
hkS sig g cx (TCoArrR t1 t2 b) (KCoArrR d1 d2 db) =
    let s1 = hkS sig g cx t1 d1
        s2 = hkS sig g cx t2 d2
     in sCon (aO s1 (aO s2 (aU (sTail (hkS sig (ECoerR t1 t2 : g) (cCoR s1 s2 cx) b db)) (nl g))))
hkS _ g _ (TCon _) (KCon _) = k0 (clsList g)
hkS sig g cx (TApp f a) (KApp df da _) = sCon (aO (hkS sig g cx f df) (aO (hkS sig g cx a da) (nl g)))
hkS sig g cx (TCApp f co) (KCApp df dco _) =
    sCon (aO (hkS sig g cx f df) (aO (relS g (coS sig (relCtx g) (relSC g cx) co dco)) (nl g)))
hkS sig g cx (TCast t kco) (KCast _ dt dkco) = sCon (aO (hkS sig g cx t dt) (aO (kcoS sig g cx kco dkco) (nl g)))
hkS sig g cx (TPro _ _ ts fs) (KPro _ ka _ _ kf) = sCon (aM (kargsS sig g cx ts ka) (aM (kfieldsS sig g cx fs kf) (nl g)))
hkS sig g cx (TTm e) (KTm d _) = sCon (aO (relS g (sj (tyS sig (relCtx g) (relSC g cx) e d))) (nl g))

-- | The arguments of a datatype are sorted.
kargsS :: foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (ts :: List Ty) -> KArgs sig g ts ks env -> SortedTms Zero (clsList g) (toDescTys ts)
kargsS _ g _ [] KArgsNil = tmsNil (clsList g)
kargsS sig g cx (t : ts) (KArgsCons d r) = tmsCons (hkS sig g cx t d) (kargsS sig g cx ts r)

-- | The index terms of a promoted constructor are sorted.
kfieldsS :: foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (fs :: List Ty) -> KFields sig g fs fts env -> SortedTms Zero (clsList g) (toDescTys fs)
kfieldsS _ g _ [] KFieldsNil = tmsNil (clsList g)
kfieldsS sig g cx (t : fs) (KFieldsCons d r) = tmsCons (hkS sig g cx t d) (kfieldsS sig g cx fs r)

-- | A runtime type is sorted.
rtS :: foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (t :: Ty) -> RuntimeType sig g t -> SortedIn g (toDescTy t)
rtS sig g cx t (LiftedResult d) = hkS sig g cx t d
rtS sig g cx (TSolo a) (SoloResult ka) = soloTyS g (hkS sig g cx a ka)
rtS _ g _ (TPrim _) PrimitiveResult = k0 (clsList g)

-- | The alternatives of a literal match are sorted.
litS :: foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (es :: List Expr) -> LitBranches sig g ks es t -> SortedTms Zero (clsList g) (toDescEs es)
litS _ g _ [] LBNil = tmsNil (clsList g)
litS sig g cx (e : es) (LBCons d r) = tmsCons (sj (tyS sig g cx e d)) (litS sig g cx es r)

-- | The alternatives of an ordinary match are sorted.
altsS :: foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (alts :: List Expr) -> AltsOk sig g q alts cs ts r -> SortedTms Zero (clsList g) (toDescEs alts)
altsS _ g _ [] AltsNil = tmsNil (clsList g)
altsS sig g cx (alt : alts) (AltsCons _ d r) = tmsCons (sj (tyS sig g cx alt d)) (altsS sig g cx alts r)

-- | The alternatives of a retained match are sorted.
altsRS :: foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (alts :: List Expr) -> AltsROk sig g q alts cs ts i d j r -> SortedTms Zero (clsList g) (toDescEs alts)
altsRS _ g _ [] AltsRNil = tmsNil (clsList g)
altsRS sig g cx (alt : alts) (AltsRCons _ _ d r) = tmsCons (sj (tyS sig g cx alt d)) (altsRS sig g cx alts r)

-- | The slots of a constructor are sorted.
data SlotsSorted g xs kos es where
    SlotsSorted ::
        SortedTms Zero (clsList g) (toDescTys xs) ->
        SortedTms Zero (clsList g) (toDescRArgs kos) ->
        SortedTms Zero (clsList g) (toDescEs es) ->
        SlotsSorted g xs kos es

slotsS ::
    foreach (sig :: Sig) (g :: List Entry) ->
    SortedCtx g ->
    foreach (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    SlotsSorted g xs kos es
slotsS _ g _ [] [] [] SlotsNil = SlotsSorted (tmsNil (clsList g)) (tmsNil (clsList g)) (tmsNil (clsList g))
slotsS sig g cx (x : xs) kos es (SlotsEx d r) = case slotsS sig g cx xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted (tmsCons (hkS sig g cx x d) sx) sk se
slotsS sig g cx xs (RANom co : kos) es (SlotsEq d r) = case slotsS sig g cx xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted sx (tmsCons (sCon (aO (coS sig g cx co d) (nl g))) sk) se
slotsS sig g cx xs (RARep co : kos) es (SlotsEqR d r) = case slotsS sig g cx xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted sx (tmsCons (sCon (aO (rcoS sig g cx co d) (nl g))) sk) se
slotsS sig g cx xs kos (e : es) (SlotsPrim d r) = case slotsS sig g cx xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted sx sk (tmsCons (sj (tyS sig g cx e d)) se)
slotsS sig g cx xs (RASizeOrd ev : kos) es (SlotsSizeOrd d r) = case slotsS sig g cx xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted sx (tmsCons (sCon (aO (sizeOrdS sig g cx ev d) (nl g))) sk) se
slotsS sig g cx xs kos (e : es) (SlotsField d r) = case slotsS sig g cx xs kos es r of
    SlotsSorted sx sk se -> SlotsSorted sx sk (tmsCons (sj (tyS sig g cx e d)) se)

-- | A sub-multiplicity coercion and its right type are sorted.
data SubMultSorted g sc t2 where
    SubMultSorted :: SortedIn g (toDescSubMultCo sc) -> SortedIn g (toDescTy t2) -> SubMultSorted g sc t2

{- | A sub-multiplicity coercion is sorted, given the left type. A reflexive
coercion has no kinding premise, so the left type comes from the caller.
-}
subMultS ::
    foreach (sig :: Sig) (g :: List Entry) ->
    SortedCtx g ->
    foreach (sc :: SubMultCo) ->
    SortedIn g (toDescTy t1) ->
    SubMultHas sig g sc t1 t2 ->
    SubMultSorted g sc t2
subMultS _ g _ _ s1 SMRefl = SubMultSorted (sCon (aO s1 (nl g))) s1
subMultS sig g cx (SMCoOne _ mf w a b) _ (SMOne km kw ka kb) =
    let smf = hkS sig g cx mf km
        sw = hkS sig g cx w kw
        sa = hkS sig g cx a ka
        sb = rtS sig g cx b kb
     in SubMultSorted
            (sCon (aO smf (aO sw (aO sa (aO sb (nl g))))))
            (sCon (aO smf (aO sw (aO sa (aO sb (nl g))))))
subMultS sig g cx (SMCoArr _ mf mp sc1 sc2) _ (SMArr km kpi ka1 ka2 kb1 kb2 d1 d2) = case subMultEnds sig g sc1 d1 of
    Is2 a2 a1 -> case subMultEnds sig g sc2 d2 of
        Is2 b1 b2 -> case subMultS sig g cx sc1 (hkS sig g cx a2 ka2) d1 of
            SubMultSorted s1 _ -> case subMultS sig g cx sc2 (rtS sig g cx b1 kb1) d2 of
                SubMultSorted s2 _ ->
                    let smf = hkS sig g cx mf km
                        smp = hkS sig g cx mp kpi
                     in SubMultSorted
                            (sCon (aO smf (aO smp (aO s1 (aO s2 (nl g))))))
                            (sCon (aO smf (aO smp (aO (hkS sig g cx a2 ka2) (aO (rtS sig g cx b2 kb2) (nl g))))))
subMultS sig g cx (SMCoAll _ mf k sc) _ (SMAll km wk kb1 kb2 d) = case subMultEnds sig (EType k : g) sc d of
    Is2 b1 b2 ->
        let sk = wfkS sig g cx k wk
            cx1 :: SortedCtx (EType k : g)
            cx1 = cTy sk cx
         in case subMultS sig (EType k : g) cx1 sc (hkS sig (EType k : g) cx1 b1 kb1) d of
                SubMultSorted s _ ->
                    let smf = hkS sig g cx mf km
                     in SubMultSorted
                            (sCon (aO smf (aO sk (aU (sTail s) (nl g)))))
                            (sCon (aO smf (aO sk (aU (sTail (hkS sig (EType k : g) cx1 b2 kb2)) (nl g)))))
subMultS sig g cx (SMCoPi _ _ mp a sc) _ (SMPi Refl Refl kmp ka kb1 kb2 d) = case subMultEnds sig (ERet a : g) sc d of
    Is2 b1 b2 ->
        let sa = hkS sig g cx a ka
            cx1 :: SortedCtx (ERet a : g)
            cx1 = cRe sa cx
         in case subMultS sig (ERet a : g) cx1 sc (hkS sig (ERet a : g) cx1 b1 kb1) d of
                SubMultSorted s _ ->
                    let smp = hkS sig g cx mp kmp
                     in SubMultSorted
                            (sCon (aO smp (aO sa (aU (sTail s) (nl g)))))
                            (sCon (aO smp (aO sa (aU (sTail (hkS sig (ERet a : g) cx1 b2 kb2)) (nl g)))))
subMultS sig g cx (SMCoTrans c1 c2) s1 (SMTrans d1 d2) = case subMultEnds sig g c1 d1 of
    Is2 _ _ -> case subMultS sig g cx c1 s1 d1 of
        SubMultSorted sc1 s2 -> case subMultS sig g cx c2 s2 d2 of
            SubMultSorted sc2 s3 -> SubMultSorted (sCon (aO sc1 (aO sc2 (nl g)))) s3

-- | Size ordering evidence is sorted.
sizeOrdS :: foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (ev :: SizeOrdEv) -> SizeOrdHas sig g ev p -> SortedIn g (toDescSizeOrd ev)
sizeOrdS _ g _ (SOrdVar x) (SO_Var l) = sVar g x l AccSzO
sizeOrdS sig g cx (SOrdCast ev c1 c2) (SO_CastLt d d1 d2 _ _) = sCon (aO (sizeOrdS sig g cx ev d) (aO (coS sig g cx c1 d1) (aO (coS sig g cx c2 d2) (nl g))))
sizeOrdS sig g cx (SOrdCast ev c1 c2) (SO_CastLe d d1 d2 _ _) = sCon (aO (sizeOrdS sig g cx ev d) (aO (coS sig g cx c1 d1) (aO (coS sig g cx c2 d2) (nl g))))
sizeOrdS sig g cx (SOrdReflLe _ i) (SO_ReflLe d) = sCon (aO (hkS sig g cx i d) (nl g))
sizeOrdS sig g cx (SOrdZeroLe i) (SO_ZeroLe d) = sCon (aO (hkS sig g cx i d) (nl g))
sizeOrdS sig g cx (SOrdUpLt i) (SO_UpLt d) = sCon (aO (hkS sig g cx i d) (nl g))
sizeOrdS sig g cx (SOrdTransLe _ e1 e2) (SO_TransLe d1 d2) = sCon (aO (sizeOrdS sig g cx e1 d1) (aO (sizeOrdS sig g cx e2 d2) (nl g)))
sizeOrdS sig g cx (SOrdTransLt _ e1 e2) (SO_TransLt d1 d2) = sCon (aO (sizeOrdS sig g cx e1 d1) (aO (sizeOrdS sig g cx e2 d2) (nl g)))
sizeOrdS sig g cx (SOrdTransLtLe _ e1 e2) (SO_TransLtLe d1 d2) = sCon (aO (sizeOrdS sig g cx e1 d1) (aO (sizeOrdS sig g cx e2 d2) (nl g)))
sizeOrdS sig g cx (SOrdTransLeLt _ e1 e2) (SO_TransLeLt d1 d2) = sCon (aO (sizeOrdS sig g cx e1 d1) (aO (sizeOrdS sig g cx e2 d2) (nl g)))
sizeOrdS sig g cx (SOrdLtToLe e) (SO_LtToLe d) = sCon (aO (sizeOrdS sig g cx e d) (nl g))
sizeOrdS sig g cx (SOrdUpMonoLe e) (SO_UpMonoLe d) = sCon (aO (sizeOrdS sig g cx e d) (nl g))
sizeOrdS sig g cx (SOrdUpMonoLt e) (SO_UpMonoLt d) = sCon (aO (sizeOrdS sig g cx e d) (nl g))
sizeOrdS sig g cx (SOrdLtUp e) (SO_LtUp d) = sCon (aO (sizeOrdS sig g cx e d) (nl g))
sizeOrdS sig g cx (SOrdUpLe e) (SO_UpLe d) = sCon (aO (sizeOrdS sig g cx e d) (nl g))
sizeOrdS sig g cx (SOrdMaxL i j) (SO_MaxL di dj) = sCon (aO (hkS sig g cx i di) (aO (hkS sig g cx j dj) (nl g)))
sizeOrdS sig g cx (SOrdMaxR i j) (SO_MaxR di dj) = sCon (aO (hkS sig g cx i di) (aO (hkS sig g cx j dj) (nl g)))
sizeOrdS sig g cx (SOrdMaxLubLe e1 e2) (SO_MaxLubLe d1 d2) = sCon (aO (sizeOrdS sig g cx e1 d1) (aO (sizeOrdS sig g cx e2 d2) (nl g)))
sizeOrdS sig g cx (SOrdMaxLubLt _ e1 e2) (SO_MaxLubLt d1 d2) = sCon (aO (sizeOrdS sig g cx e1 d1) (aO (sizeOrdS sig g cx e2 d2) (nl g)))
sizeOrdS sig g cx (SOrdFinInf i) (SO_FinInf d) = sCon (aO (hkS sig g cx i d) (nl g))
sizeOrdS sig g cx (SOrdLeInf x) (SO_LeInf d) = sCon (aO (hkS sig g cx x d) (nl g))
sizeOrdS sig g cx (SOrdExtZeroLe x) (SO_ExtZeroLe d) = sCon (aO (hkS sig g cx x d) (nl g))
sizeOrdS sig g cx (SOrdFinMonoLe e) (SO_FinMonoLe d) = sCon (aO (sizeOrdS sig g cx e d) (nl g))
sizeOrdS sig g cx (SOrdFinUnpackLe e) (SO_FinUnpackLe d) = sCon (aO (sizeOrdS sig g cx e d) (nl g))
sizeOrdS sig g cx (SOrdFinLt e) (SO_FinLt d) = sCon (aO (sizeOrdS sig g cx e d) (nl g))
sizeOrdS sig g cx (SOrdFinUnpackLt e) (SO_FinUnpackLt d) = sCon (aO (sizeOrdS sig g cx e d) (nl g))
sizeOrdS sig g cx (SOrdExtLtToLe e) (SO_ExtLtToLe d) = sCon (aO (sizeOrdS sig g cx e d) (nl g))
sizeOrdS sig g cx (SOrdExtUpLe e) (SO_ExtUpLe d) = sCon (aO (sizeOrdS sig g cx e d) (nl g))
sizeOrdS sig g cx (SOrdExtLtToUpLe e) (SO_ExtLtToUpLe d) = sCon (aO (sizeOrdS sig g cx e d) (nl g))
sizeOrdS sig g cx (SOrdExtMaxLubLe e1 e2) (SO_ExtMaxLubLe d1 d2) = sCon (aO (sizeOrdS sig g cx e1 d1) (aO (sizeOrdS sig g cx e2 d2) (nl g)))

-- | Size subtyping evidence and its right type are sorted.
data SizeSubSorted g sc b where
    SizeSubSorted :: SortedIn g (toDescSizeSub sc) -> SortedIn g (toDescTy b) -> SizeSubSorted g sc b

-- | Size subtyping evidence is sorted.
sizeSubS :: foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (sc :: SizeSubEv) -> SizeSubHas sig g sc a b -> SizeSubSorted g sc b
sizeSubS _ g cx (SSubVar x) (SSubVarEv l) = case lookupSorted g l cx of
    SESizeSub _ sb -> SizeSubSorted (sVar g x l AccSzS) sb
sizeSubS sig g cx (SubCast sc co) (SSubCast d dco _ _ kb2) = case coEnds sig g co dco of
    Is2 _ (TSizeSub _ b2) -> case sizeSubS sig g cx sc d of
        SizeSubSorted s _ -> SizeSubSorted (sCon (aO s (aO (coS sig g cx co dco) (nl g)))) (hkS sig g cx b2 kb2)
sizeSubS sig g cx (SubRefl a) (SSubRefl d) = let sa = hkS sig g cx a d in SizeSubSorted (sCon (aO sa (nl g))) sa
sizeSubS sig g cx (SubTrans s1 s2) (SSubTrans d1 d2) = case sizeSubS sig g cx s1 d1 of
    SizeSubSorted t1 _ -> case sizeSubS sig g cx s2 d2 of
        SizeSubSorted t2 sc -> SizeSubSorted (sCon (aO t1 (aO t2 (nl g)))) sc
sizeSubS sig g cx (SubFun _ mf mp s1 s2) (SSubFun dmf dmp _ ka2 _ kb2 d1 d2) = case sizeSubEnds sig g s1 d1 of
    Is2 a2 _ -> case sizeSubEnds sig g s2 d2 of
        Is2 _ b2 -> case sizeSubS sig g cx s1 d1 of
            SizeSubSorted t1 _ -> case sizeSubS sig g cx s2 d2 of
                SizeSubSorted t2 _ ->
                    let smf = hkS sig g cx mf dmf
                        smp = hkS sig g cx mp dmp
                     in SizeSubSorted
                            (sCon (aO smf (aO smp (aO t1 (aO t2 (nl g))))))
                            (sCon (aO smf (aO smp (aO (hkS sig g cx a2 ka2) (aO (hkS sig g cx b2 kb2) (nl g))))))
sizeSubS sig g cx (SubDelay s i k f hh le pw) (SSubDelay di dk df dh dle dpw) =
    let sk = hkS sig g cx k dk
        skd = sCon (aO (k0 (clsList g)) (nl g))
        cx1 :: SortedCtx (EType (KTy TSize) : g)
        cx1 = cTy skd cx
        sv = sVar (EType (KTy TSize) : g) Zero EHere AccTy
        sbound = sCon (aO sv (aO (case toShiftTy Zero k of Refl -> sortedShift0 (toDescTy k) sk) (nl (EType (KTy TSize) : g))))
        cx2 :: SortedCtx (ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero k)) : EType (KTy TSize) : g)
        cx2 = cSO sbound cx1
     in case sizeSubS sig (ESizeOrd (TSizeLt s (TVar Zero) (shiftTy Zero k)) : EType (KTy TSize) : g) cx2 pw dpw of
            SizeSubSorted sp _ ->
                SizeSubSorted
                    (sCon (aO (hkS sig g cx i di) (aO sk (aO (hkS sig g cx f df) (aO (hkS sig g cx hh dh) (aO (sizeOrdS sig g cx le dle) (aUU (sTail (sTail sp)) (nl g))))))))
                    (sCon (aO sk (aO (hkS sig g cx hh dh) (nl g))))

-- | A typing judgment has a sorted expression and a sorted type.
tyS :: forall res. foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> foreach (e :: Expr) -> HasType sig g e res -> TyS g e res
tyS _ g cx (EVar x) (TyVar l) = case lookupSorted g l cx of
    SETerm s -> TyS (sVar g x l AccEx) s
tyS _ g cx (EVar x) (TyVarR l) = case lookupSorted g l cx of
    SERet s -> TyS (sVar g x l AccEx) s
tyS _ g cx (EVar x) (TyVarTR l) = case lookupSorted g l cx of
    SETypeR s -> TyS (sVar g x l AccEx) s
tyS _ g _ (EMatch _) TyMatch = TyS (k0 (clsList g)) (k0 (clsList g))
tyS _ g _ EMultOne TyMultOne = TyS (k0 (clsList g)) (k0 (clsList g))
tyS _ g _ EMultMany TyMultMany = TyS (k0 (clsList g)) (k0 (clsList g))
tyS sig g cx (EMultMul p q) (TyMultMul dp dq) =
    TyS (sCon (aO (sj (tyS sig g cx p dp)) (aO (sj (tyS sig g cx q dq)) (nl g)))) (k0 (clsList g))
tyS _ g _ ESize0 TySize0 = TyS (k0 (clsList g)) (k0 (clsList g))
tyS sig g cx (ESizeUp i) (TySizeUp d) = TyS (sCon (aO (sj (tyS sig g cx i d)) (nl g))) (k0 (clsList g))
tyS sig g cx (ESizeMax i j) (TySizeMax di dj) =
    TyS (sCon (aO (sj (tyS sig g cx i di)) (aO (sj (tyS sig g cx j dj)) (nl g)))) (k0 (clsList g))
tyS sig g cx (ESizeFin i) (TySizeFin d) = TyS (sCon (aO (sj (tyS sig g cx i d)) (nl g))) (k0 (clsList g))
tyS _ g _ ESizeInfty TySizeInfty = TyS (k0 (clsList g)) (k0 (clsList g))
tyS _ g _ (ELit _) TyLit = TyS (k0 (clsList g)) (k0 (clsList g))
tyS sig g cx (ELam _ mp a e) (TyLam dmp da de _) =
    let smp = hkS sig g cx mp dmp
        sa = hkS sig g cx a da
     in case typeOfD sig (ETerm a : g) e de of
            Is b -> case tyS sig (ETerm a : g) (cTm sa cx) e de of
                TyS se sb ->
                    TyS
                        (sCon (aO smp (aO sa (aU (sTail se) (nl g)))))
                        (sCon (aO (ttmU (clsList g)) (aO smp (aO sa (aO (lowerTySorted (clsList g) b (sTail sb)) (nl g))))))
tyS sig g cx (ELamR tm vis mp a e) (TyLamR dmp da db de) =
    let smp = hkS sig g cx mp dmp
        sa = hkS sig g cx a da
        cx1 :: SortedCtx (ERet a : g)
        cx1 = cRe sa cx
     in case typeOfD sig (ERet a : g) e de of
            Is b -> case tyS sig (ERet a : g) cx1 e de of
                TyS se _ ->
                    TyS
                        (sCon (aO smp (aO sa (aU (sTail se) (nl g)))))
                        (mkRetFunS (clsList g) tm vis mp a b smp sa (sTail (hkS sig (ERet a : g) cx1 b db)))
tyS sig g cx (EApp f e) (TyApp df de) = case tyS sig g cx f df of
    TyS sf tf ->
        TyS
            (sCon (aO sf (aO (sj (tyS sig g cx e de)) (nl g))))
            (argOneInv (argsHead (argsTail (argsTail (argsTail (sConInv tf))))))
tyS sig g cx (EApp f e) (TyAppR df de) = case typeOfD sig g f df of
    Is (TPi _ _ _ _ b) -> case tyS sig g cx f df of
        TyS sf tf -> case tyS sig g cx e de of
            TyS se _ ->
                TyS
                    (sCon (aO sf (aO se (nl g))))
                    (instTmSorted (clsList g) b e (argUnderOneInv (argsHead (argsTail (argsTail (sConInv tf))))) se)
tyS sig g cx (ETLam _ k e) (TyTLam dk db de) =
    let sk = wfkS sig g cx k dk
        cx1 :: SortedCtx (EType k : g)
        cx1 = cTy sk cx
     in case typeOfD sig (EType k : g) e de of
            Is b -> case tyS sig (EType k : g) cx1 e de of
                TyS se _ ->
                    TyS
                        (sCon (aO sk (aU (sTail se) (nl g))))
                        (sCon (aO (ttmU (clsList g)) (aO sk (aU (sTail (hkS sig (EType k : g) cx1 b db)) (nl g)))))
tyS sig g cx (ETApp e t) (TyTApp de dt) = case typeOfD sig g e de of
    Is (TAll _ _ _ b) -> case tyS sig g cx e de of
        TyS se te ->
            let st = hkS sig g cx t dt
             in TyS
                    (sCon (aO se (aO st (nl g))))
                    (instTySorted (clsList g) b t (argUnderOneInv (argsHead (argsTail (argsTail (sConInv te))))) st)
tyS sig g cx (ECoLam t1 t2 e) (TyCoLam d1 d2 db de) =
    let s1 = hkS sig g cx t1 d1
        s2 = hkS sig g cx t2 d2
        cx1 :: SortedCtx (ECoer t1 t2 : g)
        cx1 = cCo s1 s2 cx
     in case typeOfD sig (ECoer t1 t2 : g) e de of
            Is b -> case tyS sig (ECoer t1 t2 : g) cx1 e de of
                TyS se _ ->
                    TyS
                        (sCon (aO s1 (aO s2 (aU (sTail se) (nl g)))))
                        (sCon (aO s1 (aO s2 (aU (sTail (hkS sig (ECoer t1 t2 : g) cx1 b db)) (nl g)))))
tyS sig g cx (ECoLamR t1 t2 e) (TyCoLamR d1 d2 db de) =
    let s1 = hkS sig g cx t1 d1
        s2 = hkS sig g cx t2 d2
        cx1 :: SortedCtx (ECoerR t1 t2 : g)
        cx1 = cCoR s1 s2 cx
     in case typeOfD sig (ECoerR t1 t2 : g) e de of
            Is b -> case tyS sig (ECoerR t1 t2 : g) cx1 e de of
                TyS se _ ->
                    TyS
                        (sCon (aO s1 (aO s2 (aU (sTail se) (nl g)))))
                        (sCon (aO s1 (aO s2 (aU (sTail (hkS sig (ECoerR t1 t2 : g) cx1 b db)) (nl g)))))
tyS sig g cx (EPack schema w e) (TyPack ds dw de) =
    let ss = hkS sig g cx schema ds
     in TyS (sCon (aO ss (aO (hkS sig g cx w dw) (aO (sj (tyS sig g cx e de)) (nl g))))) ss
tyS sig g cx (EUnpack mp schema@(TExists _ k b) p r body) (TyUnpack dmp _ ds dp db) = case ds of
    KExists wk hb ->
        let sk = wfkS sig g cx k wk
            cx1 :: SortedCtx (EType k : g)
            cx1 = cTy sk cx
            sb = hkS sig (EType k : g) cx1 b hb
         in case tyS sig (ETerm b : EType k : g) (cTm sb cx1) body db of
                TyS sbody sbt -> case toShiftTy Zero (shiftTy Zero r) of
                    Refl -> case toShiftTy Zero r of
                        Refl ->
                            let sr = sortedUnshift Zero (toDescTy r) (sortedUnshift (Succ Zero) (shiftTm4 Zero (toDescTy r)) (sTail (sTail sbt)))
                             in TyS
                                    ( sCon
                                        ( aO
                                            (hkS sig g cx mp dmp)
                                            (aO (hkS sig g cx schema ds) (aO (sj (tyS sig g cx p dp)) (aO sr (aUU (sTail (sTail sbody)) (nl g)))))
                                        )
                                    )
                                    sr
tyS sig g cx (EPrivateField schema@(TExists _ _ b) orig cur) (TyPrivateField _ ds dorig dcur _) =
    let ss = hkS sig g cx schema ds
        so = sj (tyS sig g cx orig dorig)
     in TyS
            (sCon (aO ss (aO so (aO (sj (tyS sig g cx cur dcur)) (nl g)))))
            (instTySorted (clsList g) b (THidden orig) (argUnderOneInv (argsHead (argsTail (sConInv ss)))) (sCon (aO so (nl g))))
tyS sig g cx (EObservedCase schema@(TExists _ k b) orig cur r arms) (TyObservedCase (Is _) (Is _) ds dorig dcur _ _ _ rt da) = case ds of
    KExists wk hb ->
        let sk = wfkS sig g cx k wk
            cx1 :: SortedCtx (EType k : g)
            cx1 = cTy sk cx
            sb = hkS sig (EType k : g) cx1 b hb
            sr = rtS sig g cx r rt
         in TyS
                ( sCon
                    ( aO
                        (hkS sig g cx schema ds)
                        (aO (sj (tyS sig g cx orig dorig)) (aO (sj (tyS sig g cx cur dcur)) (aO sr (aUUM (tmsTail (tmsTail (altsS sig (ETerm b : EType k : g) (cTm sb cx1) arms da))) (nl g)))))
                    )
                )
                sr
tyS sig g cx (EObservedField schema@(TExists _ _ b) cur terminal) (TyObservedField obs dcur dterm _) = case tyS sig g cx cur dcur of
    TyS scur tcur -> case tyS sig g cx terminal dterm of
        TyS sterm _ -> case witnessOfPack terminal schema obs of
            Is w ->
                TyS
                    (sCon (aO tcur (aO scur (aO sterm (nl g)))))
                    (instTySorted (clsList g) b w (argUnderOneInv (argsHead (argsTail (sConInv tcur)))) (witnessS g terminal schema obs sterm tcur))
tyS sig g cx (EUnpackNested schema@(TExists _ k1 (TExists _ k2 _)) pkg r arms) (TyUnpackNested (Is _) (Is _) ds dp _ _ rt da) = case ds of
    KExists wk1 hb1 -> case hb1 of
        KExists wk2 _ ->
            let sk1 = wfkS sig g cx k1 wk1
                cx1 :: SortedCtx (EType k1 : g)
                cx1 = cTy sk1 cx
                sk2 = wfkS sig (EType k1 : g) cx1 k2 wk2
                sr = rtS sig g cx r rt
             in TyS
                    ( sCon
                        ( aO
                            (hkS sig g cx schema ds)
                            (aO (sj (tyS sig g cx pkg dp)) (aO sr (aUUM (tmsTail (tmsTail (altsS sig (EType k2 : EType k1 : g) (cTy sk2 cx1) arms da))) (nl g))))
                        )
                    )
                    sr
tyS sig g cx (EUnpackCase schema@(TExists _ k _) pkg r arms) (TyUnpackCase (Is _) (Is _) ds dp _ _ rt da) = case ds of
    KExists wk _ ->
        let sk = wfkS sig g cx k wk
            sr = rtS sig g cx r rt
         in TyS
                (sCon (aO (hkS sig g cx schema ds) (aO (sj (tyS sig g cx pkg dp)) (aO sr (aUM (tmsTail (altsS sig (EType k : g) (cTy sk cx) arms da)) (nl g))))))
                sr
tyS sig g cx (EUnpackPack mp schema@(TExists _ k b) w payload body) (TyUnpackPack dmp (Is r) dp db) = case dp of
    TyPack ds _ _ -> case ds of
        KExists wk hb ->
            let sk = wfkS sig g cx k wk
                cx1 :: SortedCtx (EType k : g)
                cx1 = cTy sk cx
                sb = hkS sig (EType k : g) cx1 b hb
                args = sConInv (sj (tyS sig g cx (EPack schema w payload) dp))
                rest1 = argsTail args
                rest2 = argsTail rest1
             in case tyS sig (ETerm b : EType k : g) (cTm sb cx1) body db of
                    TyS sbody sbt -> case toShiftTy Zero (shiftTy Zero r) of
                        Refl -> case toShiftTy Zero r of
                            Refl ->
                                let sr = sortedUnshift Zero (toDescTy r) (sortedUnshift (Succ Zero) (shiftTm4 Zero (toDescTy r)) (sTail (sTail sbt)))
                                 in TyS
                                        ( sCon
                                            ( aO
                                                (hkS sig g cx mp dmp)
                                                ( aO
                                                    (argOneInv (argsHead args))
                                                    (aO (argOneInv (argsHead rest1)) (aO (argOneInv (argsHead rest2)) (aUU (sTail (sTail sbody)) (nl g))))
                                                )
                                            )
                                        )
                                        sr
tyS sig g cx (ECoApp f co) (TyCoApp df dco) = case typeOfD sig g f df of
    Is (TCoArr _ _ b) -> case tyS sig g cx f df of
        TyS sf tf ->
            let sco = coS sig g cx co dco
             in TyS
                    (sCon (aO sf (aO sco (nl g))))
                    (instCoSorted (clsList g) b co (argUnderOneInv (argsHead (argsTail (argsTail (sConInv tf))))) sco)
tyS sig g cx (ECoAppR f co) (TyCoAppR df dco) = case typeOfD sig g f df of
    Is (TCoArrR _ _ b) -> case tyS sig g cx f df of
        TyS sf tf ->
            let sco = rcoS sig g cx co dco
             in TyS
                    (sCon (aO sf (aO sco (nl g))))
                    (instRCoSorted (clsList g) b co (argUnderOneInv (argsHead (argsTail (argsTail (sConInv tf))))) sco)
tyS sig g cx (ECast e co) (TyCastSolo de dco kf) = case coEnds sig g co dco of
    Is2 _ (TSolo a) -> TyS (sCon (aO (sj (tyS sig g cx e de)) (aO (coS sig g cx co dco) (nl g)))) (soloTyS g (hkS sig g cx a kf))
tyS sig g cx (ECastR e co) (TyCastRSolo de dco kf) = case rcoEnds sig g co dco of
    Is2 _ (TSolo a) -> TyS (sCon (aO (sj (tyS sig g cx e de)) (aO (rcoS sig g cx co dco) (nl g)))) (soloTyS g (hkS sig g cx a kf))
tyS sig g cx (ECast e co) (TyCastPrim de dco) =
    TyS (sCon (aO (sj (tyS sig g cx e de)) (aO (coS sig g cx co dco) (nl g)))) (k0 (clsList g))
tyS sig g cx (ECast e co) (TyCast de dco dk) = case coEnds sig g co dco of
    Is2 _ t2 -> TyS (sCon (aO (sj (tyS sig g cx e de)) (aO (coS sig g cx co dco) (nl g)))) (hkS sig g cx t2 dk)
tyS sig g cx (ECastR e rco) (TyCastRPrim de dco) =
    TyS (sCon (aO (sj (tyS sig g cx e de)) (aO (rcoS sig g cx rco dco) (nl g)))) (k0 (clsList g))
tyS sig g cx (ECastR e rco) (TyCastR de dco dk) = case rcoEnds sig g rco dco of
    Is2 _ t2 -> TyS (sCon (aO (sj (tyS sig g cx e de)) (aO (rcoS sig g cx rco dco) (nl g)))) (hkS sig g cx t2 dk)
tyS sig g cx (ESubMult e sc) (TySubMult de dsc) = case tyS sig g cx e de of
    TyS se te -> case subMultS sig g cx sc te dsc of
        SubMultSorted s t2 -> TyS (sCon (aO se (aO s (nl g)))) t2
tyS sig g cx (ECon d _ ts _ xs kos es) (TyCon _ _ ka slotsOk) = case slotsS sig g cx xs kos es slotsOk of
    SlotsSorted sx sk se ->
        let kts = kargsS sig g cx ts ka
         in TyS (sCon (aM kts (aM sx (aM sk (aM se (nl g)))))) (tConAppS (clsList g) (TCon d) ts (k0 (clsList g)) kts)
tyS sig g cx (ECaseMatch e r m u) (TyCaseMatch de rt dm du) =
    let sr = rtS sig g cx r rt
     in TyS (sCon (aO (sj (tyS sig g cx e de)) (aO sr (aO (sj (tyS sig g cx m dm)) (aO (sj (tyS sig g cx u du)) (nl g)))))) sr
tyS sig g cx (ESolo e) (TySolo _ de) = case tyS sig g cx e de of
    TyS se sa -> TyS (sCon (aO se (nl g))) (soloTyS g sa)
tyS sig g cx (ECaseSolo e arm) (TyCaseSolo _ de da kr) = case typeOfD sig g arm da of
    Is (TArr _ _ _ _ r) ->
        TyS (sCon (aO (sj (tyS sig g cx e de)) (aO (sj (tyS sig g cx arm da)) (nl g)))) (hkS sig g cx r kr)
tyS sig g cx (EIntAdd _ a b) (TyIntAdd da db) =
    TyS (sCon (aO (sj (tyS sig g cx a da)) (aO (sj (tyS sig g cx b db)) (nl g)))) (k0 (clsList g))
tyS sig g cx (ECaseLit e r _ arms def) (TyCaseLit de rt _ lb df) = case typeOfD sig g e de of
    Is (TPrim p) ->
        let sr = rtS sig g cx r rt
            cx1 :: SortedCtx (ETerm (TPrim p) : g)
            cx1 = cTm (k0 (clsList g)) cx
         in TyS
                ( sCon
                    ( aO
                        (sj (tyS sig g cx e de))
                        (aO sr (aUM (tmsTail (litS sig (ETerm (TPrim p) : g) cx1 arms lb)) (aU (sTail (sj (tyS sig (ETerm (TPrim p) : g) cx1 def df))) (nl g))))
                    )
                )
                sr
tyS sig g cx (ECase q e r alts) (TyCase dq de _ _ rt da) =
    let sr = rtS sig g cx r rt
     in TyS (sCon (aO (hkS sig g cx q dq) (aO (sj (tyS sig g cx e de)) (aO sr (aM (altsS sig g cx alts da) (nl g)))))) sr
tyS sig g cx (ECaseR q i e co r alts) (TyCaseR dq de di dco _ _ dr da) =
    let sr = hkS sig g cx r dr
     in TyS
            ( sCon
                ( aO
                    (hkS sig g cx q dq)
                    (aO (hkS sig g cx i di) (aO (sj (tyS sig g cx e de)) (aO (coS sig g cx co dco) (aO sr (aM (altsRS sig g cx alts da) (nl g))))))
                )
            )
            sr
tyS sig g cx (ELet mp a e b) (TyLet dmp da de db _ _) =
    let sa = hkS sig g cx a da
     in case typeOfD sig (ETerm a : g) b db of
            Is r -> case tyS sig (ETerm a : g) (cTm sa cx) b db of
                TyS sb sbt ->
                    TyS
                        (sCon (aO (hkS sig g cx mp dmp) (aO sa (aO (sj (tyS sig g cx e de)) (aU (sTail sb) (nl g))))))
                        (lowerTySorted (clsList g) r (sTail sbt))
tyS sig g cx (EFix a e) (TyFix da de) =
    let sa = hkS sig g cx a da
     in TyS (sCon (aO sa (aU (sTail (sj (tyS sig (ETerm a : g) (cTm sa cx) e de))) (nl g)))) sa
tyS sig g cx (EAbsurd r co) (TyAbsurd dco _ dr) =
    let sr = hkS sig g cx r dr
     in TyS (sCon (aO sr (aO (coS sig g cx co dco) (nl g)))) sr
tyS sig g cx (ESizeOrdLam p e) (TySizeOrdLam _ dp (Is r) dr de) =
    let sp = hkS sig g cx p dp
     in TyS
            (sCon (aO sp (aU (sTail (sj (tyS sig (ESizeOrd p : g) (cSO sp cx) e de))) (nl g))))
            (sCon (aO sp (aO (hkS sig g cx r dr) (nl g))))
tyS sig g cx (ESizeSubLam a b e) (TySizeSubLam da db (Is r) dr de) =
    let sa = hkS sig g cx a da
        sb = hkS sig g cx b db
     in TyS
            (sCon (aO sa (aO sb (aU (sTail (sj (tyS sig (ESizeSub a b : g) (cSS sa sb cx) e de))) (nl g)))))
            (sCon (aO (sCon (aO sa (aO sb (nl g)))) (aO (hkS sig g cx r dr) (nl g))))
tyS sig g cx (ESizeOrdApp f ev) (TySizeOrdApp df dev) = case tyS sig g cx f df of
    TyS sf tf -> TyS (sCon (aO sf (aO (sizeOrdS sig g cx ev dev) (nl g)))) (argOneInv (argsHead (argsTail (sConInv tf))))
tyS sig g cx (ESizeSubApp f sc) (TySizeSubApp df dsc) = case tyS sig g cx f df of
    TyS sf tf -> case sizeSubS sig g cx sc dsc of
        SizeSubSorted s _ -> TyS (sCon (aO sf (aO s (nl g)))) (argOneInv (argsHead (argsTail (sConInv tf))))
tyS sig g cx (EDelay _ i f body) (TyDelay di df db) =
    let si = hkS sig g cx i di
        sf = hkS sig g cx f df
     in TyS (sCon (aO si (aO sf (aO (sj (tyS sig g cx body db)) (nl g))))) (sCon (aO si (aO sf (nl g))))
tyS sig g cx (EForce j ev d) (TyForce dd dj dev) = case tyS sig g cx d dd of
    TyS sd td ->
        let sjj = hkS sig g cx j dj
         in TyS
                (sCon (aO sjj (aO (sizeOrdS sig g cx ev dev) (aO sd (nl g)))))
                (sCon (aO (argOneInv (argsHead (argsTail (sConInv td)))) (aO sjj (nl g))))
tyS sig g cx (ECoerceSize e sc) (TyCoerceSize de dsc) = case sizeSubS sig g cx sc dsc of
    SizeSubSorted s sb -> TyS (sCon (aO (sj (tyS sig g cx e de)) (aO s (nl g)))) sb

-- | The fold gives the 'KernelSorted' record.
kernelSorted :: KernelSorted
kernelSorted =
    KernelSorted
        (\sig g cx t d -> hkS sig g cx t d)
        (\sig g cx e d -> sj (tyS sig g cx e d))
        (\sig g cx k d -> wfkS sig g cx k d)
        (\sig g cx e d -> case tyS sig g cx e d of TyS _ st -> st)
