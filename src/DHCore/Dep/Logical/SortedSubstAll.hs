{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Substitution of a fully sorted replacement]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'DHCore.Dep.Logical.SortedSubst.substSorted' needs the occurrences of the
substituted variable to have an accepted sort, and it reads only the accepted
slots of the replacement. A result type of a typing rule does not give that
information. For example, the type @TPi tm vis mp a b@ of a function says
nothing about the occurrences of the bound variable in @b@.

The kernel replacements ('termRepl', 'typeRepl', 'coerRepl', 'repRepl') have
dummy slots. Each dummy is a closed constant that is sorted at every cutoff.
So the whole record is sorted, not only the accepted slots. Then no
occurrence condition is needed: a variable with a wrong sort is replaced by
a sorted dummy. 'ReplSortedAll' states that all six slots are sorted. The
lemma 'substSortedL' is 'DHCore.Dep.Logical.SortedSubst.substSortedL' without
the head condition.
-}
module DHCore.Dep.Logical.SortedSubstAll (
    ReplOccAll (..),
    ReplSortedAll (..),
    roaPick (..),
    rsa6 (..),
    replOccAllShift (..),
    occSubstAllTm (..),
    occSubstAllTms (..),
    occSubstAllArg (..),
    occSubstAllArgs (..),
    substSortedAll (..),
    dummyTySorted (..),
    dummyCoSorted (..),
    dummyRCoSorted (..),
    dummyExSorted (..),
    dummySzOSorted (..),
    dummySzSSorted (..),
    termReplAll (..),
    typeReplAll (..),
    coerReplAll (..),
    repReplAll (..),
    substSortedAllTy (..),
    instTmSorted (..),
    instTySorted (..),
    instCoSorted (..),
    instRCoSorted (..),
    lowerTySorted (..),
) where

import DHCore.Arith (LE (..), Tri (..), invLESucc, leRefl, leSuccR, leTrans, thickEq, thickGt, thickLt, tri)
import DHCore.Dep.Desc (Arg4 (..), Repl4 (..), Tm4 (..), VarSort (..), pick4 (..), shiftRepl4 (..), substArg4 (..), substArgs4 (..), substTm4 (..), substTms4 (..))
import DHCore.Dep.Logical.SortedComb
import DHCore.Dep.Logical.SortedId
import DHCore.Dep.Logical.SortedSubst (occShiftTm (..), pickShift (..))
import DHCore.Dep.Logical.SortedSubstKernel (sortedReflect (..), sortedUnreflect (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Syntax.Desc (toDescCo (..), toDescE (..), toDescRCo (..), toDescRepl (..), toDescSizeOrd (..), toDescSizeSub (..), toDescTy (..))
import DHCore.Dep.Syntax.DescLaws (toSubstTy (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (Neq (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Every slot of the replacement has no bad occurrence of the variable @e@.
type ReplOccAll :: forall {tag}. Nat -> Cls -> Repl4 tag -> Type
data ReplOccAll e cls r where
    ROA :: (foreach (v :: VarSort) -> OccTm4 e cls (pick4 v r)) -> ReplOccAll e cls r

-- | Every slot of the replacement is sorted for @cs@ at cutoff @e@.
type ReplSortedAll :: forall {tag}. Nat -> List Cls -> Repl4 tag -> Type
data ReplSortedAll e cs r where
    RSA :: (foreach (v :: VarSort) -> SortedL e cs (pick4 v r)) -> ReplSortedAll e cs r

-- | The six slots of a replacement are sorted.
rsa6 ::
    forall {tag} e cs (t :: Tm4 tag) co rco x so ss.
    SortedL e cs t ->
    SortedL e cs co ->
    SortedL e cs rco ->
    SortedL e cs x ->
    SortedL e cs so ->
    SortedL e cs ss ->
    ReplSortedAll e cs ('Repl4 t co rco x so ss)
rsa6 a b c d f g =
    RSA
        ( \v -> case v of
            VTy -> a
            VCo -> b
            VRCo -> c
            VEx -> d
            VSizeOrd -> f
            VSizeSub -> g
        )

-- | The slot of a sort.
roaPick :: forall {tag} e cls. foreach (v :: VarSort) (r :: Repl4 tag) -> ReplOccAll e cls r -> OccTm4 e cls (pick4 v r)
roaPick v _ (ROA f) = f v

-- | 'ReplOccAll' survives a shift of the replacement at @Zero@.
replOccAllShift :: forall {tag} cls. foreach (e :: Nat) (r :: Repl4 tag) -> ReplOccAll e cls r -> ReplOccAll (Succ e) cls (shiftRepl4 Zero r)
replOccAllShift e r (ROA f) = ROA (\v -> case pickShift v r of Refl -> occShiftTm Zero e (pick4 v r) LEZero (f v))

-- | Substitution at @c <= e@ moves the occurrences of @Succ e@ to @e@.
occSubstAllTm ::
    forall {tag} cls.
    foreach (c :: Nat) (e :: Nat) (r :: Repl4 tag) (t :: Tm4 tag) ->
    LE c e ->
    OccTm4 (Succ e) cls t ->
    ReplOccAll e cls r ->
    OccTm4 e cls (substTm4 c r t)
occSubstAllTm c e r (DVar v x) le hs rp = case tri c x of
    TriEq Refl -> case thickEq c of
        Refl -> roaPick v r rp
    TriLt lt -> case x of
        Zero -> case lt of {}
        Succ x' -> case thickGt c x' (invLESucc lt) of
            Refl -> case hs of
                OccNeq4 (NeqLt lt2) -> OccNeq4 (NeqLt (invLESucc lt2))
                OccNeq4 (NeqGt lt2) -> OccNeq4 (NeqGt (invLESucc lt2))
                OccHit4 acc -> OccHit4 acc
    TriGt _ Refl lt -> case thickLt c x (LESucc lt) of
        Refl -> OccNeq4 (NeqGt (leTrans (LESucc lt) le))
occSubstAllTm c e r (DCon _ as) le (OccCon4 o) rp = OccCon4 (occSubstAllArgs c e r as le o rp)

-- | 'occSubstAllTm' on a list of terms.
occSubstAllTms ::
    forall {tag} cls.
    foreach (c :: Nat) (e :: Nat) (r :: Repl4 tag) (ts :: List (Tm4 tag)) ->
    LE c e ->
    OccTms4 (Succ e) cls ts ->
    ReplOccAll e cls r ->
    OccTms4 e cls (substTms4 c r ts)
occSubstAllTms _ _ _ [] _ OccTmsNil4 _ = OccTmsNil4
occSubstAllTms c e r (t : ts) le (OccTmsCons4 o os) rp = OccTmsCons4 (occSubstAllTm c e r t le o rp) (occSubstAllTms c e r ts le os rp)

-- | 'occSubstAllTm' on one constructor field.
occSubstAllArg ::
    forall {tag} cls.
    foreach (c :: Nat) (e :: Nat) (r :: Repl4 tag) (a :: Arg4 tag) ->
    LE c e ->
    OccArg4 (Succ e) cls a ->
    ReplOccAll e cls r ->
    OccArg4 e cls (substArg4 c r a)
occSubstAllArg c e r (AOne t) le (OccOne4 o) rp = OccOne4 (occSubstAllTm c e r t le o rp)
occSubstAllArg c e r (AMany ts) le (OccMany4 o) rp = OccMany4 (occSubstAllTms c e r ts le o rp)
occSubstAllArg c e r (AUnder a) le (OccUnder4 o) rp =
    OccUnder4 (occSubstAllArg (Succ c) (Succ e) (shiftRepl4 Zero r) a (LESucc le) o (replOccAllShift e r rp))

-- | 'occSubstAllTm' on a list of constructor fields.
occSubstAllArgs ::
    forall {tag} cls.
    foreach (c :: Nat) (e :: Nat) (r :: Repl4 tag) (as :: List (Arg4 tag)) ->
    LE c e ->
    OccArgs4 (Succ e) cls as ->
    ReplOccAll e cls r ->
    OccArgs4 e cls (substArgs4 c r as)
occSubstAllArgs _ _ _ [] _ OccArgsNil4 _ = OccArgsNil4
occSubstAllArgs c e r (a : as) le (OccArgsCons4 o os) rp = OccArgsCons4 (occSubstAllArg c e r a le o rp) (occSubstAllArgs c e r as le os rp)

-- | The head position of a sorted replacement gives 'ReplOccAll'.
rsaHead :: forall {tag} cls cs (r :: Repl4 tag) e. ReplSortedAll e (cls : cs) r -> ReplOccAll e cls r
rsaHead (RSA f) = ROA (\v -> case f v of SortCons o _ -> o)

-- | The tail positions of a sorted replacement are sorted one cutoff higher.
rsaTail :: forall {tag} cls cs (r :: Repl4 tag) e. ReplSortedAll e (cls : cs) r -> ReplSortedAll (Succ e) cs r
rsaTail (RSA f) = RSA (\v -> case f v of SortCons _ r -> r)

-- | Substitution at @c <= e@ preserves sortedness at cutoff @Succ e@ and above.
substSortedAllL ::
    forall {tag} cs.
    foreach (c :: Nat) (e :: Nat) (r :: Repl4 tag) (t :: Tm4 tag) ->
    LE c e ->
    SortedL (Succ e) cs t ->
    ReplSortedAll e cs r ->
    SortedL e cs (substTm4 c r t)
substSortedAllL _ _ _ _ _ SortNil _ = SortNil
substSortedAllL c e r t le (SortCons o rest) rp =
    SortCons (occSubstAllTm c e r t le o (rsaHead rp)) (substSortedAllL c (Succ e) r t (leSuccR le) rest (rsaTail rp))

-- | Substitution at the head position preserves sortedness.
substSortedAll ::
    forall {tag} cs.
    foreach (c :: Nat) (r :: Repl4 tag) (t :: Tm4 tag) ->
    SortedL (Succ c) cs t ->
    ReplSortedAll c cs r ->
    SortedL c cs (substTm4 c r t)
substSortedAll c r t rest rp = substSortedAllL c c r t (leRefl c) rest rp

-- | The dummy type is sorted at every cutoff.
dummyTySorted ::
    forall c cs.
    foreach (c :: Nat) (cs :: List Cls) ->
    SortedL c cs (toDescTy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
dummyTySorted c cs =
    sCon
        ( argsCons
            (argOne (sCon (argsCons (argOne (k0' cs)) (argsNil cs))))
            ( argsCons
                (argOne (k0' cs))
                ( argsCons
                    ( argUnder
                        ( argOne
                            ( sCon
                                ( argsCons
                                    (argOne (sCon (argsCons (argOne (k0' cs)) (argsNil cs))))
                                    ( argsCons
                                        (argOne (k0' cs))
                                        (argsCons (argOne (sBelow cs (Succ c) Zero (LESucc LEZero))) (argsCons (argOne (sBelow cs (Succ c) Zero (LESucc LEZero))) (argsNil cs)))
                                    )
                                )
                            )
                        )
                    )
                    (argsNil cs)
                )
            )
        )

-- | A constructor without fields is sorted.
k0' :: forall {tag} c tg. foreach (cs :: List Cls) -> SortedL c cs (DCon tg ([] :: List (Arg4 tag)))
k0' cs = sCon (argsNil cs)

-- | The dummy coercion is sorted at every cutoff.
dummyCoSorted ::
    forall c cs.
    foreach (c :: Nat) (cs :: List Cls) ->
    SortedL c cs (toDescCo (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
dummyCoSorted c cs = sCon (argsCons (argOne (dummyTySorted c cs)) (argsNil cs))

-- | The dummy representational coercion is sorted at every cutoff.
dummyRCoSorted ::
    forall c cs.
    foreach (c :: Nat) (cs :: List Cls) ->
    SortedL c cs (toDescRCo (RCoSub (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))))
dummyRCoSorted c cs = sCon (argsCons (argOne (dummyCoSorted c cs)) (argsNil cs))

-- | The dummy expression is sorted at every cutoff.
dummyExSorted ::
    forall c cs.
    foreach (c :: Nat) (cs :: List Cls) ->
    SortedL c cs (toDescE (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
dummyExSorted c cs = sCon (argsCons (argOne (dummyTySorted c cs)) (argsNil cs))

-- | The dummy size ordering is sorted at every cutoff.
dummySzOSorted :: forall c. foreach (cs :: List Cls) -> SortedL c cs (toDescSizeOrd (SOrdReflLe SortSize TSize0))
dummySzOSorted cs = sCon (argsCons (argOne (k0' cs)) (argsNil cs))

-- | The dummy size subtyping is sorted at every cutoff.
dummySzSSorted :: forall c. foreach (cs :: List Cls) -> SortedL c cs (toDescSizeSub (SubRefl TSize))
dummySzSSorted cs = sCon (argsCons (argOne (k0' cs)) (argsNil cs))

-- | The replacement of a sorted expression is fully sorted.
termReplAll :: foreach (c :: Nat) (cs :: List Cls) (e :: Expr) -> SortedL c cs (toDescE e) -> ReplSortedAll c cs (toDescRepl (termRepl e))
termReplAll c cs e s = rsa6 (sortedReflect e s) (dummyCoSorted c cs) (dummyRCoSorted c cs) s (dummySzOSorted cs) (dummySzSSorted cs)

-- | The replacement of a sorted type is fully sorted.
typeReplAll :: foreach (c :: Nat) (cs :: List Cls) (t :: Ty) -> SortedL c cs (toDescTy t) -> ReplSortedAll c cs (toDescRepl (typeRepl t))
typeReplAll c cs t s =
    rsa6 (sortedReflect (unreflect t) (sortedUnreflect t s)) (dummyCoSorted c cs) (dummyRCoSorted c cs) (sortedUnreflect t s) (dummySzOSorted cs) (dummySzSSorted cs)

-- | The replacement of a sorted coercion is fully sorted.
coerReplAll :: foreach (c :: Nat) (cs :: List Cls) (k :: Co) -> SortedL c cs (toDescCo k) -> ReplSortedAll c cs (toDescRepl (coerRepl k))
coerReplAll c cs _ s = rsa6 (dummyTySorted c cs) s (sCon (argsCons (argOne s) (argsNil cs))) (dummyExSorted c cs) (dummySzOSorted cs) (dummySzSSorted cs)

-- | The replacement of a sorted representational coercion is fully sorted.
repReplAll :: foreach (c :: Nat) (cs :: List Cls) (r :: RCo) -> SortedL c cs (toDescRCo r) -> ReplSortedAll c cs (toDescRepl (repRepl r))
repReplAll c cs _ s = rsa6 (dummyTySorted c cs) (dummyCoSorted c cs) s (dummyExSorted c cs) (dummySzOSorted cs) (dummySzSSorted cs)

-- | Substitution of a fully sorted replacement in a type.
substSortedAllTy ::
    forall cs.
    foreach (c :: Nat) (s :: Repl) (t :: Ty) ->
    SortedL (Succ c) cs (toDescTy t) ->
    ReplSortedAll c cs (toDescRepl s) ->
    SortedL c cs (toDescTy (substTy c s t))
substSortedAllTy c s t o rp = case toSubstTy c s t of
    Refl -> substSortedAll c (toDescRepl s) (toDescTy t) o rp

-- | Instantiate a term binder of a type.
instTmSorted :: forall cs. foreach (cs :: List Cls) (b :: Ty) (e :: Expr) -> SortedL (Succ Zero) cs (toDescTy b) -> SortedL Zero cs (toDescE e) -> SortedL Zero cs (toDescTy (instTm b e))
instTmSorted cs b e sb se = substSortedAllTy Zero (termRepl e) b sb (termReplAll Zero cs e se)

-- | Instantiate a type binder of a type.
instTySorted :: forall cs. foreach (cs :: List Cls) (b :: Ty) (t :: Ty) -> SortedL (Succ Zero) cs (toDescTy b) -> SortedL Zero cs (toDescTy t) -> SortedL Zero cs (toDescTy (instTy b t))
instTySorted cs b t sb st = substSortedAllTy Zero (typeRepl t) b sb (typeReplAll Zero cs t st)

-- | Instantiate a coercion binder of a type.
instCoSorted :: forall cs. foreach (cs :: List Cls) (b :: Ty) (k :: Co) -> SortedL (Succ Zero) cs (toDescTy b) -> SortedL Zero cs (toDescCo k) -> SortedL Zero cs (toDescTy (instCo b k))
instCoSorted cs b k sb sk = substSortedAllTy Zero (coerRepl k) b sb (coerReplAll Zero cs k sk)

-- | Instantiate a representational coercion binder of a type.
instRCoSorted :: forall cs. foreach (cs :: List Cls) (b :: Ty) (r :: RCo) -> SortedL (Succ Zero) cs (toDescTy b) -> SortedL Zero cs (toDescRCo r) -> SortedL Zero cs (toDescTy (instRCo b r))
instRCoSorted cs b r sb sr = substSortedAllTy Zero (repRepl r) b sb (repReplAll Zero cs r sr)

-- | Lowering a type below a binder keeps it sorted.
lowerTySorted :: forall cs. foreach (cs :: List Cls) (b :: Ty) -> SortedL (Succ Zero) cs (toDescTy b) -> SortedL Zero cs (toDescTy (lowerTy b))
lowerTySorted cs b sb =
    substSortedAllTy
        Zero
        (Repl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
        b
        sb
        (rsa6 (dummyTySorted Zero cs) (dummyCoSorted Zero cs) (dummyRCoSorted Zero cs) (dummyExSorted Zero cs) (dummySzOSorted cs) (dummySzSSorted cs))
