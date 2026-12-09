{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Substitution preserves sortedness]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A substitution at the head position of a sorted term gives a sorted term.
Let @t@ be sorted for the classes @cls0 : cs@ at cutoff @c@. Let @r@ be a
replacement. Let the slots of @r@ that @cls0@ accepts be sorted for @cs@ at
cutoff @c@. Then @substTm4 c r t@ is sorted for @cs@ at cutoff @c@.

The proof is a fold over the term. It keeps two cutoffs: @c@ is the variable
that the substitution removes, and @e@ is the cutoff of the position that the
fold checks. Always @c <= e@. A binder raises both by one and shifts the
replacement. So the replacement must stay sorted under a shift at any cutoff
that is at most @e@ ('occShiftTm').

Only the slots that @cls0@ accepts are used, because only those are read from
@r@. The other slots hold dummies. See Note [Generic identity law] in
"DHCore.Dep.Logical.SortedId".
-}
module DHCore.Dep.Logical.SortedSubst (
    ReplOcc (..),
    ReplSorted (..),
    pickShift (..),
    replOccShift (..),
    occShiftTm (..),
    occShiftTms (..),
    occShiftArg (..),
    occShiftArgs (..),
    occSubstTm (..),
    occSubstTms (..),
    occSubstArg (..),
    occSubstArgs (..),
    substSortedL (..),
    substSorted (..),
) where

import DHCore.Arith (Dich (..), LE (..), dich, invLESucc, leRefl, leSuccR, leTrans, shiftVarGe, shiftVarLt, thickEq, thickGt, thickLt)
import DHCore.Dep.Desc (Arg4 (..), Repl4 (..), Tm4 (..), VarSort (..), pick4 (..), shiftArg4 (..), shiftArgs4 (..), shiftRepl4 (..), shiftTm4 (..), shiftTms4 (..), substArg4 (..), substArgs4 (..), substTm4 (..), substTms4 (..))
import DHCore.Dep.Logical.SortedId
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (Neq (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The slots of @r@ that @cls0@ accepts have no bad occurrence of the variable @e@.
type ReplOcc :: forall {tag}. Nat -> Cls -> Cls -> Repl4 tag -> Type
data ReplOcc e cls cls0 r where
    ReplOcc :: (forall v. Accepts cls0 v -> OccTm4 e cls (pick4 v r)) -> ReplOcc e cls cls0 r

-- | The slots of @r@ that @cls0@ accepts are sorted for @cs@ at cutoff @e@.
type ReplSorted :: forall {tag}. Nat -> List Cls -> Cls -> Repl4 tag -> Type
data ReplSorted e cs cls0 r where
    ReplSorted :: (forall v. Accepts cls0 v -> SortedL e cs (pick4 v r)) -> ReplSorted e cs cls0 r

-- | A shift of the replacement at @Zero@ shifts each slot.
pickShift :: forall {tag}. foreach (v :: VarSort) (r :: Repl4 tag) -> pick4 v (shiftRepl4 Zero r) :~: shiftTm4 Zero (pick4 v r)
pickShift VTy (Repl4 _ _ _ _ _ _) = Refl
pickShift VCo (Repl4 _ _ _ _ _ _) = Refl
pickShift VRCo (Repl4 _ _ _ _ _ _) = Refl
pickShift VEx (Repl4 _ _ _ _ _ _) = Refl
pickShift VSizeOrd (Repl4 _ _ _ _ _ _) = Refl
pickShift VSizeSub (Repl4 _ _ _ _ _ _) = Refl

-- | 'ReplOcc' survives a shift of the replacement at @Zero@.
replOccShift :: forall {tag} cls cls0. foreach (e :: Nat) (r :: Repl4 tag) -> ReplOcc e cls cls0 r -> ReplOcc (Succ e) cls cls0 (shiftRepl4 Zero r)
replOccShift e r (ReplOcc f) =
    ReplOcc
        ( \acc -> case acc of
            AccTy -> shiftPick e VTy r (f acc)
            AccEx -> shiftPick e VEx r (f acc)
            AccCo -> shiftPick e VCo r (f acc)
            AccRCo -> shiftPick e VRCo r (f acc)
            AccSzO -> shiftPick e VSizeOrd r (f acc)
            AccSzS -> shiftPick e VSizeSub r (f acc)
        )

-- | One slot of 'replOccShift'.
shiftPick :: forall {tag} cls. foreach (e :: Nat) (v :: VarSort) (r :: Repl4 tag) -> OccTm4 e cls (pick4 v r) -> OccTm4 (Succ e) cls (pick4 v (shiftRepl4 Zero r))
shiftPick e v r o = case pickShift v r of
    Refl -> occShiftTm Zero e (pick4 v r) LEZero o

-- | A shift at a cutoff @d <= e@ moves the occurrences of @e@ to @Succ e@.
occShiftTm :: forall {tag} cls. foreach (d :: Nat) (e :: Nat) (t :: Tm4 tag) -> LE d e -> OccTm4 e cls t -> OccTm4 (Succ e) cls (shiftTm4 d t)
occShiftTm d e (DVar v _) le (OccHit4 acc) = case shiftVarGe d e le of
    Refl -> OccHit4 acc
occShiftTm d e (DVar v x) le (OccNeq4 (NeqLt lt)) = case shiftVarGe d x (leTrans le (leTrans (leSuccR (leRefl e)) lt)) of
    Refl -> OccNeq4 (NeqLt (LESucc lt))
occShiftTm d e (DVar v x) le (OccNeq4 (NeqGt lt)) = case dich d x of
    DichLe dx -> case shiftVarGe d x dx of
        Refl -> OccNeq4 (NeqGt (LESucc lt))
    DichGt xd -> case shiftVarLt d x xd of
        Refl -> OccNeq4 (NeqGt (leSuccR lt))
occShiftTm d e (DCon _ as) le (OccCon4 o) = OccCon4 (occShiftArgs d e as le o)

-- | 'occShiftTm' on a list of terms.
occShiftTms :: forall {tag} cls. foreach (d :: Nat) (e :: Nat) (ts :: List (Tm4 tag)) -> LE d e -> OccTms4 e cls ts -> OccTms4 (Succ e) cls (shiftTms4 d ts)
occShiftTms _ _ [] _ OccTmsNil4 = OccTmsNil4
occShiftTms d e (t : ts) le (OccTmsCons4 o os) = OccTmsCons4 (occShiftTm d e t le o) (occShiftTms d e ts le os)

-- | 'occShiftTm' on one constructor field.
occShiftArg :: forall {tag} cls. foreach (d :: Nat) (e :: Nat) (a :: Arg4 tag) -> LE d e -> OccArg4 e cls a -> OccArg4 (Succ e) cls (shiftArg4 d a)
occShiftArg d e (AOne t) le (OccOne4 o) = OccOne4 (occShiftTm d e t le o)
occShiftArg d e (AMany ts) le (OccMany4 o) = OccMany4 (occShiftTms d e ts le o)
occShiftArg d e (AUnder a) le (OccUnder4 o) = OccUnder4 (occShiftArg (Succ d) (Succ e) a (LESucc le) o)

-- | 'occShiftTm' on a list of constructor fields.
occShiftArgs :: forall {tag} cls. foreach (d :: Nat) (e :: Nat) (as :: List (Arg4 tag)) -> LE d e -> OccArgs4 e cls as -> OccArgs4 (Succ e) cls (shiftArgs4 d as)
occShiftArgs _ _ [] _ OccArgsNil4 = OccArgsNil4
occShiftArgs d e (a : as) le (OccArgsCons4 o os) = OccArgsCons4 (occShiftArg d e a le o) (occShiftArgs d e as le os)

-- | Substitution at @c <= e@ moves the occurrences of @Succ e@ to @e@.
occSubstTm ::
    forall {tag} cls cls0.
    foreach (c :: Nat) (e :: Nat) (r :: Repl4 tag) (t :: Tm4 tag) ->
    LE c e ->
    OccTm4 c cls0 t ->
    OccTm4 (Succ e) cls t ->
    ReplOcc e cls cls0 r ->
    OccTm4 e cls (substTm4 c r t)
occSubstTm c e r (DVar v _) le (OccHit4 acc) _ (ReplOcc f) = case thickEq c of
    Refl -> f acc
occSubstTm c e r (DVar v x) le (OccNeq4 (NeqGt lt)) _ _ = case thickLt c x lt of
    Refl -> OccNeq4 (NeqGt (leTrans lt le))
occSubstTm c e r (DVar v x) le (OccNeq4 (NeqLt lt)) hs _ = case x of
    Zero -> case lt of {}
    Succ x' -> case thickGt c x' (invLESucc lt) of
        Refl -> case hs of
            OccNeq4 (NeqLt lt2) -> OccNeq4 (NeqLt (invLESucc lt2))
            OccNeq4 (NeqGt lt2) -> OccNeq4 (NeqGt (invLESucc lt2))
            OccHit4 acc -> OccHit4 acc
occSubstTm c e r (DCon _ as) le (OccCon4 o0) (OccCon4 o) rp = OccCon4 (occSubstArgs c e r as le o0 o rp)

-- | 'occSubstTm' on a list of terms.
occSubstTms ::
    forall {tag} cls cls0.
    foreach (c :: Nat) (e :: Nat) (r :: Repl4 tag) (ts :: List (Tm4 tag)) ->
    LE c e ->
    OccTms4 c cls0 ts ->
    OccTms4 (Succ e) cls ts ->
    ReplOcc e cls cls0 r ->
    OccTms4 e cls (substTms4 c r ts)
occSubstTms _ _ _ [] _ OccTmsNil4 OccTmsNil4 _ = OccTmsNil4
occSubstTms c e r (t : ts) le (OccTmsCons4 o0 os0) (OccTmsCons4 o os) rp =
    OccTmsCons4 (occSubstTm c e r t le o0 o rp) (occSubstTms c e r ts le os0 os rp)

-- | 'occSubstTm' on one constructor field.
occSubstArg ::
    forall {tag} cls cls0.
    foreach (c :: Nat) (e :: Nat) (r :: Repl4 tag) (a :: Arg4 tag) ->
    LE c e ->
    OccArg4 c cls0 a ->
    OccArg4 (Succ e) cls a ->
    ReplOcc e cls cls0 r ->
    OccArg4 e cls (substArg4 c r a)
occSubstArg c e r (AOne t) le (OccOne4 o0) (OccOne4 o) rp = OccOne4 (occSubstTm c e r t le o0 o rp)
occSubstArg c e r (AMany ts) le (OccMany4 o0) (OccMany4 o) rp = OccMany4 (occSubstTms c e r ts le o0 o rp)
occSubstArg c e r (AUnder a) le (OccUnder4 o0) (OccUnder4 o) rp =
    OccUnder4 (occSubstArg (Succ c) (Succ e) (shiftRepl4 Zero r) a (LESucc le) o0 o (replOccShift e r rp))

-- | 'occSubstTm' on a list of constructor fields.
occSubstArgs ::
    forall {tag} cls cls0.
    foreach (c :: Nat) (e :: Nat) (r :: Repl4 tag) (as :: List (Arg4 tag)) ->
    LE c e ->
    OccArgs4 c cls0 as ->
    OccArgs4 (Succ e) cls as ->
    ReplOcc e cls cls0 r ->
    OccArgs4 e cls (substArgs4 c r as)
occSubstArgs _ _ _ [] _ OccArgsNil4 OccArgsNil4 _ = OccArgsNil4
occSubstArgs c e r (a : as) le (OccArgsCons4 o0 os0) (OccArgsCons4 o os) rp =
    OccArgsCons4 (occSubstArg c e r a le o0 o rp) (occSubstArgs c e r as le os0 os rp)

-- | The head position of a sorted replacement gives 'ReplOcc'.
replHead :: forall {tag} cls cs cls0 (r :: Repl4 tag) e. ReplSorted e (cls : cs) cls0 r -> ReplOcc e cls cls0 r
replHead (ReplSorted f) = ReplOcc (\acc -> case f acc of SortCons o _ -> o)

-- | The tail positions of a sorted replacement are sorted one cutoff higher.
replTail :: forall {tag} cls cs cls0 (r :: Repl4 tag) e. ReplSorted e (cls : cs) cls0 r -> ReplSorted (Succ e) cs cls0 r
replTail (ReplSorted f) = ReplSorted (\acc -> case f acc of SortCons _ rest -> rest)

-- | Substitution at @c <= e@ preserves sortedness at cutoff @Succ e@ and above.
substSortedL ::
    forall {tag} cls0 cs.
    foreach (c :: Nat) (e :: Nat) (r :: Repl4 tag) (t :: Tm4 tag) ->
    LE c e ->
    OccTm4 c cls0 t ->
    SortedL (Succ e) cs t ->
    ReplSorted e cs cls0 r ->
    SortedL e cs (substTm4 c r t)
substSortedL _ _ _ _ _ _ SortNil _ = SortNil
substSortedL c e r t le o0 (SortCons o rest) rp =
    SortCons (occSubstTm c e r t le o0 o (replHead rp)) (substSortedL c (Succ e) r t (leSuccR le) o0 rest (replTail rp))

-- | Substitution at the head position preserves sortedness.
substSorted ::
    forall {tag} cls0 cs.
    foreach (c :: Nat) (r :: Repl4 tag) (t :: Tm4 tag) ->
    SortedL c (cls0 : cs) t ->
    ReplSorted c cs cls0 r ->
    SortedL c cs (substTm4 c r t)
substSorted c r t (SortCons o0 rest) rp = substSortedL c c r t (leRefl c) o0 rest rp
