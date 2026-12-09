{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Generic identity law]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module proves the identity law of the list action on the generic term
'Tm4' of "DHCore.Dep.Desc". The kernel syntax embeds into 'Tm4'. The
transport is a separate step.

'act4' is the list action. The nil clause shifts @m@ times at cutoff @c@,
where @m@ is the length of the target. The cons clause substitutes the head
replacement, shifted @c@ times, at cutoff @c@ into the action of the tail at
cutoff @Succ c@.

The identity list stores the replacement at position @j@ as the variable @j@.
The tail of a list is stored shifted by one. So the tail at cutoff @Succ c@
does not give the identity. It gives a shift by @Succ k@ at cutoff @Succ c@.
The law has this offset @k@ for that reason:

> Target m k rs, FixL cs rs k, SortedL c cs t
>   ==> act4 m c rs t == shiftTm4N k c t

At @k = 0@ and @m = length rs@ this is the identity law.

The law needs the term to be sorted. A variable occurrence of sort @v@ at
position @j@ meets the slot @v@ of the replacement @j@. That slot is the
variable only if the class of position @j@ accepts @v@ ('Accepts', 'HitFix').
The other slots hold dummies. 'SortedL' states the condition. It has one
'OccTm4' for each position, at cutoff @c + j@.

The head lemma 'headTm4' is the one-step law. A shift by @Succ k@ at cutoff
@Succ c@ followed by the substitution at @c@ is a shift by @k@ at cutoff @c@,
if every occurrence of the variable @c@ has an accepted sort.
-}
module DHCore.Dep.Logical.SortedId (
    shiftVarN (..),
    shiftTm4N (..),
    shiftTms4N (..),
    shiftArg4N (..),
    shiftArgs4N (..),
    shiftReplN4 (..),
    act4 (..),
    Cls (..),
    Accepts (..),
    OccTm4 (..),
    OccTms4 (..),
    OccArg4 (..),
    OccArgs4 (..),
    HitFix (..),
    SortedL (..),
    FixL (..),
    Target (..),
    shiftVarNLt (..),
    shiftVarNGe (..),
    leAddL (..),
    hitPick (..),
    hitShift (..),
    hitShiftN (..),
    headTm4 (..),
    headTms4 (..),
    headArg4 (..),
    headArgs4 (..),
    lawTm4 (..),
) where

import DHCore.Arith (LE (..), LTNat, leRefl, leSuccR, leTrans, plusComm, plusSucc, shiftVarGe, shiftVarLt, thickEq, thickGt, thickLt)
import DHCore.Dep.Desc (Arg4 (..), Repl4 (..), Tm4 (..), VarSort (..), pick4 (..), shiftRepl4 (..), substArg4 (..), substArgs4 (..), substTm4 (..), substTms4 (..))
import DHCore.Type (shiftVar (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Order.Dependent (Neq (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | @k@ shifts of a variable at cutoff @c@.
shiftVarN :: Nat -> Nat -> Nat -> Nat
shiftVarN Zero _ x = x
shiftVarN (Succ k) c x = shiftVar c (shiftVarN k c x)

-- | @k@ shifts at cutoff @c@.
shiftTm4N :: forall {tag}. Nat -> Nat -> Tm4 tag -> Tm4 tag
shiftTm4N k c (DVar v x) = DVar v (shiftVarN k c x)
shiftTm4N k c (DCon tag as) = DCon tag (shiftArgs4N k c as)

-- | 'shiftTm4N' on a list of terms.
shiftTms4N :: forall {tag}. Nat -> Nat -> List (Tm4 tag) -> List (Tm4 tag)
shiftTms4N _ _ [] = []
shiftTms4N k c (t : ts) = shiftTm4N k c t : shiftTms4N k c ts

-- | 'shiftTm4N' on one constructor field.
shiftArg4N :: forall {tag}. Nat -> Nat -> Arg4 tag -> Arg4 tag
shiftArg4N k c (AOne t) = AOne (shiftTm4N k c t)
shiftArg4N k c (AMany ts) = AMany (shiftTms4N k c ts)
shiftArg4N k c (AUnder a) = AUnder (shiftArg4N k (Succ c) a)

-- | 'shiftArg4N' on a list of constructor fields.
shiftArgs4N :: forall {tag}. Nat -> Nat -> List (Arg4 tag) -> List (Arg4 tag)
shiftArgs4N _ _ [] = []
shiftArgs4N k c (a : as) = shiftArg4N k c a : shiftArgs4N k c as

-- | @k@ shifts of a replacement record at cutoff @Zero@.
shiftReplN4 :: forall {tag}. Nat -> Repl4 tag -> Repl4 tag
shiftReplN4 Zero s = s
shiftReplN4 (Succ n) s = shiftRepl4 Zero (shiftReplN4 n s)

-- | The list action on a generic term. See Note [Generic identity law].
act4 :: forall {tag}. Nat -> Nat -> List (Repl4 tag) -> Tm4 tag -> Tm4 tag
act4 m c [] t = shiftTm4N m c t
act4 m c (r : rs) t = substTm4 c (shiftReplN4 c r) (act4 m (Succ c) rs t)

-- | The class of a position of the identity list.
data Cls = CTm | CCo | CRCo | CSzO | CSzS

-- | The variable sorts that a class accepts.
type Accepts :: Cls -> VarSort -> Type
data Accepts cls v where
    AccTy :: Accepts CTm VTy
    AccEx :: Accepts CTm VEx
    AccCo :: Accepts CCo VCo
    AccRCo :: Accepts CRCo VRCo
    AccSzO :: Accepts CSzO VSizeOrd
    AccSzS :: Accepts CSzS VSizeSub

-- | Every occurrence of the variable @c@ has a sort that the class accepts.
type OccTm4 :: forall {tag}. Nat -> Cls -> Tm4 tag -> Type
data OccTm4 c cls t where
    OccNeq4 :: Neq c x -> OccTm4 c cls (DVar v x)
    OccHit4 :: Accepts cls v -> OccTm4 c cls (DVar v c)
    OccCon4 :: OccArgs4 c cls as -> OccTm4 c cls (DCon tag as)

-- | 'OccTm4' on a list of terms.
type OccTms4 :: forall {tag}. Nat -> Cls -> List (Tm4 tag) -> Type
data OccTms4 c cls ts where
    OccTmsNil4 :: OccTms4 c cls []
    OccTmsCons4 :: OccTm4 c cls t -> OccTms4 c cls ts -> OccTms4 c cls (t : ts)

-- | 'OccTm4' on one constructor field.
type OccArg4 :: forall {tag}. Nat -> Cls -> Arg4 tag -> Type
data OccArg4 c cls a where
    OccOne4 :: OccTm4 c cls t -> OccArg4 c cls (AOne t)
    OccMany4 :: OccTms4 c cls ts -> OccArg4 c cls (AMany ts)
    OccUnder4 :: OccArg4 (Succ c) cls a -> OccArg4 c cls (AUnder a)

-- | 'OccTm4' on a list of constructor fields.
type OccArgs4 :: forall {tag}. Nat -> Cls -> List (Arg4 tag) -> Type
data OccArgs4 c cls as where
    OccArgsNil4 :: OccArgs4 c cls []
    OccArgsCons4 :: OccArg4 c cls a -> OccArgs4 c cls as -> OccArgs4 c cls (a : as)

-- | The slots that the class accepts hold the variable @y@.
type HitFix :: forall {tag}. Cls -> Repl4 tag -> Nat -> Type
data HitFix cls r y where
    HitTm :: HitFix CTm ('Repl4 (DVar VTy y) co rco (DVar VEx y) so ss) y
    HitCo :: HitFix CCo ('Repl4 t (DVar VCo y) rco e so ss) y
    HitRCo :: HitFix CRCo ('Repl4 t co (DVar VRCo y) e so ss) y

-- | The term is sorted for the positions @c@, @Succ c@, and so on.
type SortedL :: forall {tag}. Nat -> List Cls -> Tm4 tag -> Type
data SortedL c cs t where
    SortNil :: SortedL c [] t
    SortCons :: OccTm4 c cls t -> SortedL (Succ c) cs t -> SortedL c (cls : cs) t

-- | The replacement at position @j@ holds the variable @k + j@ in its accepted slots.
type FixL :: forall {tag}. List Cls -> List (Repl4 tag) -> Nat -> Type
data FixL cs rs k where
    FixNil :: FixL [] [] k
    FixCons :: HitFix cls r k -> FixL cs rs (Succ k) -> FixL (cls : cs) (r : rs) k

-- | The target length @m@ is @k@ plus the length of the list.
type Target :: forall {tag}. Nat -> Nat -> List (Repl4 tag) -> Type
data Target m k rs where
    TgtNil :: Target k k []
    TgtCons :: Target m (Succ k) rs -> Target m k (r : rs)

-- | A variable below the cutoff does not move.
shiftVarNLt :: foreach (k :: Nat) (c :: Nat) (x :: Nat) -> LTNat x c -> shiftVarN k c x :~: x
shiftVarNLt Zero _ _ _ = Refl
shiftVarNLt (Succ k) c x lt = case shiftVarNLt k c x lt of
    Refl -> shiftVarLt c x lt

-- | A variable at or above the cutoff moves by @k@.
shiftVarNGe :: foreach (k :: Nat) (c :: Nat) (x :: Nat) -> LE c x -> shiftVarN k c x :~: plus k x
shiftVarNGe Zero _ _ _ = Refl
shiftVarNGe (Succ k) c x le = case shiftVarNGe k c x le of
    Refl -> shiftVarGe c (plus k x) (leTrans le (leAddL k x))

-- | @x@ is at most @plus k x@.
leAddL :: foreach (k :: Nat) (x :: Nat) -> LE x (plus k x)
leAddL Zero x = leRefl x
leAddL (Succ k) x = leSuccR (leAddL k x)

-- | An accepted sort selects the variable.
hitPick :: forall {tag} cls (r :: Repl4 tag) y v. HitFix cls r y -> Accepts cls v -> pick4 v r :~: DVar v y
hitPick HitTm AccTy = Refl
hitPick HitTm AccEx = Refl
hitPick HitCo AccCo = Refl
hitPick HitRCo AccRCo = Refl

-- | Shifting a replacement at @Zero@ moves the variable by one.
hitShift :: forall {tag} cls (r :: Repl4 tag) y. HitFix cls r y -> HitFix cls (shiftRepl4 Zero r) (Succ y)
hitShift HitTm = HitTm
hitShift HitCo = HitCo
hitShift HitRCo = HitRCo

-- | Shifting a replacement @c@ times moves the variable by @c@.
hitShiftN :: forall {tag} cls (r :: Repl4 tag) k. foreach (c :: Nat) -> HitFix cls r k -> HitFix cls (shiftReplN4 c r) (plus c k)
hitShiftN Zero h = h
hitShiftN (Succ c) h = hitShift (hitShiftN c h)

-- | The head lemma. See Note [Generic identity law].
headTm4 ::
    forall {tag} cls (r :: Repl4 tag).
    foreach (c :: Nat) (k :: Nat) (y :: Nat) (t :: Tm4 tag) ->
    y :~: plus k c ->
    HitFix cls r y ->
    OccTm4 c cls t ->
    substTm4 c r (shiftTm4N (Succ k) (Succ c) t) :~: shiftTm4N k c t
headTm4 c k _ (DVar v x) _ _ (OccNeq4 (NeqLt lt)) =
    case shiftVarNGe (Succ k) (Succ c) x lt of
        Refl -> case shiftVarNGe k c x (leTrans (leSuccR (leRefl c)) lt) of
            Refl -> case thickGt c (plus k x) (leTrans (leTrans (leSuccR (leRefl c)) lt) (leAddL k x)) of
                Refl -> Refl
headTm4 c k _ (DVar v x) _ _ (OccNeq4 (NeqGt lt)) =
    case shiftVarNLt (Succ k) (Succ c) x (leSuccR lt) of
        Refl -> case shiftVarNLt k c x lt of
            Refl -> case thickLt c x lt of
                Refl -> Refl
headTm4 c k y (DVar v _) eq hf (OccHit4 acc) =
    case shiftVarNLt (Succ k) (Succ c) c (leRefl (Succ c)) of
        Refl -> case shiftVarNGe k c c (leRefl c) of
            Refl -> case thickEq c of
                Refl -> case hitPick hf acc of
                    Refl -> case eq of Refl -> Refl
headTm4 c k y (DCon tag as) eq hf (OccCon4 o) =
    case headArgs4 c k y as eq hf o of
        Refl -> Refl

-- | 'headTm4' on a list of terms.
headTms4 ::
    forall {tag} cls (r :: Repl4 tag).
    foreach (c :: Nat) (k :: Nat) (y :: Nat) (ts :: List (Tm4 tag)) ->
    y :~: plus k c ->
    HitFix cls r y ->
    OccTms4 c cls ts ->
    substTms4 c r (shiftTms4N (Succ k) (Succ c) ts) :~: shiftTms4N k c ts
headTms4 _ _ _ [] _ _ OccTmsNil4 = Refl
headTms4 c k y (t : ts) eq hf (OccTmsCons4 o os) =
    case headTm4 c k y t eq hf o of
        Refl -> case headTms4 c k y ts eq hf os of
            Refl -> Refl

-- | 'headTm4' on one constructor field.
headArg4 ::
    forall {tag} cls (r :: Repl4 tag).
    foreach (c :: Nat) (k :: Nat) (y :: Nat) (a :: Arg4 tag) ->
    y :~: plus k c ->
    HitFix cls r y ->
    OccArg4 c cls a ->
    substArg4 c r (shiftArg4N (Succ k) (Succ c) a) :~: shiftArg4N k c a
headArg4 c k y (AOne t) eq hf (OccOne4 o) = case headTm4 c k y t eq hf o of Refl -> Refl
headArg4 c k y (AMany ts) eq hf (OccMany4 o) = case headTms4 c k y ts eq hf o of Refl -> Refl
headArg4 c k y (AUnder a) eq hf (OccUnder4 o) =
    case eq of
        Refl -> case plusSucc k c of
            Refl -> case headArg4 (Succ c) k (plus k (Succ c)) a (plusSucc k c) (hitShift hf) o of
                Refl -> Refl

-- | 'headTm4' on a list of constructor fields.
headArgs4 ::
    forall {tag} cls (r :: Repl4 tag).
    foreach (c :: Nat) (k :: Nat) (y :: Nat) (as :: List (Arg4 tag)) ->
    y :~: plus k c ->
    HitFix cls r y ->
    OccArgs4 c cls as ->
    substArgs4 c r (shiftArgs4N (Succ k) (Succ c) as) :~: shiftArgs4N k c as
headArgs4 _ _ _ [] _ _ OccArgsNil4 = Refl
headArgs4 c k y (a : as) eq hf (OccArgsCons4 o os) =
    case headArg4 c k y a eq hf o of
        Refl -> case headArgs4 c k y as eq hf os of
            Refl -> Refl

-- | The identity law at cutoff @c@ with offset @k@. See Note [Generic identity law].
lawTm4 ::
    forall {tag} cs.
    foreach (m :: Nat) (c :: Nat) (k :: Nat) (rs :: List (Repl4 tag)) (t :: Tm4 tag) ->
    Target m k rs ->
    FixL cs rs k ->
    SortedL c cs t ->
    act4 m c rs t :~: shiftTm4N k c t
lawTm4 _ _ _ [] _ TgtNil FixNil SortNil = Refl
lawTm4 m c k (r : rs) t (TgtCons tg) (FixCons hf fl) (SortCons oc sl) =
    case lawTm4 m (Succ c) (Succ k) rs t tg fl sl of
        Refl -> headTm4 c k (plus c k) t (plusComm c k) (hitShiftN c hf) oc
