{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Coercion-variable masks and their interpretation on the full syntax spine.
module DHCore.Dep.Desc.Mask (
    lookupMask (..),
    orBool (..),
    orMask (..),
    insertMask (..),
    insertMaskWith (..),
    deleteMask (..),
    AllFalseMask (..),
    lookupMaskAllFalse,
    lookupOrMask,
    lookupInsertMask,
    lookupInsertMaskWith,
    lookupDeleteMaskThick,
    eqFalseDec,
    MaskedTm,
    MaskedRepl,
    maskedAllFalse,
    maskedReplAllFalse,
    maskedUnion,
    maskedShift,
    maskedShiftWith,
    maskedReplShiftWith,
    maskedUnshift,
    maskedSubst,
    maskedDec,
    maskedTmSize,
) where

import Control.Monad.Chain.Dependent ((>>=?))
import DHCore.Dep.Desc (Arg4 (..), Repl4 (..), Tm4 (..), VarSort (..), pick4 (..), shiftArg4 (..), shiftArgs4 (..), shiftRepl4 (..), shiftTm4 (..), shiftTms4 (..), substArg4 (..), substArgs4 (..), substTm4 (..), substTms4 (..))
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Read whether de Bruijn index @x@ is forbidden by the mask @m@.
lookupMask :: List Bool -> Nat -> Bool
lookupMask [] _ = False
lookupMask (b : _) Zero = b
lookupMask (_ : m) (Succ x) = lookupMask m x

-- | Boolean disjunction for combining two masks.
orBool :: Bool -> Bool -> Bool
orBool True _ = True
orBool False b = b

-- | Pointwise union of two masks.
orMask :: List Bool -> List Bool -> List Bool
orMask [] m = m
orMask m [] = m
orMask (b1 : m1) (b2 : m2) = orBool b1 b2 : orMask m1 m2

{- | Insert an allowed (@False@) slot at position @c@ into a non-empty mask.
An empty mask stays empty, so @insertMask (Succ c) [True] = [True]@
definitionally.
-}
insertMask :: Nat -> List Bool -> List Bool
insertMask _ [] = []
insertMask Zero m = False : m
insertMask (Succ c) (b : m) = b : insertMask c m

{- | Insert a chosen flag @b@ at position @c@ into a mask. At @Zero@,
@insertMaskWith b Zero m = b : m@ even when @m@ is empty.
-}
insertMaskWith :: Bool -> Nat -> List Bool -> List Bool
insertMaskWith b Zero m = b : m
insertMaskWith _ (Succ _) [] = []
insertMaskWith b (Succ c) (h : m) = h : insertMaskWith b c m

-- | Remove position @c@ from a mask.
deleteMask :: Nat -> List Bool -> List Bool
deleteMask _ [] = []
deleteMask Zero (_ : m) = m
deleteMask (Succ c) (b : m) = b : deleteMask c m

-- | A lookup in an all-false mask is 'False'.
lookupMaskAllFalse :: foreach (m :: List Bool) (x :: Nat) -> AllFalseMask m -> lookupMask m x :~: False
lookupMaskAllFalse [] _ AFNil = Refl
lookupMaskAllFalse (False : _) Zero (AFCons _) = Refl
lookupMaskAllFalse (False : m) (Succ x) (AFCons af) = lookupMaskAllFalse m x af

-- | Witness that every entry of a mask is 'False'.
type AllFalseMask :: List Bool -> Type
data AllFalseMask m where
    AFNil :: AllFalseMask []
    AFCons :: AllFalseMask m -> AllFalseMask (False : m)

-- | Lookup in the union of two masks is 'False' when both lookups are 'False'.
lookupOrMask ::
    foreach (m1 :: List Bool) (m2 :: List Bool) (x :: Nat) ->
    lookupMask m1 x :~: False ->
    lookupMask m2 x :~: False ->
    lookupMask (orMask m1 m2) x :~: False
lookupOrMask [] _ _ _ eq2 = eq2
lookupOrMask (_ : _) [] _ eq1 _ = eq1
lookupOrMask (False : _) (False : _) Zero _ _ = Refl
lookupOrMask (False : _) (True : _) Zero _ eq2 = case eq2 of {}
lookupOrMask (True : _) (_ : _) Zero eq1 _ = case eq1 of {}
lookupOrMask (_ : m1) (_ : m2) (Succ x) eq1 eq2 = lookupOrMask m1 m2 x eq1 eq2

-- | Lookup in an 'insertMask'-shifted mask agrees with the original lookup.
lookupInsertMask ::
    foreach (c :: Nat) (m :: List Bool) (x :: Nat) ->
    lookupMask (insertMask c m) (shiftVar c x) :~: lookupMask m x
lookupInsertMask _ [] _ = Refl
lookupInsertMask Zero (_ : _) _ = Refl
lookupInsertMask (Succ _) (_ : _) Zero = Refl
lookupInsertMask (Succ c) (_ : m) (Succ x) = lookupInsertMask c m x

-- | Lookup in an 'insertMaskWith'-shifted mask agrees with the original lookup.
lookupInsertMaskWith ::
    foreach (b :: Bool) (c :: Nat) (m :: List Bool) (x :: Nat) ->
    lookupMask (insertMaskWith b c m) (shiftVar c x) :~: lookupMask m x
lookupInsertMaskWith _ Zero _ _ = Refl
lookupInsertMaskWith _ (Succ _) [] _ = Refl
lookupInsertMaskWith _ (Succ _) (_ : _) Zero = Refl
lookupInsertMaskWith b (Succ c) (_ : m) (Succ x) = lookupInsertMaskWith b c m x

-- | Lookup in a 'deleteMask'-shrunk mask agrees with the pre-thickening lookup.
lookupDeleteMaskThick ::
    foreach (c :: Nat) (m :: List Bool) (x :: Nat) (y :: Nat) ->
    thick c x :~: Just y ->
    lookupMask (deleteMask c m) y :~: lookupMask m x
lookupDeleteMaskThick Zero _ Zero _ eq = case eq of {}
lookupDeleteMaskThick Zero [] (Succ _) _ Refl = Refl
lookupDeleteMaskThick Zero (_ : _) (Succ _) _ Refl = Refl
lookupDeleteMaskThick (Succ _) [] Zero _ Refl = Refl
lookupDeleteMaskThick (Succ _) (_ : _) Zero _ Refl = Refl
lookupDeleteMaskThick (Succ c) m (Succ x) y eq = case thick c x of
    Nothing -> case eq of {}
    Just z -> case eq of
        Refl -> case m of
            [] -> Refl
            _ : m' -> lookupDeleteMaskThick c m' x z Refl

-- | Decide whether a Boolean is 'False'.
eqFalseDec :: foreach (b :: Bool) -> Maybe (b :~: False)
eqFalseDec False = Just Refl
eqFalseDec True = Nothing

-- | Apply a mask only to the nominal and representational coercion sorts.
isCoercionSort :: VarSort -> Bool
isCoercionSort VCo = True
isCoercionSort VRCo = True
isCoercionSort _ = False

-- | Ignore a flag if this variable sort is exempt from the mask.
maskedFlag :: Bool -> Bool -> Bool
maskedFlag False _ = False
maskedFlag True b = b

-- | No variable is blocked if the lookup finds an allowed index.
maskedFlagAllowed :: foreach (b :: Bool) -> maskedFlag b False :~: False
maskedFlagAllowed False = Refl
maskedFlagAllowed True = Refl

-- | A variable permitted by both masks is permitted by their union.
maskedFlagUnion ::
    foreach (b :: Bool) (m :: List Bool) (n :: List Bool) (x :: Nat) ->
    maskedFlag b (lookupMask m x) :~: False ->
    maskedFlag b (lookupMask n x) :~: False ->
    maskedFlag b (lookupMask (orMask m n) x) :~: False
maskedFlagUnion False _ _ _ _ _ = Refl
maskedFlagUnion True m n x p q = lookupOrMask m n x p q

-- | No masked coercion variable occurs in the term, including annotations.
type MaskedTm :: forall {tag}. List Bool -> Tm4 tag -> Type
data MaskedTm m t where
    MaskVar :: (maskedFlag (isCoercionSort v) (lookupMask m x) :~: False) -> MaskedTm m (DVar v x)
    MaskCon :: MaskedArgs m as -> MaskedTm m (DCon tag as)

-- | The mask holds on every term of a list.
type MaskedTms :: forall {tag}. List Bool -> List (Tm4 tag) -> Type
data MaskedTms m ts where
    MaskTmsNil :: MaskedTms m []
    MaskTmsCons :: MaskedTm m t -> MaskedTms m ts -> MaskedTms m (t : ts)

-- | The mask holds on a constructor field. A binder introduces an allowed index.
type MaskedArg :: forall {tag}. List Bool -> Arg4 tag -> Type
data MaskedArg m a where
    MaskOne :: MaskedTm m t -> MaskedArg m (AOne t)
    MaskMany :: MaskedTms m ts -> MaskedArg m (AMany ts)
    MaskUnder :: MaskedArg (False : m) a -> MaskedArg m (AUnder a)

-- | The mask holds on every field of a constructor.
type MaskedArgs :: forall {tag}. List Bool -> List (Arg4 tag) -> Type
data MaskedArgs m as where
    MaskArgsNil :: MaskedArgs m []
    MaskArgsCons :: MaskedArg m a -> MaskedArgs m as -> MaskedArgs m (a : as)

-- | A mask proof for each of the replacement's variable sorts.
data MaskedReplSlots m (t :: Tm4 tag) (co :: Tm4 tag) (rco :: Tm4 tag) (e :: Tm4 tag) (so :: Tm4 tag) (ss :: Tm4 tag)
    = MaskRepl (MaskedTm m t) (MaskedTm m co) (MaskedTm m rco) (MaskedTm m e) (MaskedTm m so) (MaskedTm m ss)

-- | Every projected replacement satisfies the mask.
type MaskedRepl :: forall {tag}. List Bool -> Repl4 tag -> Type
type MaskedRepl m r = MaskedReplSlots m (pick4 VTy r) (pick4 VCo r) (pick4 VRCo r) (pick4 VEx r) (pick4 VSizeOrd r) (pick4 VSizeSub r)

-- | Force a complete mask witness and count its constructors.
maskedTmSize :: MaskedTm m t -> Int
maskedTmSize (MaskVar Refl) = 1
maskedTmSize (MaskCon as) = 1 + maskedArgsSize as

-- | Force each witness in a list of terms.
maskedTmsSize :: MaskedTms m ts -> Int
maskedTmsSize MaskTmsNil = 1
maskedTmsSize (MaskTmsCons t ts) = 1 + maskedTmSize t + maskedTmsSize ts

-- | Force an argument witness, including any body under a binder.
maskedArgSize :: MaskedArg m a -> Int
maskedArgSize (MaskOne t) = 1 + maskedTmSize t
maskedArgSize (MaskMany ts) = 1 + maskedTmsSize ts
maskedArgSize (MaskUnder a) = 1 + maskedArgSize a

-- | Force each witness in a list of arguments.
maskedArgsSize :: MaskedArgs m as -> Int
maskedArgsSize MaskArgsNil = 1
maskedArgsSize (MaskArgsCons a as) = 1 + maskedArgSize a + maskedArgsSize as

-- | A mask with no forbidden position permits every term.
maskedAllFalse :: forall {tag}. foreach (m :: List Bool) (t :: Tm4 tag) -> AllFalseMask m -> MaskedTm m t
maskedAllFalse m (DVar v x) af = case lookupMaskAllFalse m x af of Refl -> MaskVar (maskedFlagAllowed (isCoercionSort v))
maskedAllFalse m (DCon _ as) af = MaskCon (maskedArgsAllFalse m as af)

-- | A mask with no forbidden position permits every term of a list.
maskedTmsAllFalse :: forall {tag}. foreach (m :: List Bool) (ts :: List (Tm4 tag)) -> AllFalseMask m -> MaskedTms m ts
maskedTmsAllFalse _ [] _ = MaskTmsNil
maskedTmsAllFalse m (t : ts) af = MaskTmsCons (maskedAllFalse m t af) (maskedTmsAllFalse m ts af)

-- | A mask with no forbidden position permits every constructor field.
maskedArgAllFalse :: forall {tag}. foreach (m :: List Bool) (a :: Arg4 tag) -> AllFalseMask m -> MaskedArg m a
maskedArgAllFalse m (AOne t) af = MaskOne (maskedAllFalse m t af)
maskedArgAllFalse m (AMany ts) af = MaskMany (maskedTmsAllFalse m ts af)
maskedArgAllFalse m (AUnder a) af = MaskUnder (maskedArgAllFalse (False : m) a (AFCons af))

-- | A mask with no forbidden position permits every field of a constructor.
maskedArgsAllFalse :: forall {tag}. foreach (m :: List Bool) (as :: List (Arg4 tag)) -> AllFalseMask m -> MaskedArgs m as
maskedArgsAllFalse _ [] _ = MaskArgsNil
maskedArgsAllFalse m (a : as) af = MaskArgsCons (maskedArgAllFalse m a af) (maskedArgsAllFalse m as af)

-- | A mask with no forbidden position permits every replacement.
maskedReplAllFalse :: forall {tag}. foreach (m :: List Bool) (r :: Repl4 tag) -> AllFalseMask m -> MaskedRepl m r
maskedReplAllFalse m (Repl4 t co rco e so ss) af =
    MaskRepl (maskedAllFalse m t af) (maskedAllFalse m co af) (maskedAllFalse m rco af) (maskedAllFalse m e af) (maskedAllFalse m so af) (maskedAllFalse m ss af)

-- | Combine the restrictions from both masks on the same term.
maskedUnion :: forall {tag}. foreach (m :: List Bool) (n :: List Bool) (t :: Tm4 tag) -> MaskedTm m t -> MaskedTm n t -> MaskedTm (orMask m n) t
maskedUnion m n (DVar v x) (MaskVar p) (MaskVar q) = MaskVar (maskedFlagUnion (isCoercionSort v) m n x p q)
maskedUnion m n (DCon _ as) (MaskCon p) (MaskCon q) = MaskCon (maskedArgsUnion m n as p q)

-- | Combine the restrictions from both masks on every term of a list.
maskedTmsUnion :: forall {tag}. foreach (m :: List Bool) (n :: List Bool) (ts :: List (Tm4 tag)) -> MaskedTms m ts -> MaskedTms n ts -> MaskedTms (orMask m n) ts
maskedTmsUnion _ _ [] MaskTmsNil MaskTmsNil = MaskTmsNil
maskedTmsUnion m n (t : ts) (MaskTmsCons p ps) (MaskTmsCons q qs) = MaskTmsCons (maskedUnion m n t p q) (maskedTmsUnion m n ts ps qs)

-- | Combine the restrictions from both masks on the same field.
maskedArgUnion :: forall {tag}. foreach (m :: List Bool) (n :: List Bool) (a :: Arg4 tag) -> MaskedArg m a -> MaskedArg n a -> MaskedArg (orMask m n) a
maskedArgUnion m n (AOne t) (MaskOne p) (MaskOne q) = MaskOne (maskedUnion m n t p q)
maskedArgUnion m n (AMany ts) (MaskMany p) (MaskMany q) = MaskMany (maskedTmsUnion m n ts p q)
maskedArgUnion m n (AUnder a) (MaskUnder p) (MaskUnder q) = MaskUnder (maskedArgUnion (False : m) (False : n) a p q)

-- | Combine the restrictions from both masks on every field of a constructor.
maskedArgsUnion :: forall {tag}. foreach (m :: List Bool) (n :: List Bool) (as :: List (Arg4 tag)) -> MaskedArgs m as -> MaskedArgs n as -> MaskedArgs (orMask m n) as
maskedArgsUnion _ _ [] MaskArgsNil MaskArgsNil = MaskArgsNil
maskedArgsUnion m n (a : as) (MaskArgsCons p ps) (MaskArgsCons q qs) = MaskArgsCons (maskedArgUnion m n a p q) (maskedArgsUnion m n as ps qs)

-- | Lookups still agree when a binder introduces index zero.
underShiftMask ::
    forall m n.
    foreach (c :: Nat) ->
    (foreach (x :: Nat) -> lookupMask n (shiftVar c x) :~: lookupMask m x) ->
    foreach (x :: Nat) ->
    lookupMask (False : n) (shiftVar (Succ c) x) :~: lookupMask (False : m) x
underShiftMask _ _ Zero = Refl
underShiftMask _ agree (Succ x) = agree x

-- | Shift a term when the mask agrees on all shifted indices.
maskedShiftBy :: forall {tag} m n. foreach (c :: Nat) (t :: Tm4 tag) -> (foreach (x :: Nat) -> lookupMask n (shiftVar c x) :~: lookupMask m x) -> MaskedTm m t -> MaskedTm n (shiftTm4 c t)
maskedShiftBy _ (DVar _ x) agree (MaskVar p) = case agree x of Refl -> MaskVar p
maskedShiftBy c (DCon _ as) agree (MaskCon p) = MaskCon (maskedArgsShiftBy c as agree p)

-- | Shift every term of a list using the same index agreement.
maskedTmsShiftBy :: forall {tag} m n. foreach (c :: Nat) (ts :: List (Tm4 tag)) -> (foreach (x :: Nat) -> lookupMask n (shiftVar c x) :~: lookupMask m x) -> MaskedTms m ts -> MaskedTms n (shiftTms4 c ts)
maskedTmsShiftBy _ [] _ MaskTmsNil = MaskTmsNil
maskedTmsShiftBy c (t : ts) agree (MaskTmsCons p ps) = MaskTmsCons (maskedShiftBy c t agree p) (maskedTmsShiftBy c ts agree ps)

-- | Shift a constructor field. A binder shifts the index agreement.
maskedArgShiftBy :: forall {tag} m n. foreach (c :: Nat) (a :: Arg4 tag) -> (foreach (x :: Nat) -> lookupMask n (shiftVar c x) :~: lookupMask m x) -> MaskedArg m a -> MaskedArg n (shiftArg4 c a)
maskedArgShiftBy c (AOne t) agree (MaskOne p) = MaskOne (maskedShiftBy c t agree p)
maskedArgShiftBy c (AMany ts) agree (MaskMany p) = MaskMany (maskedTmsShiftBy c ts agree p)
maskedArgShiftBy c (AUnder a) agree (MaskUnder p) = MaskUnder (maskedArgShiftBy (Succ c) a (underShiftMask @m @n c agree) p)

-- | Shift every constructor field using the same index agreement.
maskedArgsShiftBy :: forall {tag} m n. foreach (c :: Nat) (as :: List (Arg4 tag)) -> (foreach (x :: Nat) -> lookupMask n (shiftVar c x) :~: lookupMask m x) -> MaskedArgs m as -> MaskedArgs n (shiftArgs4 c as)
maskedArgsShiftBy _ [] _ MaskArgsNil = MaskArgsNil
maskedArgsShiftBy c (a : as) agree (MaskArgsCons p ps) = MaskArgsCons (maskedArgShiftBy c a agree p) (maskedArgsShiftBy c as agree ps)

-- | Shifting preserves the mask when the newly inserted index is allowed.
maskedShift :: forall {tag}. foreach (c :: Nat) (m :: List Bool) (t :: Tm4 tag) -> MaskedTm m t -> MaskedTm (insertMask c m) (shiftTm4 c t)
maskedShift c m t = maskedShiftBy c t (lookupInsertMask c m)

-- | Shifting preserves the mask independently of the flag for the new index.
maskedShiftWith :: forall {tag}. foreach (b :: Bool) (c :: Nat) (m :: List Bool) (t :: Tm4 tag) -> MaskedTm m t -> MaskedTm (insertMaskWith b c m) (shiftTm4 c t)
maskedShiftWith b c m t = maskedShiftBy c t (lookupInsertMaskWith b c m)

-- | Shift every projected replacement outside a new index.
maskedReplShiftWith :: forall {tag}. foreach (b :: Bool) (c :: Nat) (m :: List Bool) (r :: Repl4 tag) -> MaskedRepl m r -> MaskedRepl (insertMaskWith b c m) (shiftRepl4 c r)
maskedReplShiftWith b c m (Repl4 t co rco e so ss) (MaskRepl pt pn pr pe po ps) =
    MaskRepl (maskedShiftWith b c m t pt) (maskedShiftWith b c m co pn) (maskedShiftWith b c m rco pr) (maskedShiftWith b c m e pe) (maskedShiftWith b c m so po) (maskedShiftWith b c m ss ps)

-- | Recover the mask before shifting a term.
maskedUnshift :: forall {tag}. foreach (c :: Nat) (m :: List Bool) (t :: Tm4 tag) -> MaskedTm (insertMask c m) (shiftTm4 c t) -> MaskedTm m t
maskedUnshift c m (DVar _ x) (MaskVar p) = case lookupInsertMask c m x of Refl -> MaskVar p
maskedUnshift c m (DCon _ as) (MaskCon p) = MaskCon (maskedArgsUnshift c m as p)

-- | Recover the mask before shifting a list of terms.
maskedTmsUnshift :: forall {tag}. foreach (c :: Nat) (m :: List Bool) (ts :: List (Tm4 tag)) -> MaskedTms (insertMask c m) (shiftTms4 c ts) -> MaskedTms m ts
maskedTmsUnshift _ _ [] MaskTmsNil = MaskTmsNil
maskedTmsUnshift c m (t : ts) (MaskTmsCons p ps) = MaskTmsCons (maskedUnshift c m t p) (maskedTmsUnshift c m ts ps)

-- | Recover the mask before shifting a field.
maskedArgUnshift :: forall {tag}. foreach (c :: Nat) (m :: List Bool) (a :: Arg4 tag) -> MaskedArg (insertMask c m) (shiftArg4 c a) -> MaskedArg m a
maskedArgUnshift c m (AOne t) (MaskOne p) = MaskOne (maskedUnshift c m t p)
maskedArgUnshift c m (AMany ts) (MaskMany p) = MaskMany (maskedTmsUnshift c m ts p)
maskedArgUnshift c m (AUnder a) (MaskUnder p) = MaskUnder (maskedArgUnshift (Succ c) (False : m) a p)

-- | Recover the mask before shifting all fields of a constructor.
maskedArgsUnshift :: forall {tag}. foreach (c :: Nat) (m :: List Bool) (as :: List (Arg4 tag)) -> MaskedArgs (insertMask c m) (shiftArgs4 c as) -> MaskedArgs m as
maskedArgsUnshift _ _ [] MaskArgsNil = MaskArgsNil
maskedArgsUnshift c m (a : as) (MaskArgsCons p ps) = MaskArgsCons (maskedArgUnshift c m a p) (maskedArgsUnshift c m as ps)

-- | The selected replacement satisfies the mask.
maskedPick :: forall {tag} m. foreach (r :: Repl4 tag) (v :: VarSort) -> MaskedRepl m r -> MaskedTm m (pick4 v r)
maskedPick _ VTy (MaskRepl p _ _ _ _ _) = p
maskedPick _ VCo (MaskRepl _ p _ _ _ _) = p
maskedPick _ VRCo (MaskRepl _ _ p _ _ _) = p
maskedPick _ VEx (MaskRepl _ _ _ p _ _) = p
maskedPick _ VSizeOrd (MaskRepl _ _ _ _ p _) = p
maskedPick _ VSizeSub (MaskRepl _ _ _ _ _ p) = p

-- | Substitute a replacement that satisfies the mask after deleting the index.
maskedSubst :: forall {tag}. foreach (c :: Nat) (m :: List Bool) (r :: Repl4 tag) (t :: Tm4 tag) -> MaskedRepl (deleteMask c m) r -> MaskedTm m t -> MaskedTm (deleteMask c m) (substTm4 c r t)
maskedSubst c m r (DVar v x) replacement (MaskVar p) = case thick c x of
    Nothing -> maskedPick r v replacement
    Just y -> case lookupDeleteMaskThick c m x y Refl of Refl -> MaskVar p
maskedSubst c m r (DCon _ as) replacement (MaskCon p) = MaskCon (maskedArgsSubst c m r as replacement p)

-- | Substitute in each term of a list.
maskedTmsSubst :: forall {tag}. foreach (c :: Nat) (m :: List Bool) (r :: Repl4 tag) (ts :: List (Tm4 tag)) -> MaskedRepl (deleteMask c m) r -> MaskedTms m ts -> MaskedTms (deleteMask c m) (substTms4 c r ts)
maskedTmsSubst _ _ _ [] _ MaskTmsNil = MaskTmsNil
maskedTmsSubst c m r (t : ts) replacement (MaskTmsCons p ps) = MaskTmsCons (maskedSubst c m r t replacement p) (maskedTmsSubst c m r ts replacement ps)

-- | Substitute in a field. Under a binder, shift the replacement and its mask.
maskedArgSubst :: forall {tag}. foreach (c :: Nat) (m :: List Bool) (r :: Repl4 tag) (a :: Arg4 tag) -> MaskedRepl (deleteMask c m) r -> MaskedArg m a -> MaskedArg (deleteMask c m) (substArg4 c r a)
maskedArgSubst c m r (AOne t) replacement (MaskOne p) = MaskOne (maskedSubst c m r t replacement p)
maskedArgSubst c m r (AMany ts) replacement (MaskMany p) = MaskMany (maskedTmsSubst c m r ts replacement p)
maskedArgSubst c m r (AUnder a) replacement (MaskUnder p) =
    MaskUnder (maskedArgSubst (Succ c) (False : m) (shiftRepl4 Zero r) a (maskedReplShiftWith False Zero (deleteMask c m) r replacement) p)

-- | Substitute in all fields of a constructor.
maskedArgsSubst :: forall {tag}. foreach (c :: Nat) (m :: List Bool) (r :: Repl4 tag) (as :: List (Arg4 tag)) -> MaskedRepl (deleteMask c m) r -> MaskedArgs m as -> MaskedArgs (deleteMask c m) (substArgs4 c r as)
maskedArgsSubst _ _ _ [] _ MaskArgsNil = MaskArgsNil
maskedArgsSubst c m r (a : as) replacement (MaskArgsCons p ps) = MaskArgsCons (maskedArgSubst c m r a replacement p) (maskedArgsSubst c m r as replacement ps)

-- | Check a term for masked coercion variables.
maskedDec :: forall {tag}. foreach (m :: List Bool) (t :: Tm4 tag) -> Maybe (MaskedTm m t)
maskedDec m (DVar v x) = eqFalseDec (maskedFlag (isCoercionSort v) (lookupMask m x)) >>=? \p -> Just (MaskVar p)
maskedDec m (DCon _ as) = maskedArgsDec m as >>=? \p -> Just (MaskCon p)

-- | Check a list of terms for masked coercion variables.
maskedTmsDec :: forall {tag}. foreach (m :: List Bool) (ts :: List (Tm4 tag)) -> Maybe (MaskedTms m ts)
maskedTmsDec _ [] = Just MaskTmsNil
maskedTmsDec m (t : ts) = maskedDec m t >>=? \p -> maskedTmsDec m ts >>=? \ps -> Just (MaskTmsCons p ps)

-- | Check a constructor field for masked coercion variables.
maskedArgDec :: forall {tag}. foreach (m :: List Bool) (a :: Arg4 tag) -> Maybe (MaskedArg m a)
maskedArgDec m (AOne t) = maskedDec m t >>=? \p -> Just (MaskOne p)
maskedArgDec m (AMany ts) = maskedTmsDec m ts >>=? \p -> Just (MaskMany p)
maskedArgDec m (AUnder a) = maskedArgDec (False : m) a >>=? \p -> Just (MaskUnder p)

-- | Check all constructor fields for masked coercion variables.
maskedArgsDec :: forall {tag}. foreach (m :: List Bool) (as :: List (Arg4 tag)) -> Maybe (MaskedArgs m as)
maskedArgsDec _ [] = Just MaskArgsNil
maskedArgsDec m (a : as) = maskedArgDec m a >>=? \p -> maskedArgsDec m as >>=? \ps -> Just (MaskArgsCons p ps)
