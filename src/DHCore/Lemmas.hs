{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Equational lemmas about the type operations of "DHCore.Type".

The preservation proof in "DHCore.Preservation" uses these lemmas.
-}
module DHCore.Lemmas (
    thickShiftVar (..),
    substShiftTy (..),
    substShiftTys (..),
    shiftVarShiftVarE,
    shiftShiftTy (..),
    shiftShiftTys (..),
    shiftSubstTy (..),
    shiftSubstTys (..),
    shiftInstTy (..),
    shiftInstTys (..),
    substSubstTy (..),
    substSubstTys (..),
    Len (..),
    lenShiftTys (..),
    wfArgsLen (..),
    shiftParams (..),
    shiftParamsList (..),
    substParamsSubst (..),
    substParamsSubstList (..),
    wfShift (..),
    wfShiftArgs (..),
    wfSubst (..),
    wfSubstArgs (..),
    shiftParamsFields (..),
    substParamsSubstFields (..),
    arrowsShiftFields (..),
    arrowsSubstFields (..),
) where

import DHCore.Arith
import DHCore.Type
import DHCore.Typing (WfArgs (..), WfFields (..), WfTy (..), arrows (..))
import Data.List.Thinning.Dependent (Len (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- | A substitution at a fresh variable cancels a shift:
@substTy c s (shiftTy c t) = t@.
-}
substShiftTy :: foreach (c :: Nat) (s :: Ty) (t :: Ty) -> substTy c s (shiftTy c t) :~: t
substShiftTy c _ (TVar x) = case thickShiftVar c x of
    Refl -> Refl
substShiftTy c s (TArr a b) = case substShiftTy c s a of
    Refl -> case substShiftTy c s b of
        Refl -> Refl
substShiftTy c s (TAll b) = case substShiftTy (Succ c) (shiftTy Zero s) b of
    Refl -> Refl
substShiftTy c s (TCon _ ts) = case substShiftTys c s ts of
    Refl -> Refl

-- | 'substShiftTy' on each type of a list.
substShiftTys :: foreach (c :: Nat) (s :: Ty) (ts :: List Ty) -> substTys c s (shiftTys c ts) :~: ts
substShiftTys _ _ [] = Refl
substShiftTys c s (t : ts) = case substShiftTy c s t of
    Refl -> case substShiftTys c s ts of
        Refl -> Refl

{- | Two shifts commute: for @i <= c@,
@shiftTy (Succ c) (shiftTy i t) = shiftTy i (shiftTy c t)@.
-}
shiftShiftTy ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: Ty) ->
    shiftTy (Succ c) (shiftTy i t) :~: shiftTy i (shiftTy c t)
shiftShiftTy le (TVar x) = case shiftVarShiftVarE le x of
    Refl -> Refl
shiftShiftTy le (TArr a b) = case shiftShiftTy le a of
    Refl -> case shiftShiftTy le b of
        Refl -> Refl
shiftShiftTy le (TAll b) = case shiftShiftTy (LESucc le) b of
    Refl -> Refl
shiftShiftTy le (TCon _ ts) = case shiftShiftTys le ts of
    Refl -> Refl

-- | 'shiftShiftTy' on each type of a list.
shiftShiftTys ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (ts :: List Ty) ->
    shiftTys (Succ c) (shiftTys i ts) :~: shiftTys i (shiftTys c ts)
shiftShiftTys _ [] = Refl
shiftShiftTys le (t : ts) = case shiftShiftTy le t of
    Refl -> case shiftShiftTys le ts of
        Refl -> Refl

{- | A shift commutes with a substitution above it: for @i <= c@,
@substTy (c + 1) (shiftTy i s) (shiftTy i t) = shiftTy i (substTy c s t)@.
See Note [Variable lemmas by comparison] in "DHCore.Arith".
-}
shiftSubstTy ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Ty) (t :: Ty) ->
    substTy (Succ c) (shiftTy i s) (shiftTy i t) :~: shiftTy i (substTy c s t)
shiftSubstTy i c le _ (TVar x) = case tri x c of
    TriLt xc -> case thickLt c x xc of
        Refl -> case dich i x of
            DichGt xi -> case shiftVarLt i x xi of
                Refl -> case thickLt (Succ c) x (ltSuccR xc) of
                    Refl -> Refl
            DichLe ix -> case shiftVarGe i x ix of
                Refl -> case thickLt (Succ c) (Succ x) (LESucc xc) of
                    Refl -> Refl
    TriEq Refl -> case thickEq c of
        Refl -> case shiftVarGe i c le of
            Refl -> case thickEq (Succ c) of
                Refl -> Refl
    TriGt y Refl cy -> case thickGt c y cy of
        Refl -> case shiftVarGe i y (leTrans le cy) of
            Refl -> case shiftVarGe i (Succ y) (leSuccR (leTrans le cy)) of
                Refl -> case thickGt (Succ c) (Succ y) (LESucc cy) of
                    Refl -> Refl
shiftSubstTy i c le s (TArr a b) = case shiftSubstTy i c le s a of
    Refl -> case shiftSubstTy i c le s b of
        Refl -> Refl
shiftSubstTy i c le s (TAll b) = case shiftShiftTy (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstTy (Succ i) (Succ c) (LESucc le) (shiftTy Zero s) b of
        Refl -> Refl
shiftSubstTy i c le s (TCon _ ts) = case shiftSubstTys i c le s ts of
    Refl -> Refl

-- | 'shiftSubstTy' on each type of a list.
shiftSubstTys ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: Ty) (ts :: List Ty) ->
    substTys (Succ c) (shiftTy i s) (shiftTys i ts) :~: shiftTys i (substTys c s ts)
shiftSubstTys _ _ _ _ [] = Refl
shiftSubstTys i c le s (t : ts) = case shiftSubstTy i c le s t of
    Refl -> case shiftSubstTys i c le s ts of
        Refl -> Refl

{- | A shift above a substitution moves into it: for @j <= c@,
@shiftTy c (substTy j t b) = substTy j (shiftTy c t) (shiftTy (c + 1) b)@.
-}
shiftInstTy ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Ty) (b :: Ty) ->
    shiftTy c (substTy j t b) :~: substTy j (shiftTy c t) (shiftTy (Succ c) b)
shiftInstTy j c le _ (TVar x) = case tri x j of
    TriLt xj -> case thickLt j x xj of
        Refl -> case shiftVarLt c x (ltLeTrans xj le) of
            Refl -> case shiftVarLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
                Refl -> Refl
    TriEq Refl -> case thickEq j of
        Refl -> case shiftVarLt (Succ c) j (leToLtSucc le) of
            Refl -> Refl
    TriGt y Refl jy -> case thickGt j y jy of
        Refl -> case thickGt j (shiftVar c y) (leTrans jy (leShiftVar c y)) of
            Refl -> Refl
shiftInstTy j c le t (TArr a b) = case shiftInstTy j c le t a of
    Refl -> case shiftInstTy j c le t b of
        Refl -> Refl
shiftInstTy j c le t (TAll b) = case shiftShiftTy (LEZero :: LE Zero c) t of
    Refl -> case shiftInstTy (Succ j) (Succ c) (LESucc le) (shiftTy Zero t) b of
        Refl -> Refl
shiftInstTy j c le t (TCon _ ts) = case shiftInstTys j c le t ts of
    Refl -> Refl

-- | 'shiftInstTy' on each type of a list.
shiftInstTys ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: Ty) (bs :: List Ty) ->
    shiftTys c (substTys j t bs) :~: substTys j (shiftTy c t) (shiftTys (Succ c) bs)
shiftInstTys _ _ _ _ [] = Refl
shiftInstTys j c le t (b : bs) = case shiftInstTy j c le t b of
    Refl -> case shiftInstTys j c le t bs of
        Refl -> Refl

{- | Two substitutions commute: for @j <= c@,
@substTy c s (substTy j t b)
  = substTy j (substTy c s t) (substTy (c + 1) (shiftTy j s) b)@.
-}
substSubstTy ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Ty) (t :: Ty) (b :: Ty) ->
    substTy c s (substTy j t b) :~: substTy j (substTy c s t) (substTy (Succ c) (shiftTy j s) b)
substSubstTy j c le s t (TVar x) = case tri x j of
    TriLt xj -> case thickLt j x xj of
        Refl -> case thickLt c x (ltLeTrans xj le) of
            Refl -> case thickLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
                Refl -> Refl
    TriEq Refl -> case thickEq j of
        Refl -> case thickLt (Succ c) j (leToLtSucc le) of
            Refl -> Refl
    TriGt y Refl jy -> case thickGt j y jy of
        Refl -> case tri y c of
            TriLt yc -> case thickLt c y yc of
                Refl -> case thickLt (Succ c) (Succ y) (LESucc yc) of
                    Refl -> case thickGt j y jy of
                        Refl -> Refl
            TriEq Refl -> case thickEq c of
                Refl -> case thickEq (Succ c) of
                    Refl -> case substShiftTy j (substTy c s t) s of
                        Refl -> Refl
            TriGt z Refl cz -> case thickGt c z cz of
                Refl -> case thickGt (Succ c) (Succ z) (LESucc cz) of
                    Refl -> case thickGt j z (leTrans le cz) of
                        Refl -> Refl
substSubstTy j c le s t (TArr a b) = case substSubstTy j c le s t a of
    Refl -> case substSubstTy j c le s t b of
        Refl -> Refl
substSubstTy j c le s t (TAll b) = case shiftSubstTy Zero c LEZero s t of
    Refl -> case shiftShiftTy (LEZero :: LE Zero j) s of
        Refl -> case substSubstTy (Succ j) (Succ c) (LESucc le) (shiftTy Zero s) (shiftTy Zero t) b of
            Refl -> Refl
substSubstTy j c le s t (TCon _ bs) = case substSubstTys j c le s t bs of
    Refl -> Refl

-- | 'substSubstTy' on each type of a list.
substSubstTys ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: Ty) (t :: Ty) (bs :: List Ty) ->
    substTys c s (substTys j t bs) :~: substTys j (substTy c s t) (substTys (Succ c) (shiftTy j s) bs)
substSubstTys _ _ _ _ _ [] = Refl
substSubstTys j c le s t (b : bs) = case substSubstTy j c le s t b of
    Refl -> case substSubstTys j c le s t bs of
        Refl -> Refl

-- | A shift keeps the length of a list.
lenShiftTys :: forall c ts k. Len ts k -> Len (shiftTys c ts) k
lenShiftTys LenNil = LenNil
lenShiftTys (LenCons l) = LenCons (lenShiftTys @c l)

-- | Well-formed type arguments have the expected length.
wfArgsLen :: WfArgs sig n ts k -> Len ts k
wfArgsLen WfNil = LenNil
wfArgsLen (WfCons _ ws) = LenCons (wfArgsLen ws)

-- | A shift moves into a list lookup in range.
nthShift :: forall c ts k x. Len ts k -> LTNat x k -> shiftTy c (nthTy ts x) :~: nthTy (shiftTys c ts) x
nthShift LenNil p = case p of {}
nthShift (LenCons _) (LESucc LEZero) = Refl
nthShift (LenCons l) (LESucc (LESucc p)) = nthShift @c l (LESucc p)

-- | A substitution moves into a list lookup in range.
nthSubst :: forall c s ts k x. Len ts k -> LTNat x k -> substTy c s (nthTy ts x) :~: nthTy (substTys c s ts) x
nthSubst LenNil p = case p of {}
nthSubst (LenCons _) (LESucc LEZero) = Refl
nthSubst (LenCons l) (LESucc (LESucc p)) = nthSubst @c @s l (LESucc p)

-- | A shift moves into the instantiation of a well-formed field type.
shiftParams ::
    forall c sig k f.
    foreach (ts :: List Ty) ->
    Len ts k ->
    WfTy sig k f ->
    shiftTy c (substParams ts f) :~: substParams (shiftTys c ts) f
shiftParams _ l (WfVar p) = nthShift @c l p
shiftParams ts l (WfArr a b) = case shiftParams @c ts l a of
    Refl -> case shiftParams @c ts l b of
        Refl -> Refl
shiftParams ts l (WfAll b) = case shiftShiftTys (LEZero :: LE Zero c) ts of
    Refl -> case shiftParams @(Succ c) (TVar Zero : shiftTys Zero ts) (LenCons (lenShiftTys @Zero l)) b of
        Refl -> Refl
shiftParams ts l (WfCon _ wa) = case shiftParamsList @c ts l wa of
    Refl -> Refl

-- | 'shiftParams' on each type of a list.
shiftParamsList ::
    forall c sig k us j.
    foreach (ts :: List Ty) ->
    Len ts k ->
    WfArgs sig k us j ->
    shiftTys c (substParamsList ts us) :~: substParamsList (shiftTys c ts) us
shiftParamsList _ _ WfNil = Refl
shiftParamsList ts l (WfCons w ws) = case shiftParams @c ts l w of
    Refl -> case shiftParamsList @c ts l ws of
        Refl -> Refl

-- | A substitution moves into the instantiation of a well-formed field type.
substParamsSubst ::
    forall sig k f.
    foreach (c :: Nat) (s :: Ty) (ts :: List Ty) ->
    Len ts k ->
    WfTy sig k f ->
    substTy c s (substParams ts f) :~: substParams (substTys c s ts) f
substParamsSubst c s _ l (WfVar p) = nthSubst @c @s l p
substParamsSubst c s ts l (WfArr a b) = case substParamsSubst c s ts l a of
    Refl -> case substParamsSubst c s ts l b of
        Refl -> Refl
substParamsSubst c s ts l (WfAll b) = case shiftSubstTys Zero c LEZero s ts of
    Refl ->
        case substParamsSubst (Succ c) (shiftTy Zero s) (TVar Zero : shiftTys Zero ts) (LenCons (lenShiftTys @Zero l)) b of
            Refl -> Refl
substParamsSubst c s ts l (WfCon _ wa) = case substParamsSubstList c s ts l wa of
    Refl -> Refl

-- | 'substParamsSubst' on each type of a list.
substParamsSubstList ::
    forall sig k us j.
    foreach (c :: Nat) (s :: Ty) (ts :: List Ty) ->
    Len ts k ->
    WfArgs sig k us j ->
    substTys c s (substParamsList ts us) :~: substParamsList (substTys c s ts) us
substParamsSubstList _ _ _ _ WfNil = Refl
substParamsSubstList c s ts l (WfCons w ws) = case substParamsSubst c s ts l w of
    Refl -> case substParamsSubstList c s ts l ws of
        Refl -> Refl

-- | A shift keeps a type well formed, with one more type variable.
wfShift ::
    foreach (c :: Nat) (t :: Ty) ->
    LE c n ->
    WfTy sig n t ->
    WfTy sig (Succ n) (shiftTy c t)
wfShift c (TVar x) _ (WfVar p) = case dich c x of
    DichGt xc -> case shiftVarLt c x xc of
        Refl -> WfVar (ltSuccR p)
    DichLe cx -> case shiftVarGe c x cx of
        Refl -> WfVar (LESucc p)
wfShift c (TArr a b) le (WfArr wa wb) = WfArr (wfShift c a le wa) (wfShift c b le wb)
wfShift c (TAll b) le (WfAll wb) = WfAll (wfShift (Succ c) b (LESucc le) wb)
wfShift c (TCon _ ts) le (WfCon l wa) = WfCon l (wfShiftArgs c ts le wa)

-- | 'wfShift' on each type of a list.
wfShiftArgs ::
    foreach (c :: Nat) (ts :: List Ty) ->
    LE c n ->
    WfArgs sig n ts k ->
    WfArgs sig (Succ n) (shiftTys c ts) k
wfShiftArgs _ [] _ WfNil = WfNil
wfShiftArgs c (t : ts) le (WfCons w ws) = WfCons (wfShift c t le w) (wfShiftArgs c ts le ws)

{- | A substitution of a well-formed type keeps a type well formed, with one
type variable less.
-}
wfSubst ::
    foreach (c :: Nat) (s :: Ty) (t :: Ty) ->
    LE c n ->
    WfTy sig n s ->
    WfTy sig (Succ n) t ->
    WfTy sig n (substTy c s t)
wfSubst c _ (TVar x) le ws (WfVar p) = case tri x c of
    TriLt xc -> case thickLt c x xc of
        Refl -> WfVar (ltLeTrans xc le)
    TriEq Refl -> case thickEq c of
        Refl -> ws
    TriGt y Refl cy -> case thickGt c y cy of
        Refl -> WfVar (invLTSucc p)
wfSubst c s (TArr a b) le ws (WfArr wa wb) = WfArr (wfSubst c s a le ws wa) (wfSubst c s b le ws wb)
wfSubst c s (TAll b) le ws (WfAll wb) =
    WfAll (wfSubst (Succ c) (shiftTy Zero s) b (LESucc le) (wfShift Zero s LEZero ws) wb)
wfSubst c s (TCon _ ts) le ws (WfCon l wa) = WfCon l (wfSubstArgs c s ts le ws wa)

-- | 'wfSubst' on each type of a list.
wfSubstArgs ::
    foreach (c :: Nat) (s :: Ty) (ts :: List Ty) ->
    LE c n ->
    WfTy sig n s ->
    WfArgs sig (Succ n) ts k ->
    WfArgs sig n (substTys c s ts) k
wfSubstArgs _ _ [] _ _ WfNil = WfNil
wfSubstArgs c s (t : ts) le ws (WfCons w wts) = WfCons (wfSubst c s t le ws w) (wfSubstArgs c s ts le ws wts)

-- | 'shiftParams' on the field types of a constructor.
shiftParamsFields ::
    forall c sig k fs.
    foreach (ts :: List Ty) ->
    Len ts k ->
    WfFields sig k fs ->
    shiftTys c (substParamsList ts fs) :~: substParamsList (shiftTys c ts) fs
shiftParamsFields _ _ WfFieldsNil = Refl
shiftParamsFields ts l (WfFieldsCons w ws) = case shiftParams @c ts l w of
    Refl -> case shiftParamsFields @c ts l ws of
        Refl -> Refl

-- | 'substParamsSubst' on the field types of a constructor.
substParamsSubstFields ::
    forall sig k fs.
    foreach (c :: Nat) (s :: Ty) (ts :: List Ty) ->
    Len ts k ->
    WfFields sig k fs ->
    substTys c s (substParamsList ts fs) :~: substParamsList (substTys c s ts) fs
substParamsSubstFields _ _ _ _ WfFieldsNil = Refl
substParamsSubstFields c s ts l (WfFieldsCons w ws) = case substParamsSubst c s ts l w of
    Refl -> case substParamsSubstFields c s ts l ws of
        Refl -> Refl

{- | 'arrowsShift' on the instantiated field types of a constructor. The
recursion is on the well-formedness evidence, so the types can be erased.
-}
arrowsShiftFields ::
    forall c r ts sig k fs.
    WfFields sig k fs ->
    shiftTy c (arrows (substParamsList ts fs) r) :~: arrows (shiftTys c (substParamsList ts fs)) (shiftTy c r)
arrowsShiftFields WfFieldsNil = Refl
arrowsShiftFields (WfFieldsCons _ ws) = case arrowsShiftFields @c @r @ts ws of
    Refl -> Refl

-- | 'arrowsSubst' on the instantiated field types of a constructor.
arrowsSubstFields ::
    forall c s r ts sig k fs.
    WfFields sig k fs ->
    substTy c s (arrows (substParamsList ts fs) r) :~: arrows (substTys c s (substParamsList ts fs)) (substTy c s r)
arrowsSubstFields WfFieldsNil = Refl
arrowsSubstFields (WfFieldsCons _ ws) = case arrowsSubstFields @c @s @r @ts ws of
    Refl -> Refl
