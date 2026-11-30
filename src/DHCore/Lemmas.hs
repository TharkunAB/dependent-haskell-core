{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes, NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Equational lemmas about the type operations of "DHCore.Type".

The preservation proof in "DHCore.Preservation" uses these lemmas.
-}
module DHCore.Lemmas (
    thickShiftVar (..),
    substShiftTy (..),
    substShiftTys (..),
    shiftVarShiftVar (..),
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
    lenSubstTys (..),
    wfArgsLen (..),
    shiftParams (..),
    shiftParamsList (..),
    substParamsSubst (..),
    substParamsSubstList (..),
    arrowsShift (..),
    arrowsSubst (..),
    ltPred (..),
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
import DHCore.Typing (Lt (..), WfArgs (..), WfFields (..), WfTy (..), arrows)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Erased variables in variable lemmas]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A variable case compares the variable @x@ with a cutoff @c@ ('tri'). Both
are retained, because 'tri' computes with them. In the case @x == c@, the
match gives the Given @x ~ c@ between two retained variables, and GHC does
not use such a Given under a term function such as 'thick'
(repros/RetainedGivenCongruence.hs). Therefore the lemma computes the
comparison, and a helper with an erased @x@ (@forall x.@) matches on it. With
one erased side, GHC uses the Given.
-}

-- | Removing the gap that 'shiftVar' made gives back the variable.
thickShiftVar :: foreach (c :: Nat) (x :: Nat) -> thick c (shiftVar c x) :~: Just x
thickShiftVar Zero _ = Refl
thickShiftVar (Succ _) Zero = Refl
thickShiftVar (Succ c) (Succ x) = case thickShiftVar c x of
    Refl -> Refl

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

{- | Two gaps commute: for @i <= c@,
@shiftVar (Succ c) (shiftVar i x) = shiftVar i (shiftVar c x)@.
-}
shiftVarShiftVar ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (x :: Nat) ->
    shiftVar (Succ c) (shiftVar i x) :~: shiftVar i (shiftVar c x)
shiftVarShiftVar LeZero _ = Refl
shiftVarShiftVar (LeSucc _) Zero = Refl
shiftVarShiftVar (LeSucc le) (Succ x) = case shiftVarShiftVar le x of
    Refl -> Refl

{- | Two shifts commute: for @i <= c@,
@shiftTy (Succ c) (shiftTy i t) = shiftTy i (shiftTy c t)@.
-}
shiftShiftTy ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
    foreach (t :: Ty) ->
    shiftTy (Succ c) (shiftTy i t) :~: shiftTy i (shiftTy c t)
shiftShiftTy le (TVar x) = case shiftVarShiftVar le x of
    Refl -> Refl
shiftShiftTy le (TArr a b) = case shiftShiftTy le a of
    Refl -> case shiftShiftTy le b of
        Refl -> Refl
shiftShiftTy le (TAll b) = case shiftShiftTy (LeSucc le) b of
    Refl -> Refl
shiftShiftTy le (TCon _ ts) = case shiftShiftTys le ts of
    Refl -> Refl

-- | 'shiftShiftTy' on each type of a list.
shiftShiftTys ::
    forall (i :: Nat) (c :: Nat).
    Le i c ->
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
    Le i c ->
    foreach (s :: Ty) (t :: Ty) ->
    substTy (Succ c) (shiftTy i s) (shiftTy i t) :~: shiftTy i (substTy c s t)
shiftSubstTy i c le s (TVar x) = shiftSubstVar i c le s (tri x c) (dich x i)
shiftSubstTy i c le s (TArr a b) = case shiftSubstTy i c le s a of
    Refl -> case shiftSubstTy i c le s b of
        Refl -> Refl
shiftSubstTy i c le s (TAll b) = case shiftShiftTy (LeZero :: Le Zero i) s of
    Refl -> case shiftSubstTy (Succ i) (Succ c) (LeSucc le) (shiftTy Zero s) b of
        Refl -> Refl
shiftSubstTy i c le s (TCon _ ts) = case shiftSubstTys i c le s ts of
    Refl -> Refl

-- | 'shiftSubstTy' on each type of a list.
shiftSubstTys ::
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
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
    Le j c ->
    foreach (t :: Ty) (b :: Ty) ->
    shiftTy c (substTy j t b) :~: substTy j (shiftTy c t) (shiftTy (Succ c) b)
shiftInstTy j c le t (TVar x) = shiftInstVar j c le t (tri x j)
shiftInstTy j c le t (TArr a b) = case shiftInstTy j c le t a of
    Refl -> case shiftInstTy j c le t b of
        Refl -> Refl
shiftInstTy j c le t (TAll b) = case shiftShiftTy (LeZero :: Le Zero c) t of
    Refl -> case shiftInstTy (Succ j) (Succ c) (LeSucc le) (shiftTy Zero t) b of
        Refl -> Refl
shiftInstTy j c le t (TCon _ ts) = case shiftInstTys j c le t ts of
    Refl -> Refl

-- | 'shiftInstTy' on each type of a list.
shiftInstTys ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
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
    Le j c ->
    foreach (s :: Ty) (t :: Ty) (b :: Ty) ->
    substTy c s (substTy j t b) :~: substTy j (substTy c s t) (substTy (Succ c) (shiftTy j s) b)
substSubstTy j c le s t (TVar x) = substSubstVar j c le s t (tri x j)
substSubstTy j c le s t (TArr a b) = case substSubstTy j c le s t a of
    Refl -> case substSubstTy j c le s t b of
        Refl -> Refl
substSubstTy j c le s t (TAll b) = case shiftSubstTy Zero c LeZero s t of
    Refl -> case shiftShiftTy (LeZero :: Le Zero j) s of
        Refl -> case substSubstTy (Succ j) (Succ c) (LeSucc le) (shiftTy Zero s) (shiftTy Zero t) b of
            Refl -> Refl
substSubstTy j c le s t (TCon _ bs) = case substSubstTys j c le s t bs of
    Refl -> Refl

-- | 'substSubstTy' on each type of a list.
substSubstTys ::
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Ty) (t :: Ty) (bs :: List Ty) ->
    substTys c s (substTys j t bs) :~: substTys j (substTy c s t) (substTys (Succ c) (shiftTy j s) bs)
substSubstTys _ _ _ _ _ [] = Refl
substSubstTys j c le s t (b : bs) = case substSubstTy j c le s t b of
    Refl -> case substSubstTys j c le s t bs of
        Refl -> Refl

{- | The variable case of 'shiftSubstTy'. See Note [Erased variables in
variable lemmas].
-}
shiftSubstVar ::
    forall (x :: Nat).
    foreach (i :: Nat) (c :: Nat) ->
    Le i c ->
    foreach (s :: Ty) ->
    Tri x c ->
    Dich x i ->
    substVar (shiftTy i s) (thick (Succ c) (shiftVar i x)) :~: shiftTy i (substVar s (thick c x))
shiftSubstVar _ _ _ _ (TriLt xc) (Below xi) = case thickLt xc of
    Refl -> case shiftVarLt xi of
        Refl -> case thickLt (ltSuccR xc) of
            Refl -> Refl
shiftSubstVar _ _ _ _ (TriLt xc) (AtOrAbove ix) = case thickLt xc of
    Refl -> case shiftVarGe ix of
        Refl -> case thickLt (LtSucc xc) of
            Refl -> Refl
shiftSubstVar _ c le _ TriEq _ = case thickEq c of
    Refl -> case shiftVarGe le of
        Refl -> case thickEq (Succ c) of
            Refl -> Refl
shiftSubstVar _ _ le _ (TriGt _ cy) _ = case thickGt cy of
    Refl -> case shiftVarGe (leTrans le cy) of
        Refl -> case shiftVarGe (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (LeSucc cy) of
                Refl -> Refl

{- | The variable case of 'shiftInstTy'. See Note [Erased variables in
variable lemmas].
-}
shiftInstVar ::
    forall (x :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (t :: Ty) ->
    Tri x j ->
    shiftTy c (substVar t (thick j x)) :~: substVar (shiftTy c t) (thick j (shiftVar (Succ c) x))
shiftInstVar _ _ le _ (TriLt xj) = case thickLt xj of
    Refl -> case shiftVarLt (ltLeTrans xj le) of
        Refl -> case shiftVarLt (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
shiftInstVar j _ le _ TriEq = case thickEq j of
    Refl -> case shiftVarLt (leToLtSucc le) of
        Refl -> Refl
shiftInstVar _ c _ _ (TriGt y jy) = case thickGt jy of
    Refl -> case thickGt (leTrans jy (leShiftVar c y)) of
        Refl -> Refl

{- | The variable case of 'substSubstTy'. See Note [Erased variables in
variable lemmas].
-}
substSubstVar ::
    forall (x :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Ty) (t :: Ty) ->
    Tri x j ->
    substTy c s (substVar t (thick j x))
        :~: substTy j (substTy c s t) (substVar (shiftTy j s) (thick (Succ c) x))
substSubstVar _ _ le _ _ (TriLt xj) = case thickLt xj of
    Refl -> case thickLt (ltLeTrans xj le) of
        Refl -> case thickLt (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
substSubstVar j _ le _ _ TriEq = case thickEq j of
    Refl -> case thickLt (leToLtSucc le) of
        Refl -> Refl
substSubstVar j c le s t (TriGt y jy) = case thickGt jy of
    Refl -> substSubstAbove j c le s t jy (tri y c)

{- | The case @x = y + 1@ with @j <= y@ of 'substSubstVar'. The variable @y@
is erased here. See Note [Erased variables in variable lemmas].
-}
substSubstAbove ::
    forall (y :: Nat).
    foreach (j :: Nat) (c :: Nat) ->
    Le j c ->
    foreach (s :: Ty) (t :: Ty) ->
    Le j y ->
    Tri y c ->
    substTy c s (TVar y)
        :~: substTy j (substTy c s t) (substVar (shiftTy j s) (thick (Succ c) (Succ y)))
substSubstAbove _ _ _ _ _ jy (TriLt yc) = case thickLt yc of
    Refl -> case thickLt (LtSucc yc) of
        Refl -> case thickGt jy of
            Refl -> Refl
substSubstAbove j c _ s t _ TriEq = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case substShiftTy j (substTy c s t) s of
            Refl -> Refl
substSubstAbove _ _ le _ _ _ (TriGt _ cz) = case thickGt cz of
    Refl -> case thickGt (LeSucc cz) of
        Refl -> case thickGt (leTrans le cz) of
            Refl -> Refl

-- | @Len xs k@ is evidence that @xs@ has @k@ elements.
type Len :: forall a. List a -> Nat -> Type
data Len xs k where
    LenNil :: Len [] Zero
    LenCons :: Len xs k -> Len (x : xs) (Succ k)

-- | A shift keeps the length of a list.
lenShiftTys :: forall c ts k. Len ts k -> Len (shiftTys c ts) k
lenShiftTys LenNil = LenNil
lenShiftTys (LenCons l) = LenCons (lenShiftTys @c l)

-- | A substitution keeps the length of a list.
lenSubstTys :: forall c s ts k. Len ts k -> Len (substTys c s ts) k
lenSubstTys LenNil = LenNil
lenSubstTys (LenCons l) = LenCons (lenSubstTys @c @s l)

-- | Well-formed type arguments have the expected length.
wfArgsLen :: WfArgs sig n ts k -> Len ts k
wfArgsLen WfNil = LenNil
wfArgsLen (WfCons _ ws) = LenCons (wfArgsLen ws)

-- | A shift moves into a list lookup in range.
nthShift :: forall c ts k x. Len ts k -> Lt x k -> shiftTy c (nthTy ts x) :~: nthTy (shiftTys c ts) x
nthShift LenNil p = case p of {}
nthShift (LenCons _) LtZero = Refl
nthShift (LenCons l) (LtSucc p) = nthShift @c l p

-- | A substitution moves into a list lookup in range.
nthSubst :: forall c s ts k x. Len ts k -> Lt x k -> substTy c s (nthTy ts x) :~: nthTy (substTys c s ts) x
nthSubst LenNil p = case p of {}
nthSubst (LenCons _) LtZero = Refl
nthSubst (LenCons l) (LtSucc p) = nthSubst @c @s l p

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
shiftParams ts l (WfAll b) = case shiftShiftTys (LeZero :: Le Zero c) ts of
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
substParamsSubst c s ts l (WfAll b) = case shiftSubstTys Zero c LeZero s ts of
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

-- | A shift moves into a function type with many arguments.
arrowsShift :: forall c r. foreach (fs :: List Ty) -> shiftTy c (arrows fs r) :~: arrows (shiftTys c fs) (shiftTy c r)
arrowsShift [] = Refl
arrowsShift (_ : fs) = case arrowsShift @c @r fs of
    Refl -> Refl

-- | A substitution moves into a function type with many arguments.
arrowsSubst :: forall c s r. foreach (fs :: List Ty) -> substTy c s (arrows fs r) :~: arrows (substTys c s fs) (substTy c s r)
arrowsSubst [] = Refl
arrowsSubst (_ : fs) = case arrowsSubst @c @s @r fs of
    Refl -> Refl

-- | @x + 1 < n + 1@ gives @x < n@.
ltPred :: Lt (Succ x) (Succ n) -> Lt x n
ltPred (LtSucc p) = p

-- | A shift keeps a type well formed, with one more type variable.
wfShift ::
    foreach (c :: Nat) (t :: Ty) ->
    Le c n ->
    WfTy sig n t ->
    WfTy sig (Succ n) (shiftTy c t)
wfShift c (TVar x) _ (WfVar p) = case dich x c of
    Below xc -> case shiftVarLt xc of
        Refl -> WfVar (ltSuccR p)
    AtOrAbove cx -> case shiftVarGe cx of
        Refl -> WfVar (LtSucc p)
wfShift c (TArr a b) le (WfArr wa wb) = WfArr (wfShift c a le wa) (wfShift c b le wb)
wfShift c (TAll b) le (WfAll wb) = WfAll (wfShift (Succ c) b (LeSucc le) wb)
wfShift c (TCon _ ts) le (WfCon l wa) = WfCon l (wfShiftArgs c ts le wa)

-- | 'wfShift' on each type of a list.
wfShiftArgs ::
    foreach (c :: Nat) (ts :: List Ty) ->
    Le c n ->
    WfArgs sig n ts k ->
    WfArgs sig (Succ n) (shiftTys c ts) k
wfShiftArgs _ [] _ WfNil = WfNil
wfShiftArgs c (t : ts) le (WfCons w ws) = WfCons (wfShift c t le w) (wfShiftArgs c ts le ws)

{- | A substitution of a well-formed type keeps a type well formed, with one
type variable less.
-}
wfSubst ::
    foreach (c :: Nat) (s :: Ty) (t :: Ty) ->
    Le c n ->
    WfTy sig n s ->
    WfTy sig (Succ n) t ->
    WfTy sig n (substTy c s t)
wfSubst c s (TVar x) le ws (WfVar p) = wfSubstVar c s le ws p (tri x c)
wfSubst c s (TArr a b) le ws (WfArr wa wb) = WfArr (wfSubst c s a le ws wa) (wfSubst c s b le ws wb)
wfSubst c s (TAll b) le ws (WfAll wb) =
    WfAll (wfSubst (Succ c) (shiftTy Zero s) b (LeSucc le) (wfShift Zero s LeZero ws) wb)
wfSubst c s (TCon _ ts) le ws (WfCon l wa) = WfCon l (wfSubstArgs c s ts le ws wa)

{- | The variable case of 'wfSubst'. See Note [Erased variables in variable
lemmas].
-}
wfSubstVar ::
    forall (x :: Nat) n sig.
    foreach (c :: Nat) (s :: Ty) ->
    Le c n ->
    WfTy sig n s ->
    Lt x (Succ n) ->
    Tri x c ->
    WfTy sig n (substVar s (thick c x))
wfSubstVar _ _ le _ _ (TriLt xc) = case thickLt xc of
    Refl -> WfVar (ltLeTrans xc le)
wfSubstVar c _ _ ws _ TriEq = case thickEq c of
    Refl -> ws
wfSubstVar _ _ _ _ p (TriGt _ cy) = case thickGt cy of
    Refl -> WfVar (ltPred p)

-- | 'wfSubst' on each type of a list.
wfSubstArgs ::
    foreach (c :: Nat) (s :: Ty) (ts :: List Ty) ->
    Le c n ->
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
