{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The erased terms of the consistency proof of the second kernel (Note
[Erased terms] in "DHCore.Dep.Erase"): one syntax for types and
expressions, without type annotations, casts and coercions. The shift and
substitution functions have the lemmas of "DHCore.Lemmas". See Note
[Variable lemmas by comparison] in "DHCore.Arith".

scripts/gen-dep-untyped.py generates this module from a table of the
constructors.
-}
module DHCore.Dep.Untyped (
    VisibilityClass (..),
    U (..),
    uBullet (..),
    shiftU (..),
    shiftUs (..),
    substVarU (..),
    substU (..),
    substUs (..),
    applyU (..),
    applyTyU (..),
    uConApp (..),
    UConSpine (..),
    uConSpineAcc (..),
    uConSpine (..),
    nthU (..),
    shiftApplyU (..),
    substApplyU (..),
    shiftApplyTyU (..),
    substApplyTyU (..),
    shiftNthU (..),
    substNthU (..),
    openU (..),
    shiftOpenU (..),
    substOpenU (..),
    substParamsU (..),
    substParamsUs (..),
    substParamsApplyTyU (..),
    shiftParamsU (..),
    shiftParamsUs (..),
    substSubstParamsU (..),
    substSubstParamsUs (..),
    substShiftU (..),
    substShiftUs (..),
    shiftShiftU (..),
    shiftShiftUs (..),
    shiftSubstU (..),
    shiftSubstUs (..),
    shiftInstU (..),
    shiftInstUs (..),
    substSubstU (..),
    substSubstUs (..),
) where

import DHCore.Arith
import DHCore.Dep.Prim (PrimLit)
import DHCore.Type (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Nominal classes of value and private dictionary binders.
data VisibilityClass = VisibleClass | InvisibleClass | DictionaryClass
    deriving (Eq, Show)

-- | Erased terms. See Note [Erased terms] in "DHCore.Dep.Erase".
data U
    = -- | A variable.
      UVar Nat
    | -- | The nominal class of a function binder.
      UVisibility VisibilityClass
    | -- | An unboxed primitive literal.
      ULit PrimLit
    | -- | A lambda: a term, type or coercion lambda. The body binds index 0.
      ULam U
    | -- | A package witness and payload.
      UPack U U
    | -- | A package opening. The payload binds index zero and the witness binds index one.
      UOpen U U
    | -- | An application to a term, a type or a coercion.
      UApp U U
    | {- | A constructor: the datatype, the constructor and the arguments
      (existential types, a constant for each equation, and fields).
      -}
      UCon Nat Nat (List U)
    | {- | A former that is not a redex: a tag, a datatype and the arguments.
      See Note [Erased terms] in "DHCore.Dep.Erase".
      -}
      UNode Nat Nat (List U)
    | -- | A curried type application.
      UTyApp U U
    | -- | A binder that is not a lambda (the body of a type former).
      UBind U
    | -- | A nominal barrier: newtype unfolding and phantom dropping do not cross it.
      UNom U
    | -- | An ordinary match.
      UCase U (List U)
    | -- | A strict literal match. Each branch binds the observed literal.
      UCaseLit U (List PrimLit) (List U) U
    | -- | A retained match: an alternative also gets a constant.
      UCaseR U (List U)
    | -- | A saturated family application with nominal arguments.
      UFam Nat (List U)
    | -- | A fixed point. The body binds index 0.
      UFix U
    deriving (Eq, Show)

-- | Make a gap for a new variable at position @c@.
shiftU :: Nat -> U -> U
shiftU c (UVar x) = UVar (shiftVar c x)
shiftU c (UVisibility a0) = UVisibility a0
shiftU c (ULit a0) = ULit a0
shiftU c (ULam a0) = ULam (shiftU (Succ c) a0)
shiftU c (UPack a0 a1) = UPack (shiftU c a0) (shiftU c a1)
shiftU c (UOpen a0 a1) = UOpen (shiftU c a0) (shiftU (Succ (Succ c)) a1)
shiftU c (UApp a0 a1) = UApp (shiftU c a0) (shiftU c a1)
shiftU c (UCon a0 a1 a2) = UCon a0 a1 (shiftUs c a2)
shiftU c (UNode a0 a1 a2) = UNode a0 a1 (shiftUs c a2)
shiftU c (UTyApp a0 a1) = UTyApp (shiftU c a0) (shiftU c a1)
shiftU c (UBind a0) = UBind (shiftU (Succ c) a0)
shiftU c (UNom a0) = UNom (shiftU c a0)
shiftU c (UCase a0 a1) = UCase (shiftU c a0) (shiftUs c a1)
shiftU c (UCaseLit a0 a1 a2 a3) = UCaseLit (shiftU c a0) a1 (shiftUs (Succ c) a2) (shiftU (Succ c) a3)
shiftU c (UCaseR a0 a1) = UCaseR (shiftU c a0) (shiftUs c a1)
shiftU c (UFam a0 a1) = UFam a0 (shiftUs c a1)
shiftU c (UFix a0) = UFix (shiftU (Succ c) a0)

-- | 'shiftU' on each term of a list.
shiftUs :: Nat -> List U -> List U
shiftUs _ [] = []
shiftUs c (t : ts) = shiftU c t : shiftUs c ts

-- | The result of a substitution at one variable occurrence.
substVarU :: U -> Maybe Nat -> U
substVarU s Nothing = s
substVarU _ (Just y) = UVar y

{- | Substitute @s@ for the variable at position @c@, and remove @c@ from the
scope.
-}
substU :: Nat -> U -> U -> U
substU c s (UVar x) = substVarU s (thick c x)
substU c s (UVisibility a0) = UVisibility a0
substU c s (ULit a0) = ULit a0
substU c s (ULam a0) = ULam (substU (Succ c) (shiftU Zero s) a0)
substU c s (UPack a0 a1) = UPack (substU c s a0) (substU c s a1)
substU c s (UOpen a0 a1) = UOpen (substU c s a0) (substU (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) a1)
substU c s (UApp a0 a1) = UApp (substU c s a0) (substU c s a1)
substU c s (UCon a0 a1 a2) = UCon a0 a1 (substUs c s a2)
substU c s (UNode a0 a1 a2) = UNode a0 a1 (substUs c s a2)
substU c s (UTyApp a0 a1) = UTyApp (substU c s a0) (substU c s a1)
substU c s (UBind a0) = UBind (substU (Succ c) (shiftU Zero s) a0)
substU c s (UNom a0) = UNom (substU c s a0)
substU c s (UCase a0 a1) = UCase (substU c s a0) (substUs c s a1)
substU c s (UCaseLit a0 a1 a2 a3) = UCaseLit (substU c s a0) a1 (substUs (Succ c) (shiftU Zero s) a2) (substU (Succ c) (shiftU Zero s) a3)
substU c s (UCaseR a0 a1) = UCaseR (substU c s a0) (substUs c s a1)
substU c s (UFam a0 a1) = UFam a0 (substUs c s a1)
substU c s (UFix a0) = UFix (substU (Succ c) (shiftU Zero s) a0)

-- | 'substU' on each term of a list.
substUs :: Nat -> U -> List U -> List U
substUs _ _ [] = []
substUs c s (t : ts) = substU c s t : substUs c s ts

-- | Closed dummy erased term (the erasure of 'unitBody', disjoint from @UNode Zero@).
uBullet :: U
uBullet =
    UNode
        (Succ (Succ Zero))
        Zero
        [ UNom (UCon Zero (Succ Zero) [])
        , UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []
        , UBind (UNode (Succ Zero) Zero [UVisibility VisibleClass, UNom (UCon Zero (Succ Zero) []), UVar Zero, UBind (UVar (Succ Zero))])
        ]

-- | An application to many arguments.
applyU :: U -> List U -> U
applyU f [] = f
applyU f (a : as) = applyU (UApp f a) as

-- | Curried type application to a list of argument terms, left to right.
applyTyU :: U -> List U -> U
applyTyU f [] = f
applyTyU f (a : as) = applyTyU (UTyApp f a) as

-- | An erased type constructor applied to a list of argument terms.
uConApp :: Nat -> List U -> U
uConApp d as = applyTyU (UNode Zero d []) as

-- | The result of decomposing an erased curried type-constructor spine.
data UConSpine
    = NoUConSpine
    | IsUConSpine Nat (List U)
    deriving (Eq, Show)

-- | Accumulate arguments of a curried type-constructor spine.
uConSpineAcc :: U -> List U -> UConSpine
uConSpineAcc (UNode Zero d []) acc = IsUConSpine d acc
uConSpineAcc (UTyApp f a) acc = uConSpineAcc f (a : acc)
uConSpineAcc (UNode Zero _ (_ : _)) _ = NoUConSpine
uConSpineAcc (UNode (Succ _) _ _) _ = NoUConSpine
uConSpineAcc (UVisibility _) _ = NoUConSpine
uConSpineAcc (ULit _) _ = NoUConSpine
uConSpineAcc (UVar _) _ = NoUConSpine
uConSpineAcc (ULam _) _ = NoUConSpine
uConSpineAcc (UApp _ _) _ = NoUConSpine
uConSpineAcc (UPack _ _) _ = NoUConSpine
uConSpineAcc (UOpen _ _) _ = NoUConSpine
uConSpineAcc (UCon _ _ _) _ = NoUConSpine
uConSpineAcc (UBind _) _ = NoUConSpine
uConSpineAcc (UNom _) _ = NoUConSpine
uConSpineAcc (UCase _ _) _ = NoUConSpine
uConSpineAcc (UCaseLit _ _ _ _) _ = NoUConSpine
uConSpineAcc (UCaseR _ _) _ = NoUConSpine
uConSpineAcc (UFam _ _) _ = NoUConSpine
uConSpineAcc (UFix _) _ = NoUConSpine

-- | Decompose an erased type-constructor spine @uConApp d as@.
uConSpine :: U -> UConSpine
uConSpine u = uConSpineAcc u []

-- | The term at a position of a list, or 'uBullet' when the list is too short.
nthU :: List U -> Nat -> U
nthU [] _ =
    UNode
        (Succ (Succ Zero))
        Zero
        [ UNom (UCon Zero (Succ Zero) [])
        , UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []
        , UBind (UNode (Succ Zero) Zero [UVisibility VisibleClass, UNom (UCon Zero (Succ Zero) []), UVar Zero, UBind (UVar (Succ Zero))])
        ]
nthU (a : _) Zero = a
nthU (_ : as) (Succ i) = nthU as i

-- | A shift moves into an application to many arguments.
shiftApplyU :: foreach (c :: Nat) (f :: U) (as :: List U) -> shiftU c (applyU f as) :~: applyU (shiftU c f) (shiftUs c as)
shiftApplyU _ _ [] = Refl
shiftApplyU c f (a : as) = case shiftApplyU c (UApp f a) as of
    Refl -> Refl

-- | A substitution moves into an application to many arguments.
substApplyU :: foreach (c :: Nat) (s :: U) (f :: U) (as :: List U) -> substU c s (applyU f as) :~: applyU (substU c s f) (substUs c s as)
substApplyU _ _ _ [] = Refl
substApplyU c s f (a : as) = case substApplyU c s (UApp f a) as of
    Refl -> Refl

-- | A shift moves into a curried type application spine.
shiftApplyTyU :: foreach (c :: Nat) (f :: U) (as :: List U) -> shiftU c (applyTyU f as) :~: applyTyU (shiftU c f) (shiftUs c as)
shiftApplyTyU _ _ [] = Refl
shiftApplyTyU c f (a : as) = case shiftApplyTyU c (UTyApp f a) as of
    Refl -> Refl

-- | A substitution moves into a curried type application spine.
substApplyTyU :: foreach (c :: Nat) (s :: U) (f :: U) (as :: List U) -> substU c s (applyTyU f as) :~: applyTyU (substU c s f) (substUs c s as)
substApplyTyU _ _ _ [] = Refl
substApplyTyU c s f (a : as) = case substApplyTyU c s (UTyApp f a) as of
    Refl -> Refl

-- | A shift moves into a position of a list.
shiftNthU :: foreach (c :: Nat) (as :: List U) (i :: Nat) -> shiftU c (nthU as i) :~: nthU (shiftUs c as) i
shiftNthU _ [] _ = Refl
shiftNthU _ (_ : _) Zero = Refl
shiftNthU c (_ : as) (Succ i) = shiftNthU c as i

-- | A substitution moves into a position of a list.
substNthU :: foreach (c :: Nat) (s :: U) (as :: List U) (i :: Nat) -> substU c s (nthU as i) :~: nthU (substUs c s as) i
substNthU _ _ [] _ = Refl
substNthU _ _ (_ : _) Zero = Refl
substNthU c s (_ : as) (Succ i) = substNthU c s as i

-- | Instantiate a package body first at its witness, then at its payload.
openU :: U -> U -> U -> U
openU w x b = substU Zero x (substU (Succ Zero) (shiftU Zero w) b)

-- | Opening commutes with weakening.
shiftOpenU :: foreach (c :: Nat) (w :: U) (x :: U) (b :: U) -> shiftU c (openU w x b) :~: openU (shiftU c w) (shiftU c x) (shiftU (Succ (Succ c)) b)
shiftOpenU c w x b = case shiftInstU Zero c LEZero x (substU (Succ Zero) (shiftU Zero w) b) of
    Refl -> case shiftInstU (Succ Zero) (Succ c) (LESucc LEZero) (shiftU Zero w) b of
        Refl -> case shiftShiftU (LEZero :: LE Zero c) w of Refl -> Refl

-- | Opening commutes with substitution.
substOpenU :: foreach (c :: Nat) (s :: U) (w :: U) (x :: U) (b :: U) -> substU c s (openU w x b) :~: openU (substU c s w) (substU c s x) (substU (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) b)
substOpenU c s w x b = case substSubstU Zero c LEZero s x (substU (Succ Zero) (shiftU Zero w) b) of
    Refl -> case substSubstU (Succ Zero) (Succ c) (LESucc LEZero) (shiftU Zero s) (shiftU Zero w) b of
        Refl -> case shiftSubstU Zero c LEZero s w of
            Refl -> case shiftShiftU (LEZero :: LE Zero Zero) s of Refl -> Refl

-- | Simultaneous parameter substitution on erased terms, for newtype unfolding.
substParamsU :: List U -> U -> U
substParamsU _ (UVisibility l) = UVisibility l
substParamsU _ (ULit l) = ULit l
substParamsU us (UVar x) = nthU us x
substParamsU us (ULam b) = ULam (substParamsU (UVar Zero : shiftUs Zero us) b)
substParamsU us (UPack w x) = UPack (substParamsU us w) (substParamsU us x)
substParamsU us (UOpen p b) = UOpen (substParamsU us p) (substParamsU (UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero us)) b)
substParamsU us (UApp f a) = UApp (substParamsU us f) (substParamsU us a)
substParamsU us (UCon d i as) = UCon d i (substParamsUs us as)
substParamsU us (UNode t d as) = UNode t d (substParamsUs us as)
substParamsU us (UTyApp f a) = UTyApp (substParamsU us f) (substParamsU us a)
substParamsU us (UBind b) = UBind (substParamsU (UVar Zero : shiftUs Zero us) b)
substParamsU us (UNom a) = UNom (substParamsU us a)
substParamsU us (UCase s alts) = UCase (substParamsU us s) (substParamsUs us alts)
substParamsU us (UCaseLit s keys alts def) = UCaseLit (substParamsU us s) keys (substParamsUs (UVar Zero : shiftUs Zero us) alts) (substParamsU (UVar Zero : shiftUs Zero us) def)
substParamsU us (UCaseR s alts) = UCaseR (substParamsU us s) (substParamsUs us alts)
substParamsU us (UFam f args) = UFam f (substParamsUs us args)
substParamsU us (UFix b) = UFix (substParamsU (UVar Zero : shiftUs Zero us) b)

-- | 'substParamsU' on each term of a list.
substParamsUs :: List U -> List U -> List U
substParamsUs _ [] = []
substParamsUs us (a : as) = substParamsU us a : substParamsUs us as

-- | Parameter substitution moves into a curried type application spine.
substParamsApplyTyU :: foreach (us :: List U) (f :: U) (as :: List U) -> substParamsU us (applyTyU f as) :~: applyTyU (substParamsU us f) (substParamsUs us as)
substParamsApplyTyU _ _ [] = Refl
substParamsApplyTyU us f (a : as) = substParamsApplyTyU us (UTyApp f a) as

-- | A shift moves into parameter substitution on erased terms.
shiftParamsU :: foreach (c :: Nat) (us :: List U) (u :: U) -> shiftU c (substParamsU us u) :~: substParamsU (shiftUs c us) u
shiftParamsU _ _ (UVisibility _) = Refl
shiftParamsU _ _ (ULit _) = Refl
shiftParamsU c us (UVar x) = shiftNthU c us x
shiftParamsU c us (ULam b) = case shiftShiftUs (LEZero :: LE Zero c) us of
    Refl -> case shiftParamsU (Succ c) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl
shiftParamsU c us (UPack w x) = case shiftParamsU c us w of
    Refl -> case shiftParamsU c us x of Refl -> Refl
shiftParamsU c us (UOpen p b) = case shiftParamsU c us p of
    Refl -> case shiftShiftUs (LEZero :: LE Zero c) us of
        Refl -> case shiftShiftUs (LEZero :: LE Zero (Succ c)) (UVar Zero : shiftUs Zero us) of
            Refl -> case shiftParamsU (Succ (Succ c)) (UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero us)) b of Refl -> Refl
shiftParamsU c us (UApp f a) = case shiftParamsU c us f of
    Refl -> case shiftParamsU c us a of
        Refl -> Refl
shiftParamsU c us (UCon _ _ as) = case shiftParamsUs c us as of
    Refl -> Refl
shiftParamsU c us (UNode _ _ as) = case shiftParamsUs c us as of
    Refl -> Refl
shiftParamsU c us (UTyApp f a) = case shiftParamsU c us f of
    Refl -> case shiftParamsU c us a of
        Refl -> Refl
shiftParamsU c us (UBind b) = case shiftShiftUs (LEZero :: LE Zero c) us of
    Refl -> case shiftParamsU (Succ c) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl
shiftParamsU c us (UNom a) = case shiftParamsU c us a of
    Refl -> Refl
shiftParamsU c us (UCase s alts) = case shiftParamsU c us s of
    Refl -> case shiftParamsUs c us alts of
        Refl -> Refl
shiftParamsU c us (UCaseLit s _ alts def) = case shiftParamsU c us s of
    Refl -> case shiftShiftUs (LEZero :: LE Zero c) us of
        Refl -> case shiftParamsUs (Succ c) (UVar Zero : shiftUs Zero us) alts of
            Refl -> case shiftParamsU (Succ c) (UVar Zero : shiftUs Zero us) def of
                Refl -> Refl
shiftParamsU c us (UCaseR s alts) = case shiftParamsU c us s of
    Refl -> case shiftParamsUs c us alts of
        Refl -> Refl
shiftParamsU c us (UFam _ args) = case shiftParamsUs c us args of Refl -> Refl
shiftParamsU c us (UFix b) = case shiftShiftUs (LEZero :: LE Zero c) us of
    Refl -> case shiftParamsU (Succ c) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl

-- | 'shiftParamsU' on each term of a list.
shiftParamsUs :: foreach (c :: Nat) (us :: List U) (as :: List U) -> shiftUs c (substParamsUs us as) :~: substParamsUs (shiftUs c us) as
shiftParamsUs _ _ [] = Refl
shiftParamsUs c us (a : as) = case shiftParamsU c us a of
    Refl -> case shiftParamsUs c us as of
        Refl -> Refl

-- | A substitution moves into parameter substitution on erased terms.
substSubstParamsU :: foreach (c :: Nat) (s :: U) (us :: List U) (u :: U) -> substU c s (substParamsU us u) :~: substParamsU (substUs c s us) u
substSubstParamsU _ _ _ (UVisibility _) = Refl
substSubstParamsU _ _ _ (ULit _) = Refl
substSubstParamsU c s us (UVar x) = substNthU c s us x
substSubstParamsU c s us (ULam b) = case shiftSubstUs Zero c LEZero s us of
    Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl
substSubstParamsU c s us (UPack w x) = case substSubstParamsU c s us w of
    Refl -> case substSubstParamsU c s us x of Refl -> Refl
substSubstParamsU c s us (UOpen p b) = case substSubstParamsU c s us p of
    Refl -> case shiftSubstUs Zero c LEZero s us of
        Refl -> case shiftSubstUs Zero (Succ c) LEZero (shiftU Zero s) (UVar Zero : shiftUs Zero us) of
            Refl -> case substSubstParamsU (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) (UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero us)) b of Refl -> Refl
substSubstParamsU c s us (UApp f a) = case substSubstParamsU c s us f of
    Refl -> case substSubstParamsU c s us a of
        Refl -> Refl
substSubstParamsU c s us (UCon _ _ as) = case substSubstParamsUs c s us as of
    Refl -> Refl
substSubstParamsU c s us (UNode _ _ as) = case substSubstParamsUs c s us as of
    Refl -> Refl
substSubstParamsU c s us (UTyApp f a) = case substSubstParamsU c s us f of
    Refl -> case substSubstParamsU c s us a of
        Refl -> Refl
substSubstParamsU c s us (UBind b) = case shiftSubstUs Zero c LEZero s us of
    Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl
substSubstParamsU c s us (UNom a) = case substSubstParamsU c s us a of
    Refl -> Refl
substSubstParamsU c s us (UCase s0 alts) = case substSubstParamsU c s us s0 of
    Refl -> case substSubstParamsUs c s us alts of
        Refl -> Refl
substSubstParamsU c s us (UCaseLit s0 _ alts def) = case substSubstParamsU c s us s0 of
    Refl -> case shiftSubstUs Zero c LEZero s us of
        Refl -> case substSubstParamsUs (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) alts of
            Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) def of
                Refl -> Refl
substSubstParamsU c s us (UCaseR s0 alts) = case substSubstParamsU c s us s0 of
    Refl -> case substSubstParamsUs c s us alts of
        Refl -> Refl
substSubstParamsU c s us (UFam _ args) = case substSubstParamsUs c s us args of Refl -> Refl
substSubstParamsU c s us (UFix b) = case shiftSubstUs Zero c LEZero s us of
    Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of
        Refl -> Refl

-- | 'substSubstParamsU' on each term of a list.
substSubstParamsUs :: foreach (c :: Nat) (s :: U) (us :: List U) (as :: List U) -> substUs c s (substParamsUs us as) :~: substParamsUs (substUs c s us) as
substSubstParamsUs _ _ _ [] = Refl
substSubstParamsUs c s us (a : as) = case substSubstParamsU c s us a of
    Refl -> case substSubstParamsUs c s us as of
        Refl -> Refl

-- | A substitution at a fresh variable cancels a shift.
substShiftU :: foreach (c :: Nat) (s :: U) (t :: U) -> substU c s (shiftU c t) :~: t
substShiftU c _ (UVar x) = case thickShiftVar c x of
    Refl -> Refl
substShiftU _ _ (UVisibility _) = Refl
substShiftU _ _ (ULit _) = Refl
substShiftU c s (ULam a0) = case substShiftU (Succ c) (shiftU Zero s) a0 of
    Refl -> Refl
substShiftU c s (UPack a0 a1) = case substShiftU c s a0 of
    Refl -> case substShiftU c s a1 of
        Refl -> Refl
substShiftU c s (UOpen a0 a1) = case substShiftU c s a0 of
    Refl -> case substShiftU (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) a1 of
        Refl -> Refl
substShiftU c s (UApp a0 a1) = case substShiftU c s a0 of
    Refl -> case substShiftU c s a1 of
        Refl -> Refl
substShiftU c s (UCon _ _ a2) = case substShiftUs c s a2 of
    Refl -> Refl
substShiftU c s (UNode _ _ a2) = case substShiftUs c s a2 of
    Refl -> Refl
substShiftU c s (UTyApp a0 a1) = case substShiftU c s a0 of
    Refl -> case substShiftU c s a1 of
        Refl -> Refl
substShiftU c s (UBind a0) = case substShiftU (Succ c) (shiftU Zero s) a0 of
    Refl -> Refl
substShiftU c s (UNom a0) = case substShiftU c s a0 of
    Refl -> Refl
substShiftU c s (UCase a0 a1) = case substShiftU c s a0 of
    Refl -> case substShiftUs c s a1 of
        Refl -> Refl
substShiftU c s (UCaseLit a0 _ a2 a3) = case substShiftU c s a0 of
    Refl -> case substShiftUs (Succ c) (shiftU Zero s) a2 of
        Refl -> case substShiftU (Succ c) (shiftU Zero s) a3 of
            Refl -> Refl
substShiftU c s (UCaseR a0 a1) = case substShiftU c s a0 of
    Refl -> case substShiftUs c s a1 of
        Refl -> Refl
substShiftU c s (UFam _ a1) = case substShiftUs c s a1 of
    Refl -> Refl
substShiftU c s (UFix a0) = case substShiftU (Succ c) (shiftU Zero s) a0 of
    Refl -> Refl

-- | 'substShiftU' on each term of a list.
substShiftUs :: foreach (c :: Nat) (s :: U) (t :: List U) -> substUs c s (shiftUs c t) :~: t
substShiftUs _ _ [] = Refl
substShiftUs c s (x : xs) = case substShiftU c s x of
    Refl -> case substShiftUs c s xs of
        Refl -> Refl

-- | Two shifts commute: for @i <= c@.
shiftShiftU ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: U) ->
    shiftU (Succ c) (shiftU i t) :~: shiftU i (shiftU c t)
shiftShiftU le (UVar x) = case shiftVarShiftVarE le x of
    Refl -> Refl
shiftShiftU _ (UVisibility _) = Refl
shiftShiftU _ (ULit _) = Refl
shiftShiftU le (ULam a0) = case shiftShiftU (LESucc le) a0 of
    Refl -> Refl
shiftShiftU le (UPack a0 a1) = case shiftShiftU le a0 of
    Refl -> case shiftShiftU le a1 of
        Refl -> Refl
shiftShiftU le (UOpen a0 a1) = case shiftShiftU le a0 of
    Refl -> case shiftShiftU (LESucc (LESucc le)) a1 of
        Refl -> Refl
shiftShiftU le (UApp a0 a1) = case shiftShiftU le a0 of
    Refl -> case shiftShiftU le a1 of
        Refl -> Refl
shiftShiftU le (UCon _ _ a2) = case shiftShiftUs le a2 of
    Refl -> Refl
shiftShiftU le (UNode _ _ a2) = case shiftShiftUs le a2 of
    Refl -> Refl
shiftShiftU le (UTyApp a0 a1) = case shiftShiftU le a0 of
    Refl -> case shiftShiftU le a1 of
        Refl -> Refl
shiftShiftU le (UBind a0) = case shiftShiftU (LESucc le) a0 of
    Refl -> Refl
shiftShiftU le (UNom a0) = case shiftShiftU le a0 of
    Refl -> Refl
shiftShiftU le (UCase a0 a1) = case shiftShiftU le a0 of
    Refl -> case shiftShiftUs le a1 of
        Refl -> Refl
shiftShiftU le (UCaseLit a0 _ a2 a3) = case shiftShiftU le a0 of
    Refl -> case shiftShiftUs (LESucc le) a2 of
        Refl -> case shiftShiftU (LESucc le) a3 of
            Refl -> Refl
shiftShiftU le (UCaseR a0 a1) = case shiftShiftU le a0 of
    Refl -> case shiftShiftUs le a1 of
        Refl -> Refl
shiftShiftU le (UFam _ a1) = case shiftShiftUs le a1 of
    Refl -> Refl
shiftShiftU le (UFix a0) = case shiftShiftU (LESucc le) a0 of
    Refl -> Refl

-- | 'shiftShiftU' on each term of a list.
shiftShiftUs ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: List U) ->
    shiftUs (Succ c) (shiftUs i t) :~: shiftUs i (shiftUs c t)
shiftShiftUs _ [] = Refl
shiftShiftUs le (x : xs) = case shiftShiftU le x of
    Refl -> case shiftShiftUs le xs of
        Refl -> Refl

-- | A shift commutes with a substitution above it: for @i <= c@.
shiftSubstU ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: U) (t :: U) ->
    substU (Succ c) (shiftU i s) (shiftU i t) :~: shiftU i (substU c s t)
shiftSubstU i c le s (UVar x) = shiftSubstVarU x i c le s (tri x c) (dich i x)
shiftSubstU _ _ _ _ (UVisibility _) = Refl
shiftSubstU _ _ _ _ (ULit _) = Refl
shiftSubstU i c le s (ULam a0) = case shiftShiftU (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstU (Succ i) (Succ c) (LESucc le) (shiftU Zero s) a0 of
        Refl -> Refl
shiftSubstU i c le s (UPack a0 a1) = case shiftSubstU i c le s a0 of
    Refl -> case shiftSubstU i c le s a1 of
        Refl -> Refl
shiftSubstU i c le s (UOpen a0 a1) = case shiftShiftU (LEZero :: LE Zero i) s of
    Refl -> case shiftShiftU (LEZero :: LE Zero (Succ i)) (shiftU Zero s) of
        Refl -> case shiftSubstU i c le s a0 of
            Refl -> case shiftSubstU (Succ (Succ i)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftU Zero (shiftU Zero s)) a1 of
                Refl -> Refl
shiftSubstU i c le s (UApp a0 a1) = case shiftSubstU i c le s a0 of
    Refl -> case shiftSubstU i c le s a1 of
        Refl -> Refl
shiftSubstU i c le s (UCon _ _ a2) = case shiftSubstUs i c le s a2 of
    Refl -> Refl
shiftSubstU i c le s (UNode _ _ a2) = case shiftSubstUs i c le s a2 of
    Refl -> Refl
shiftSubstU i c le s (UTyApp a0 a1) = case shiftSubstU i c le s a0 of
    Refl -> case shiftSubstU i c le s a1 of
        Refl -> Refl
shiftSubstU i c le s (UBind a0) = case shiftShiftU (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstU (Succ i) (Succ c) (LESucc le) (shiftU Zero s) a0 of
        Refl -> Refl
shiftSubstU i c le s (UNom a0) = case shiftSubstU i c le s a0 of
    Refl -> Refl
shiftSubstU i c le s (UCase a0 a1) = case shiftSubstU i c le s a0 of
    Refl -> case shiftSubstUs i c le s a1 of
        Refl -> Refl
shiftSubstU i c le s (UCaseLit a0 _ a2 a3) = case shiftShiftU (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstU i c le s a0 of
        Refl -> case shiftSubstUs (Succ i) (Succ c) (LESucc le) (shiftU Zero s) a2 of
            Refl -> case shiftSubstU (Succ i) (Succ c) (LESucc le) (shiftU Zero s) a3 of
                Refl -> Refl
shiftSubstU i c le s (UCaseR a0 a1) = case shiftSubstU i c le s a0 of
    Refl -> case shiftSubstUs i c le s a1 of
        Refl -> Refl
shiftSubstU i c le s (UFam _ a1) = case shiftSubstUs i c le s a1 of
    Refl -> Refl
shiftSubstU i c le s (UFix a0) = case shiftShiftU (LEZero :: LE Zero i) s of
    Refl -> case shiftSubstU (Succ i) (Succ c) (LESucc le) (shiftU Zero s) a0 of
        Refl -> Refl

-- | 'shiftSubstU' on each term of a list.
shiftSubstUs ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: U) (t :: List U) ->
    substUs (Succ c) (shiftU i s) (shiftUs i t) :~: shiftUs i (substUs c s t)
shiftSubstUs _ _ _ _ [] = Refl
shiftSubstUs i c le s (x : xs) = case shiftSubstU i c le s x of
    Refl -> case shiftSubstUs i c le s xs of
        Refl -> Refl

-- | A shift above a substitution moves into it: for @j <= c@.
shiftInstU ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: U) (b :: U) ->
    shiftU c (substU j t b) :~: substU j (shiftU c t) (shiftU (Succ c) b)
shiftInstU j c le t (UVar x) = shiftInstVarU x j c le t (tri x j)
shiftInstU _ _ _ _ (UVisibility _) = Refl
shiftInstU _ _ _ _ (ULit _) = Refl
shiftInstU j c le t (ULam a0) = case shiftShiftU (LEZero :: LE Zero c) t of
    Refl -> case shiftInstU (Succ j) (Succ c) (LESucc le) (shiftU Zero t) a0 of
        Refl -> Refl
shiftInstU j c le t (UPack a0 a1) = case shiftInstU j c le t a0 of
    Refl -> case shiftInstU j c le t a1 of
        Refl -> Refl
shiftInstU j c le t (UOpen a0 a1) = case shiftShiftU (LEZero :: LE Zero c) t of
    Refl -> case shiftShiftU (LEZero :: LE Zero (Succ c)) (shiftU Zero t) of
        Refl -> case shiftInstU j c le t a0 of
            Refl -> case shiftInstU (Succ (Succ j)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftU Zero (shiftU Zero t)) a1 of
                Refl -> Refl
shiftInstU j c le t (UApp a0 a1) = case shiftInstU j c le t a0 of
    Refl -> case shiftInstU j c le t a1 of
        Refl -> Refl
shiftInstU j c le t (UCon _ _ a2) = case shiftInstUs j c le t a2 of
    Refl -> Refl
shiftInstU j c le t (UNode _ _ a2) = case shiftInstUs j c le t a2 of
    Refl -> Refl
shiftInstU j c le t (UTyApp a0 a1) = case shiftInstU j c le t a0 of
    Refl -> case shiftInstU j c le t a1 of
        Refl -> Refl
shiftInstU j c le t (UBind a0) = case shiftShiftU (LEZero :: LE Zero c) t of
    Refl -> case shiftInstU (Succ j) (Succ c) (LESucc le) (shiftU Zero t) a0 of
        Refl -> Refl
shiftInstU j c le t (UNom a0) = case shiftInstU j c le t a0 of
    Refl -> Refl
shiftInstU j c le t (UCase a0 a1) = case shiftInstU j c le t a0 of
    Refl -> case shiftInstUs j c le t a1 of
        Refl -> Refl
shiftInstU j c le t (UCaseLit a0 _ a2 a3) = case shiftShiftU (LEZero :: LE Zero c) t of
    Refl -> case shiftInstU j c le t a0 of
        Refl -> case shiftInstUs (Succ j) (Succ c) (LESucc le) (shiftU Zero t) a2 of
            Refl -> case shiftInstU (Succ j) (Succ c) (LESucc le) (shiftU Zero t) a3 of
                Refl -> Refl
shiftInstU j c le t (UCaseR a0 a1) = case shiftInstU j c le t a0 of
    Refl -> case shiftInstUs j c le t a1 of
        Refl -> Refl
shiftInstU j c le t (UFam _ a1) = case shiftInstUs j c le t a1 of
    Refl -> Refl
shiftInstU j c le t (UFix a0) = case shiftShiftU (LEZero :: LE Zero c) t of
    Refl -> case shiftInstU (Succ j) (Succ c) (LESucc le) (shiftU Zero t) a0 of
        Refl -> Refl

-- | 'shiftInstU' on each term of a list.
shiftInstUs ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: U) (b :: List U) ->
    shiftUs c (substUs j t b) :~: substUs j (shiftU c t) (shiftUs (Succ c) b)
shiftInstUs _ _ _ _ [] = Refl
shiftInstUs j c le t (x : xs) = case shiftInstU j c le t x of
    Refl -> case shiftInstUs j c le t xs of
        Refl -> Refl

-- | Two substitutions commute: for @j <= c@.
substSubstU ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: U) (t :: U) (b :: U) ->
    substU c s (substU j t b) :~: substU j (substU c s t) (substU (Succ c) (shiftU j s) b)
substSubstU j c le s t (UVar x) = substSubstVarU x j c le s t (tri x j)
substSubstU _ _ _ _ _ (UVisibility _) = Refl
substSubstU _ _ _ _ _ (ULit _) = Refl
substSubstU j c le s t (ULam a0) = case shiftSubstU Zero c LEZero s t of
    Refl -> case shiftShiftU (LEZero :: LE Zero j) s of
        Refl -> case substSubstU (Succ j) (Succ c) (LESucc le) (shiftU Zero s) (shiftU Zero t) a0 of
            Refl -> Refl
substSubstU j c le s t (UPack a0 a1) = case substSubstU j c le s t a0 of
    Refl -> case substSubstU j c le s t a1 of
        Refl -> Refl
substSubstU j c le s t (UOpen a0 a1) = case shiftSubstU Zero c LEZero s t of
    Refl -> case shiftShiftU (LEZero :: LE Zero j) s of
        Refl -> case shiftSubstU Zero (Succ c) LEZero (shiftU Zero s) (shiftU Zero t) of
            Refl -> case shiftShiftU (LEZero :: LE Zero (Succ j)) (shiftU Zero s) of
                Refl -> case substSubstU j c le s t a0 of
                    Refl -> case substSubstU (Succ (Succ j)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftU Zero (shiftU Zero s)) (shiftU Zero (shiftU Zero t)) a1 of
                        Refl -> Refl
substSubstU j c le s t (UApp a0 a1) = case substSubstU j c le s t a0 of
    Refl -> case substSubstU j c le s t a1 of
        Refl -> Refl
substSubstU j c le s t (UCon _ _ a2) = case substSubstUs j c le s t a2 of
    Refl -> Refl
substSubstU j c le s t (UNode _ _ a2) = case substSubstUs j c le s t a2 of
    Refl -> Refl
substSubstU j c le s t (UTyApp a0 a1) = case substSubstU j c le s t a0 of
    Refl -> case substSubstU j c le s t a1 of
        Refl -> Refl
substSubstU j c le s t (UBind a0) = case shiftSubstU Zero c LEZero s t of
    Refl -> case shiftShiftU (LEZero :: LE Zero j) s of
        Refl -> case substSubstU (Succ j) (Succ c) (LESucc le) (shiftU Zero s) (shiftU Zero t) a0 of
            Refl -> Refl
substSubstU j c le s t (UNom a0) = case substSubstU j c le s t a0 of
    Refl -> Refl
substSubstU j c le s t (UCase a0 a1) = case substSubstU j c le s t a0 of
    Refl -> case substSubstUs j c le s t a1 of
        Refl -> Refl
substSubstU j c le s t (UCaseLit a0 _ a2 a3) = case shiftSubstU Zero c LEZero s t of
    Refl -> case shiftShiftU (LEZero :: LE Zero j) s of
        Refl -> case substSubstU j c le s t a0 of
            Refl -> case substSubstUs (Succ j) (Succ c) (LESucc le) (shiftU Zero s) (shiftU Zero t) a2 of
                Refl -> case substSubstU (Succ j) (Succ c) (LESucc le) (shiftU Zero s) (shiftU Zero t) a3 of
                    Refl -> Refl
substSubstU j c le s t (UCaseR a0 a1) = case substSubstU j c le s t a0 of
    Refl -> case substSubstUs j c le s t a1 of
        Refl -> Refl
substSubstU j c le s t (UFam _ a1) = case substSubstUs j c le s t a1 of
    Refl -> Refl
substSubstU j c le s t (UFix a0) = case shiftSubstU Zero c LEZero s t of
    Refl -> case shiftShiftU (LEZero :: LE Zero j) s of
        Refl -> case substSubstU (Succ j) (Succ c) (LESucc le) (shiftU Zero s) (shiftU Zero t) a0 of
            Refl -> Refl

-- | 'substSubstU' on each term of a list.
substSubstUs ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: U) (t :: U) (b :: List U) ->
    substUs c s (substUs j t b) :~: substUs j (substU c s t) (substUs (Succ c) (shiftU j s) b)
substSubstUs _ _ _ _ _ [] = Refl
substSubstUs j c le s t (x : xs) = case substSubstU j c le s t x of
    Refl -> case substSubstUs j c le s t xs of
        Refl -> Refl

-- | The variable case of 'shiftSubstU'.
shiftSubstVarU ::
    foreach (x :: Nat) (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: U) ->
    Tri x c ->
    Dich i x ->
    substVarU (shiftU i s) (thick (Succ c) (shiftVar i x)) :~: shiftU i (substVarU s (thick c x))
shiftSubstVarU x i c _ _ (TriLt xc) (DichGt xi) = case thickLt c x xc of
    Refl -> case shiftVarLt i x xi of
        Refl -> case thickLt (Succ c) x (ltSuccR xc) of
            Refl -> Refl
shiftSubstVarU x i c _ _ (TriLt xc) (DichLe ix) = case thickLt c x xc of
    Refl -> case shiftVarGe i x ix of
        Refl -> case thickLt (Succ c) (Succ x) (LESucc xc) of
            Refl -> Refl
shiftSubstVarU _ i c le _ (TriEq Refl) _ = case thickEq c of
    Refl -> case shiftVarGe i c le of
        Refl -> case thickEq (Succ c) of
            Refl -> Refl
shiftSubstVarU _ i c le _ (TriGt y Refl cy) _ = case thickGt c y cy of
    Refl -> case shiftVarGe i y (leTrans le cy) of
        Refl -> case shiftVarGe i (Succ y) (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (Succ c) (Succ y) (LESucc cy) of
                Refl -> Refl

-- | The variable case of 'shiftInstU'.
shiftInstVarU ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: U) ->
    Tri x j ->
    shiftU c (substVarU t (thick j x)) :~: substVarU (shiftU c t) (thick j (shiftVar (Succ c) x))
shiftInstVarU x j c le _ (TriLt xj) = case thickLt j x xj of
    Refl -> case shiftVarLt c x (ltLeTrans xj le) of
        Refl -> case shiftVarLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
shiftInstVarU _ j c le _ (TriEq Refl) = case thickEq j of
    Refl -> case shiftVarLt (Succ c) j (leToLtSucc le) of
        Refl -> Refl
shiftInstVarU _ j c _ _ (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> case thickGt j (shiftVar c y) (leTrans jy (leShiftVar c y)) of
        Refl -> Refl

-- | The variable case of 'substSubstU'.
substSubstVarU ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: U) (t :: U) ->
    Tri x j ->
    substU c s (substVarU t (thick j x))
        :~: substU j (substU c s t) (substVarU (shiftU j s) (thick (Succ c) x))
substSubstVarU x j c le _ _ (TriLt xj) = case thickLt j x xj of
    Refl -> case thickLt c x (ltLeTrans xj le) of
        Refl -> case thickLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
substSubstVarU _ j c le _ _ (TriEq Refl) = case thickEq j of
    Refl -> case thickLt (Succ c) j (leToLtSucc le) of
        Refl -> Refl
substSubstVarU _ j c le s t (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> substSubstAboveU y j c le s t jy (tri y c)

-- | The case @x = y + 1@ with @j <= y@ of 'substSubstVarU'.
substSubstAboveU ::
    foreach (y :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: U) (t :: U) ->
    LE j y ->
    Tri y c ->
    substU c s (UVar y)
        :~: substU j (substU c s t) (substVarU (shiftU j s) (thick (Succ c) (Succ y)))
substSubstAboveU y j c _ _ _ jy (TriLt yc) = case thickLt c y yc of
    Refl -> case thickLt (Succ c) (Succ y) (LESucc yc) of
        Refl -> case thickGt j y jy of
            Refl -> Refl
substSubstAboveU _ j c _ s t _ (TriEq Refl) = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl -> case substShiftU j (substU c s t) s of
            Refl -> Refl
substSubstAboveU _ j c le _ _ _ (TriGt z Refl cz) = case thickGt c z cz of
    Refl -> case thickGt (Succ c) (Succ z) (LESucc cz) of
        Refl -> case thickGt j z (leTrans le cz) of
            Refl -> Refl
