{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The erased terms of the consistency proof of the second kernel (Note
[Erased terms] in "DHCore.Dep.Erase"): one syntax for types and
expressions, without type annotations, casts and coercions.

All structural shift, substitution, and parameter-substitution commutation laws
transport generically from "Data.Syntax.DeBruijn.Dependent".
-}
module DHCore.Dep.Untyped (
    VisibilityClass (..),
    U (..),
    intOfU (..),
    IntSource (..),
    intSource,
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

import DHCore.Arith (LE (..), shiftVarShiftVarE)
import DHCore.Dep.Prim (PrimLit (..), Signed)
import DHCore.Dep.Prim.IntAdd (IntWidth)
import DHCore.Type (shiftVar (..), thick (..))
import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Syntax.DeBruijn.Dependent (
    Arg (..),
    Tm (..),
    Tm1,
    nthTm1 (..),
    shiftInstTm,
    shiftParams1With,
    shiftSubstTm,
    shiftTm (..),
    shiftTms (..),
    singleRepl (..),
    substParams1With (..),
    substParamsList1With (..),
    substShiftTm,
    substSubstParams1With,
    substSubstTm,
    substTm (..),
    substTms (..),
    substVar (..),
 )
import Data.Type.Equality (sym, (:~:) (Refl))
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
    | -- | Target-width addition with two strict operands.
      UIntAdd IntWidth U U
    | -- | A strict literal match. Each branch binds the observed literal.
      UCaseLit U (List PrimLit) (List U) U
    | -- | A retained match: an alternative also gets a constant.
      UCaseR U (List U)
    | -- | A saturated family application with nominal arguments.
      UFam Nat (List U)
    | -- | A fixed point. The body binds index 0.
      UFix U
    deriving (Eq, Show)

-- | Read an Int literal without evaluating its term.
intOfU :: U -> Maybe Signed
intOfU (ULit (LInt n)) = Just n
intOfU _ = Nothing

-- | Evidence that the nominal term is or is not an Int literal.
type IntSource :: U -> Type
data IntSource u where
    SourceInt :: IntSource (ULit (LInt n))
    SourceOther :: intOfU u :~: Nothing -> IntSource u

-- | Classify a nominal term for complete development of Int addition.
intSource :: foreach (u :: U) -> IntSource u
intSource (ULit (LInt _)) = SourceInt
intSource (UVar _) = SourceOther Refl
intSource (UVisibility _) = SourceOther Refl
intSource (ULit (LChar _)) = SourceOther Refl
intSource (ULit (LWord _)) = SourceOther Refl
intSource (ULit (LFloat _)) = SourceOther Refl
intSource (ULit (LDouble _)) = SourceOther Refl
intSource (ULit (LBigNat _)) = SourceOther Refl
intSource (ULit LUnit) = SourceOther Refl
intSource (ULam _) = SourceOther Refl
intSource (UPack _ _) = SourceOther Refl
intSource (UOpen _ _) = SourceOther Refl
intSource (UApp _ _) = SourceOther Refl
intSource (UCon _ _ _) = SourceOther Refl
intSource (UNode _ _ _) = SourceOther Refl
intSource (UTyApp _ _) = SourceOther Refl
intSource (UBind _) = SourceOther Refl
intSource (UNom _) = SourceOther Refl
intSource (UCase _ _) = SourceOther Refl
intSource (UCaseLit _ _ _ _) = SourceOther Refl
intSource (UCaseR _ _) = SourceOther Refl
intSource (UFam _ _) = SourceOther Refl
intSource (UFix _) = SourceOther Refl
intSource (UIntAdd _ _ _) = SourceOther Refl

-- | Make a gap for a new variable at position @c@.
shiftU :: Nat -> U -> U
shiftU c (UVar x) = UVar (shiftVar c x)
shiftU _ (UVisibility a0) = UVisibility a0
shiftU _ (ULit a0) = ULit a0
shiftU c (ULam a0) = ULam (shiftU (Succ c) a0)
shiftU c (UPack a0 a1) = UPack (shiftU c a0) (shiftU c a1)
shiftU c (UOpen a0 a1) = UOpen (shiftU c a0) (shiftU (Succ (Succ c)) a1)
shiftU c (UIntAdd w a0 a1) = UIntAdd w (shiftU c a0) (shiftU c a1)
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
substU _ _ (UVisibility a0) = UVisibility a0
substU _ _ (ULit a0) = ULit a0
substU c s (ULam a0) = ULam (substU (Succ c) (shiftU Zero s) a0)
substU c s (UPack a0 a1) = UPack (substU c s a0) (substU c s a1)
substU c s (UOpen a0 a1) = UOpen (substU c s a0) (substU (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) a1)
substU c s (UIntAdd w a0 a1) = UIntAdd w (substU c s a0) (substU c s a1)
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
        , UBind
            ( UNode
                (Succ Zero)
                Zero
                [ UVisibility VisibleClass
                , UNom (UCon Zero (Succ Zero) [])
                , UNom (UNode (Succ (Succ (Succ Zero))) Zero [])
                , UVar Zero
                , UBind (UVar (Succ Zero))
                ]
            )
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
uConSpineAcc (UIntAdd _ _ _) _ = NoUConSpine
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
        , UBind
            ( UNode
                (Succ Zero)
                Zero
                [ UVisibility VisibleClass
                , UNom (UCon Zero (Succ Zero) [])
                , UNom (UNode (Succ (Succ (Succ Zero))) Zero [])
                , UVar Zero
                , UBind (UVar (Succ Zero))
                ]
            )
        ]
nthU (a : _) Zero = a
nthU (_ : as) (Succ i) = nthU as i

-- | A shift moves into an application to many arguments.
shiftApplyU :: foreach (c :: Nat) (f :: U) (as :: List U) -> shiftU c (applyU f as) :~: applyU (shiftU c f) (shiftUs c as)
shiftApplyU _ _ [] = Refl
shiftApplyU c f (a : as) = case shiftApplyU c (UApp f a) as of Refl -> Refl

-- | A substitution moves into an application to many arguments.
substApplyU :: foreach (c :: Nat) (s :: U) (f :: U) (as :: List U) -> substU c s (applyU f as) :~: applyU (substU c s f) (substUs c s as)
substApplyU _ _ _ [] = Refl
substApplyU c s f (a : as) = case substApplyU c s (UApp f a) as of Refl -> Refl

-- | A shift moves into a curried type application spine.
shiftApplyTyU :: foreach (c :: Nat) (f :: U) (as :: List U) -> shiftU c (applyTyU f as) :~: applyTyU (shiftU c f) (shiftUs c as)
shiftApplyTyU _ _ [] = Refl
shiftApplyTyU c f (a : as) = case shiftApplyTyU c (UTyApp f a) as of Refl -> Refl

-- | A substitution moves into a curried type application spine.
substApplyTyU :: foreach (c :: Nat) (s :: U) (f :: U) (as :: List U) -> substU c s (applyTyU f as) :~: applyTyU (substU c s f) (substUs c s as)
substApplyTyU _ _ _ [] = Refl
substApplyTyU c s f (a : as) = case substApplyTyU c s (UTyApp f a) as of Refl -> Refl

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
substParamsU us (UIntAdd w f a) = UIntAdd w (substParamsU us f) (substParamsU us a)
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

-- ---------------------------------------------------------------------------
-- Generic Desc1 view and structural law transport
-- ---------------------------------------------------------------------------

-- | Constructor tags with static payloads for 'U'.
data UTag
    = TUVisibility VisibilityClass
    | TULit PrimLit
    | TULam
    | TUPack
    | TUOpen
    | TUApp
    | TUCon Nat Nat
    | TUNode Nat Nat
    | TUTyApp
    | TUBind
    | TUNom
    | TUCase
    | TUIntAdd IntWidth
    | TUCaseLit (List PrimLit)
    | TUCaseR
    | TUFam Nat
    | TUFix

-- | Embed 'U' into the generic single-sorted representation 'Tm1'.
toDescU :: U -> Tm1 UTag
toDescU (UVar x) = DVar FZ x
toDescU (UVisibility v) = DCon (TUVisibility v) []
toDescU (ULit l) = DCon (TULit l) []
toDescU (ULam b) = DCon TULam [AUnder (AOne (toDescU b))]
toDescU (UPack w x) = DCon TUPack [AOne (toDescU w), AOne (toDescU x)]
toDescU (UOpen p b) = DCon TUOpen [AOne (toDescU p), AUnder (AUnder (AOne (toDescU b)))]
toDescU (UIntAdd w f a) = DCon (TUIntAdd w) [AOne (toDescU f), AOne (toDescU a)]
toDescU (UApp f a) = DCon TUApp [AOne (toDescU f), AOne (toDescU a)]
toDescU (UCon d i as) = DCon (TUCon d i) [AMany (toDescUs as)]
toDescU (UNode t d as) = DCon (TUNode t d) [AMany (toDescUs as)]
toDescU (UTyApp f a) = DCon TUTyApp [AOne (toDescU f), AOne (toDescU a)]
toDescU (UBind b) = DCon TUBind [AUnder (AOne (toDescU b))]
toDescU (UNom a) = DCon TUNom [AOne (toDescU a)]
toDescU (UCase s alts) = DCon TUCase [AOne (toDescU s), AMany (toDescUs alts)]
toDescU (UCaseLit s keys alts def) = DCon (TUCaseLit keys) [AOne (toDescU s), AUnder (AMany (toDescUs alts)), AUnder (AOne (toDescU def))]
toDescU (UCaseR s alts) = DCon TUCaseR [AOne (toDescU s), AMany (toDescUs alts)]
toDescU (UFam f args) = DCon (TUFam f) [AMany (toDescUs args)]
toDescU (UFix b) = DCon TUFix [AUnder (AOne (toDescU b))]

toDescUs :: List U -> List (Tm1 UTag)
toDescUs [] = []
toDescUs (t : ts) = toDescU t : toDescUs ts

-- | Left inverse of 'toDescU' (returns @UVar Zero@ on ill-shaped 'Tm1' values).
fromDescU :: Tm1 UTag -> U
fromDescU (DVar FZ x) = UVar x
fromDescU (DCon (TUVisibility v) []) = UVisibility v
fromDescU (DCon (TULit l) []) = ULit l
fromDescU (DCon TULam [AUnder (AOne b)]) = ULam (fromDescU b)
fromDescU (DCon TUPack [AOne w, AOne x]) = UPack (fromDescU w) (fromDescU x)
fromDescU (DCon TUOpen [AOne p, AUnder (AUnder (AOne b))]) = UOpen (fromDescU p) (fromDescU b)
fromDescU (DCon (TUIntAdd w) [AOne f, AOne a]) = UIntAdd w (fromDescU f) (fromDescU a)
fromDescU (DCon TUApp [AOne f, AOne a]) = UApp (fromDescU f) (fromDescU a)
fromDescU (DCon (TUCon d i) [AMany as]) = UCon d i (fromDescUs as)
fromDescU (DCon (TUNode t d) [AMany as]) = UNode t d (fromDescUs as)
fromDescU (DCon TUTyApp [AOne f, AOne a]) = UTyApp (fromDescU f) (fromDescU a)
fromDescU (DCon TUBind [AUnder (AOne b)]) = UBind (fromDescU b)
fromDescU (DCon TUNom [AOne a]) = UNom (fromDescU a)
fromDescU (DCon TUCase [AOne s, AMany alts]) = UCase (fromDescU s) (fromDescUs alts)
fromDescU (DCon (TUCaseLit keys) [AOne s, AUnder (AMany alts), AUnder (AOne def)]) =
    UCaseLit (fromDescU s) keys (fromDescUs alts) (fromDescU def)
fromDescU (DCon TUCaseR [AOne s, AMany alts]) = UCaseR (fromDescU s) (fromDescUs alts)
fromDescU (DCon (TUFam f) [AMany args]) = UFam f (fromDescUs args)
fromDescU (DCon TUFix [AUnder (AOne b)]) = UFix (fromDescU b)
fromDescU _ = UVar Zero

fromDescUs :: List (Tm1 UTag) -> List U
fromDescUs [] = []
fromDescUs (t : ts) = fromDescU t : fromDescUs ts

fromToU :: foreach (t :: U) -> fromDescU (toDescU t) :~: t
fromToU (UVar _) = Refl
fromToU (UVisibility _) = Refl
fromToU (ULit _) = Refl
fromToU (ULam b) = case fromToU b of Refl -> Refl
fromToU (UPack w x) = case fromToU w of Refl -> case fromToU x of Refl -> Refl
fromToU (UOpen p b) = case fromToU p of Refl -> case fromToU b of Refl -> Refl
fromToU (UIntAdd _ f a) = case fromToU f of Refl -> case fromToU a of Refl -> Refl
fromToU (UApp f a) = case fromToU f of Refl -> case fromToU a of Refl -> Refl
fromToU (UCon _ _ as) = case fromToUs as of Refl -> Refl
fromToU (UNode _ _ as) = case fromToUs as of Refl -> Refl
fromToU (UTyApp f a) = case fromToU f of Refl -> case fromToU a of Refl -> Refl
fromToU (UBind b) = case fromToU b of Refl -> Refl
fromToU (UNom a) = case fromToU a of Refl -> Refl
fromToU (UCase s alts) = case fromToU s of Refl -> case fromToUs alts of Refl -> Refl
fromToU (UCaseLit s _ alts def) = case fromToU s of
    Refl -> case fromToUs alts of Refl -> case fromToU def of Refl -> Refl
fromToU (UCaseR s alts) = case fromToU s of Refl -> case fromToUs alts of Refl -> Refl
fromToU (UFam _ args) = case fromToUs args of Refl -> Refl
fromToU (UFix b) = case fromToU b of Refl -> Refl

fromToUs :: foreach (ts :: List U) -> fromDescUs (toDescUs ts) :~: ts
fromToUs [] = Refl
fromToUs (t : ts) = case fromToU t of Refl -> case fromToUs ts of Refl -> Refl

toDescUInj :: foreach (a :: U) (b :: U) -> toDescU a :~: toDescU b -> a :~: b
toDescUInj a b eq = case fromToU a of
    Refl -> case fromToU b of
        Refl -> case eq of Refl -> Refl

toShiftU :: foreach (c :: Nat) (t :: U) -> toDescU (shiftU c t) :~: shiftTm c (toDescU t)
toShiftU _ (UVar _) = Refl
toShiftU _ (UVisibility _) = Refl
toShiftU _ (ULit _) = Refl
toShiftU c (ULam b) = case toShiftU (Succ c) b of Refl -> Refl
toShiftU c (UPack w x) = case toShiftU c w of Refl -> case toShiftU c x of Refl -> Refl
toShiftU c (UOpen p b) = case toShiftU c p of Refl -> case toShiftU (Succ (Succ c)) b of Refl -> Refl
toShiftU c (UIntAdd _ f a) = case toShiftU c f of Refl -> case toShiftU c a of Refl -> Refl
toShiftU c (UApp f a) = case toShiftU c f of Refl -> case toShiftU c a of Refl -> Refl
toShiftU c (UCon _ _ as) = case toShiftUs c as of Refl -> Refl
toShiftU c (UNode _ _ as) = case toShiftUs c as of Refl -> Refl
toShiftU c (UTyApp f a) = case toShiftU c f of Refl -> case toShiftU c a of Refl -> Refl
toShiftU c (UBind b) = case toShiftU (Succ c) b of Refl -> Refl
toShiftU c (UNom a) = case toShiftU c a of Refl -> Refl
toShiftU c (UCase s alts) = case toShiftU c s of Refl -> case toShiftUs c alts of Refl -> Refl
toShiftU c (UCaseLit s _ alts def) = case toShiftU c s of
    Refl -> case toShiftUs (Succ c) alts of Refl -> case toShiftU (Succ c) def of Refl -> Refl
toShiftU c (UCaseR s alts) = case toShiftU c s of Refl -> case toShiftUs c alts of Refl -> Refl
toShiftU c (UFam _ args) = case toShiftUs c args of Refl -> Refl
toShiftU c (UFix b) = case toShiftU (Succ c) b of Refl -> Refl

toShiftUs :: foreach (c :: Nat) (ts :: List U) -> toDescUs (shiftUs c ts) :~: shiftTms c (toDescUs ts)
toShiftUs _ [] = Refl
toShiftUs c (t : ts) = case toShiftU c t of Refl -> case toShiftUs c ts of Refl -> Refl

toSubstVarU :: foreach (s :: U) (m :: Maybe Nat) -> toDescU (substVarU s m) :~: substVar FZ (singleRepl (toDescU s)) m
toSubstVarU _ Nothing = Refl
toSubstVarU _ (Just _) = Refl

toSubstU :: foreach (c :: Nat) (s :: U) (t :: U) -> toDescU (substU c s t) :~: substTm c (singleRepl (toDescU s)) (toDescU t)
toSubstU c s (UVar x) = toSubstVarU s (thick c x)
toSubstU _ _ (UVisibility _) = Refl
toSubstU _ _ (ULit _) = Refl
toSubstU c s (ULam b) = case toShiftU Zero s of
    Refl -> case toSubstU (Succ c) (shiftU Zero s) b of Refl -> Refl
toSubstU c s (UPack w x) = case toSubstU c s w of Refl -> case toSubstU c s x of Refl -> Refl
toSubstU c s (UOpen p b) = case toSubstU c s p of
    Refl -> case toShiftU Zero s of
        Refl -> case toShiftU Zero (shiftU Zero s) of
            Refl -> case toSubstU (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) b of Refl -> Refl
toSubstU c s (UIntAdd _ f a) = case toSubstU c s f of Refl -> case toSubstU c s a of Refl -> Refl
toSubstU c s (UApp f a) = case toSubstU c s f of Refl -> case toSubstU c s a of Refl -> Refl
toSubstU c s (UCon _ _ as) = case toSubstUs c s as of Refl -> Refl
toSubstU c s (UNode _ _ as) = case toSubstUs c s as of Refl -> Refl
toSubstU c s (UTyApp f a) = case toSubstU c s f of Refl -> case toSubstU c s a of Refl -> Refl
toSubstU c s (UBind b) = case toShiftU Zero s of
    Refl -> case toSubstU (Succ c) (shiftU Zero s) b of Refl -> Refl
toSubstU c s (UNom a) = case toSubstU c s a of Refl -> Refl
toSubstU c s (UCase scr alts) = case toSubstU c s scr of Refl -> case toSubstUs c s alts of Refl -> Refl
toSubstU c s (UCaseLit scr _ alts def) = case toSubstU c s scr of
    Refl -> case toShiftU Zero s of
        Refl -> case toSubstUs (Succ c) (shiftU Zero s) alts of
            Refl -> case toSubstU (Succ c) (shiftU Zero s) def of Refl -> Refl
toSubstU c s (UCaseR scr alts) = case toSubstU c s scr of Refl -> case toSubstUs c s alts of Refl -> Refl
toSubstU c s (UFam _ args) = case toSubstUs c s args of Refl -> Refl
toSubstU c s (UFix b) = case toShiftU Zero s of
    Refl -> case toSubstU (Succ c) (shiftU Zero s) b of Refl -> Refl

toSubstUs :: foreach (c :: Nat) (s :: U) (ts :: List U) -> toDescUs (substUs c s ts) :~: substTms c (singleRepl (toDescU s)) (toDescUs ts)
toSubstUs _ _ [] = Refl
toSubstUs c s (t : ts) = case toSubstU c s t of Refl -> case toSubstUs c s ts of Refl -> Refl

type UBullet1 =
    'DCon
        ('TUNode ('Succ ('Succ 'Zero)) 'Zero)
        [ 'AMany
            [ 'DCon 'TUNom ['AOne ('DCon ('TUCon 'Zero ('Succ 'Zero)) ['AMany []])]
            , 'DCon ('TUNode ('Succ ('Succ ('Succ ('Succ ('Succ ('Succ 'Zero)))))) 'Zero) ['AMany []]
            , 'DCon
                'TUBind
                [ 'AUnder
                    ( 'AOne
                        ( 'DCon
                            ('TUNode ('Succ 'Zero) 'Zero)
                            [ 'AMany
                                [ 'DCon ('TUVisibility 'VisibleClass) []
                                , 'DCon 'TUNom ['AOne ('DCon ('TUCon 'Zero ('Succ 'Zero)) ['AMany []])]
                                , 'DCon 'TUNom ['AOne ('DCon ('TUNode ('Succ ('Succ ('Succ 'Zero))) 'Zero) ['AMany []])]
                                , 'DVar 'FZ 'Zero
                                , 'DCon 'TUBind ['AUnder ('AOne ('DVar 'FZ ('Succ 'Zero)))]
                                ]
                            ]
                        )
                    )
                ]
            ]
        ]

toNthU :: foreach (us :: List U) (i :: Nat) -> toDescU (nthU us i) :~: nthTm1 UBullet1 (toDescUs us) i
toNthU [] _ = Refl
toNthU (_ : _) Zero = Refl
toNthU (_ : us) (Succ i) = toNthU us i

toSubstParamsU :: foreach (us :: List U) (t :: U) -> toDescU (substParamsU us t) :~: substParams1With UBullet1 (toDescUs us) (toDescU t)
toSubstParamsU us (UVar x) = toNthU us x
toSubstParamsU _ (UVisibility _) = Refl
toSubstParamsU _ (ULit _) = Refl
toSubstParamsU us (ULam b) = case toShiftUs Zero us of
    Refl -> case toSubstParamsU (UVar Zero : shiftUs Zero us) b of Refl -> Refl
toSubstParamsU us (UPack w x) = case toSubstParamsU us w of Refl -> case toSubstParamsU us x of Refl -> Refl
toSubstParamsU us (UOpen p b) = case toSubstParamsU us p of
    Refl -> case toShiftUs Zero us of
        Refl -> case toShiftUs Zero (UVar Zero : shiftUs Zero us) of
            Refl -> case toSubstParamsU (UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero us)) b of Refl -> Refl
toSubstParamsU us (UIntAdd _ f a) = case toSubstParamsU us f of Refl -> case toSubstParamsU us a of Refl -> Refl
toSubstParamsU us (UApp f a) = case toSubstParamsU us f of Refl -> case toSubstParamsU us a of Refl -> Refl
toSubstParamsU us (UCon _ _ as) = case toSubstParamsUs us as of Refl -> Refl
toSubstParamsU us (UNode _ _ as) = case toSubstParamsUs us as of Refl -> Refl
toSubstParamsU us (UTyApp f a) = case toSubstParamsU us f of Refl -> case toSubstParamsU us a of Refl -> Refl
toSubstParamsU us (UBind b) = case toShiftUs Zero us of
    Refl -> case toSubstParamsU (UVar Zero : shiftUs Zero us) b of Refl -> Refl
toSubstParamsU us (UNom a) = case toSubstParamsU us a of Refl -> Refl
toSubstParamsU us (UCase s alts) = case toSubstParamsU us s of Refl -> case toSubstParamsUs us alts of Refl -> Refl
toSubstParamsU us (UCaseLit s _ alts def) = case toSubstParamsU us s of
    Refl -> case toShiftUs Zero us of
        Refl -> case toSubstParamsUs (UVar Zero : shiftUs Zero us) alts of
            Refl -> case toSubstParamsU (UVar Zero : shiftUs Zero us) def of Refl -> Refl
toSubstParamsU us (UCaseR s alts) = case toSubstParamsU us s of Refl -> case toSubstParamsUs us alts of Refl -> Refl
toSubstParamsU us (UFam _ args) = case toSubstParamsUs us args of Refl -> Refl
toSubstParamsU us (UFix b) = case toShiftUs Zero us of
    Refl -> case toSubstParamsU (UVar Zero : shiftUs Zero us) b of Refl -> Refl

toSubstParamsUs :: foreach (us :: List U) (ts :: List U) -> toDescUs (substParamsUs us ts) :~: substParamsList1With UBullet1 (toDescUs us) (toDescUs ts)
toSubstParamsUs _ [] = Refl
toSubstParamsUs us (t : ts) = case toSubstParamsU us t of Refl -> case toSubstParamsUs us ts of Refl -> Refl

-- ---------------------------------------------------------------------------
-- Transported commutation laws (proved generically in Data.Syntax.DeBruijn.Dependent)
-- ---------------------------------------------------------------------------

-- | A shift moves into parameter substitution on erased terms.
shiftParamsU :: foreach (c :: Nat) (us :: List U) (u :: U) -> shiftU c (substParamsU us u) :~: substParamsU (shiftUs c us) u
shiftParamsU c us u =
    toDescUInj (shiftU c (substParamsU us u)) (substParamsU (shiftUs c us) u) $
        case toShiftU c (substParamsU us u) of
            Refl -> case toSubstParamsU us u of
                Refl -> case toSubstParamsU (shiftUs c us) u of
                    Refl -> case toShiftUs c us of
                        Refl -> shiftParams1With @UBullet1 (\_ -> Refl) c (toDescUs us) (toDescU u)

-- | 'shiftParamsU' on each term of a list.
shiftParamsUs :: foreach (c :: Nat) (us :: List U) (as :: List U) -> shiftUs c (substParamsUs us as) :~: substParamsUs (shiftUs c us) as
shiftParamsUs _ _ [] = Refl
shiftParamsUs c us (a : as) = case shiftParamsU c us a of
    Refl -> case shiftParamsUs c us as of Refl -> Refl

-- | A substitution moves into parameter substitution on erased terms.
substSubstParamsU :: foreach (c :: Nat) (s :: U) (us :: List U) (u :: U) -> substU c s (substParamsU us u) :~: substParamsU (substUs c s us) u
substSubstParamsU c s us u =
    toDescUInj (substU c s (substParamsU us u)) (substParamsU (substUs c s us) u) $
        case toSubstU c s (substParamsU us u) of
            Refl -> case toSubstParamsU us u of
                Refl -> case toSubstParamsU (substUs c s us) u of
                    Refl -> case toSubstUs c s us of
                        Refl -> substSubstParams1With @UBullet1 (\_ _ -> Refl) c (singleRepl (toDescU s)) (toDescUs us) (toDescU u)

-- | 'substSubstParamsU' on each term of a list.
substSubstParamsUs :: foreach (c :: Nat) (s :: U) (us :: List U) (as :: List U) -> substUs c s (substParamsUs us as) :~: substParamsUs (substUs c s us) as
substSubstParamsUs _ _ _ [] = Refl
substSubstParamsUs c s us (a : as) = case substSubstParamsU c s us a of
    Refl -> case substSubstParamsUs c s us as of Refl -> Refl

-- | A substitution at a fresh variable cancels a shift.
substShiftU :: foreach (c :: Nat) (s :: U) (t :: U) -> substU c s (shiftU c t) :~: t
substShiftU c s t =
    toDescUInj (substU c s (shiftU c t)) t $
        case toSubstU c s (shiftU c t) of
            Refl -> case toShiftU c t of
                Refl -> substShiftTm c (singleRepl (toDescU s)) (toDescU t)

-- | 'substShiftU' on each term of a list.
substShiftUs :: foreach (c :: Nat) (s :: U) (t :: List U) -> substUs c s (shiftUs c t) :~: t
substShiftUs _ _ [] = Refl
substShiftUs c s (x : xs) = case substShiftU c s x of
    Refl -> case substShiftUs c s xs of Refl -> Refl

-- | Two shifts commute: for @i <= c@.
shiftShiftU ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: U) ->
    shiftU (Succ c) (shiftU i t) :~: shiftU i (shiftU c t)
shiftShiftU le (UVar x) = case shiftVarShiftVarE le x of Refl -> Refl
shiftShiftU _ (UVisibility _) = Refl
shiftShiftU _ (ULit _) = Refl
shiftShiftU le (ULam x) = case shiftShiftU (LESucc le) x of Refl -> Refl
shiftShiftU le (UPack w x) = case shiftShiftU le w of Refl -> case shiftShiftU le x of Refl -> Refl
shiftShiftU le (UOpen p x) = case shiftShiftU le p of Refl -> case shiftShiftU (LESucc (LESucc le)) x of Refl -> Refl
shiftShiftU le (UIntAdd _ f x) = case shiftShiftU le f of Refl -> case shiftShiftU le x of Refl -> Refl
shiftShiftU le (UApp f x) = case shiftShiftU le f of Refl -> case shiftShiftU le x of Refl -> Refl
shiftShiftU le (UCon _ _ as) = case shiftShiftUs le as of Refl -> Refl
shiftShiftU le (UNode _ _ as) = case shiftShiftUs le as of Refl -> Refl
shiftShiftU le (UTyApp f x) = case shiftShiftU le f of Refl -> case shiftShiftU le x of Refl -> Refl
shiftShiftU le (UBind x) = case shiftShiftU (LESucc le) x of Refl -> Refl
shiftShiftU le (UNom x) = case shiftShiftU le x of Refl -> Refl
shiftShiftU le (UCase s alts) = case shiftShiftU le s of Refl -> case shiftShiftUs le alts of Refl -> Refl
shiftShiftU le (UCaseLit s _ alts def) = case shiftShiftU le s of
    Refl -> case shiftShiftUs (LESucc le) alts of Refl -> case shiftShiftU (LESucc le) def of Refl -> Refl
shiftShiftU le (UCaseR s alts) = case shiftShiftU le s of Refl -> case shiftShiftUs le alts of Refl -> Refl
shiftShiftU le (UFam _ args) = case shiftShiftUs le args of Refl -> Refl
shiftShiftU le (UFix x) = case shiftShiftU (LESucc le) x of Refl -> Refl

-- | 'shiftShiftU' on each term of a list.
shiftShiftUs ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: List U) ->
    shiftUs (Succ c) (shiftUs i t) :~: shiftUs i (shiftUs c t)
shiftShiftUs _ [] = Refl
shiftShiftUs le (x : xs) = case shiftShiftU le x of
    Refl -> case shiftShiftUs le xs of Refl -> Refl

-- | A shift commutes with a substitution above it: for @i <= c@.
shiftSubstU ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: U) (t :: U) ->
    substU (Succ c) (shiftU i s) (shiftU i t) :~: shiftU i (substU c s t)
shiftSubstU i c le s t =
    toDescUInj (substU (Succ c) (shiftU i s) (shiftU i t)) (shiftU i (substU c s t)) $
        case toSubstU (Succ c) (shiftU i s) (shiftU i t) of
            Refl -> case toShiftU i s of
                Refl -> case toShiftU i t of
                    Refl -> case toShiftU i (substU c s t) of
                        Refl -> case toSubstU c s t of
                            Refl -> sym (shiftSubstTm i c le (singleRepl (toDescU s)) (toDescU t))

-- | 'shiftSubstU' on each term of a list.
shiftSubstUs ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: U) (t :: List U) ->
    substUs (Succ c) (shiftU i s) (shiftUs i t) :~: shiftUs i (substUs c s t)
shiftSubstUs _ _ _ _ [] = Refl
shiftSubstUs i c le s (x : xs) = case shiftSubstU i c le s x of
    Refl -> case shiftSubstUs i c le s xs of Refl -> Refl

-- | A shift above a substitution moves into it: for @j <= c@.
shiftInstU ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: U) (b :: U) ->
    shiftU c (substU j t b) :~: substU j (shiftU c t) (shiftU (Succ c) b)
shiftInstU j c le t b =
    toDescUInj (shiftU c (substU j t b)) (substU j (shiftU c t) (shiftU (Succ c) b)) $
        case toShiftU c (substU j t b) of
            Refl -> case toSubstU j t b of
                Refl -> case toSubstU j (shiftU c t) (shiftU (Succ c) b) of
                    Refl -> case toShiftU c t of
                        Refl -> case toShiftU (Succ c) b of
                            Refl -> shiftInstTm j c le (singleRepl (toDescU t)) (toDescU b)

-- | 'shiftInstU' on each term of a list.
shiftInstUs ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: U) (b :: List U) ->
    shiftUs c (substUs j t b) :~: substUs j (shiftU c t) (shiftUs (Succ c) b)
shiftInstUs _ _ _ _ [] = Refl
shiftInstUs j c le t (x : xs) = case shiftInstU j c le t x of
    Refl -> case shiftInstUs j c le t xs of Refl -> Refl

-- | Two substitutions commute: for @j <= c@.
substSubstU ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: U) (t :: U) (b :: U) ->
    substU c s (substU j t b) :~: substU j (substU c s t) (substU (Succ c) (shiftU j s) b)
substSubstU j c le s t b =
    toDescUInj (substU c s (substU j t b)) (substU j (substU c s t) (substU (Succ c) (shiftU j s) b)) $
        case toSubstU c s (substU j t b) of
            Refl -> case toSubstU j t b of
                Refl -> case toSubstU j (substU c s t) (substU (Succ c) (shiftU j s) b) of
                    Refl -> case toSubstU c s t of
                        Refl -> case toSubstU (Succ c) (shiftU j s) b of
                            Refl -> case toShiftU j s of
                                Refl -> substSubstTm j c le (singleRepl (toDescU t)) (singleRepl (toDescU s)) (toDescU b)

-- | 'substSubstU' on each term of a list.
substSubstUs ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: U) (t :: U) (b :: List U) ->
    substUs c s (substUs j t b) :~: substUs j (substU c s t) (substUs (Succ c) (shiftU j s) b)
substSubstUs _ _ _ _ _ [] = Refl
substSubstUs j c le s t (x : xs) = case substSubstU j c le s t x of
    Refl -> case substSubstUs j c le s t xs of Refl -> Refl
