{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

module DHCore.Dep.Check.DeclarationOrder (
    DeclarationRequest (..),
    Resolver (..),
    Permit,
    bootstrap,
    familyPermit,
    representationPermit,
) where

import Control.Monad.Chain.Dependent ((>>=?))
import DHCore.Dep.Eq (eqKind, eqTy)
import DHCore.Dep.Family.Equation (FamilyRule (..))
import DHCore.Dep.LocalContext (WfCtx)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..), eqNat)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Store only checked kinding judgments. A request can reuse a previous result.
data FactStore (sig :: Sig) where
    NoFacts :: FactStore sig
    AddFact :: foreach (g :: List Entry) (t :: Ty) -> HasKind sig g t KType -> FactStore sig -> FactStore sig

-- | Request a kinding derivation at its exact local context.
data DeclarationRequest = Instance (List Entry) Ty

-- | Compare contexts including binder roles and stored endpoints.
equalEntry :: foreach (a :: Entry) (b :: Entry) -> Maybe (a :~: b)
equalEntry (EType k) (EType l) = eqKind k l >>=? \Refl -> Just Refl
equalEntry (ETerm a) (ETerm b) = eqTy a b >>=? \Refl -> Just Refl
equalEntry (ERet a) (ERet b) = eqTy a b >>=? \Refl -> Just Refl
equalEntry (ETypeR a) (ETypeR b) = eqTy a b >>=? \Refl -> Just Refl
equalEntry (ECoer a b) (ECoer x y) = eqTy a x >>=? \Refl -> eqTy b y >>=? \Refl -> Just Refl
equalEntry (ECoerR a b) (ECoerR x y) = eqTy a x >>=? \Refl -> eqTy b y >>=? \Refl -> Just Refl
equalEntry (ESizeOrd a) (ESizeOrd b) = eqTy a b >>=? \Refl -> Just Refl
equalEntry (ESizeSub a b) (ESizeSub x y) = eqTy a x >>=? \Refl -> eqTy b y >>=? \Refl -> Just Refl
equalEntry _ _ = Nothing

equalContext :: foreach (g :: List Entry) (h :: List Entry) -> Maybe (g :~: h)
equalContext [] [] = Just Refl
equalContext (a : g) (b : h) = equalEntry a b >>=? \Refl -> equalContext g h >>=? \Refl -> Just Refl
equalContext _ _ = Nothing

factAt :: FactStore sig -> foreach (g :: List Entry) (t :: Ty) -> Maybe (HasKind sig g t KType)
factAt NoFacts _ _ = Nothing
factAt (AddFact h a hk facts) g t = case equalContext g h of
    Just Refl -> case eqTy t a of
        Just Refl -> Just hk
        Nothing -> factAt facts g t
    Nothing -> factAt facts g t

{- Note [Declaration validation order]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A generic family equation or newtype representation can require a kind
proof for a more specific instance of the same declaration. For example,
a nominal application projection checks the argument at a variable head.
A constructor head discharges the same projection directly.

A permission identifies the declaration and the positions of its rigid
argument heads. Independent premises use the same initial permissions.
A branch never repeats a permission. Store visited permissions and
derive the number of possible states from the source arities. An n-place
declaration has two choices for each of n positions. Repeated composition
encodes those choices without building a table of all masks.

Different types with the same argument-head positions share a permission.
An ordered list of checked instance requests can authorize such a use.
-}

data DeclarationSite = FamilySite Nat Nat | NewtypeSite Nat
data Permit = Permit DeclarationSite (List Bool)

sameMask :: List Bool -> List Bool -> Bool
sameMask [] [] = True
sameMask (False : a) (False : b) = sameMask a b
sameMask (True : a) (True : b) = sameMask a b
sameMask _ _ = False

sameSite :: DeclarationSite -> DeclarationSite -> Bool
sameSite (FamilySite f i) (FamilySite g j) = case eqNat f g of
    False -> False
    True -> eqNat i j
sameSite (NewtypeSite f) (NewtypeSite g) = eqNat f g
sameSite _ _ = False

-- | Stop a branch when the same authenticated declaration and head positions recur.
seenPermit :: Permit -> List Permit -> Bool
seenPermit _ [] = False
seenPermit p@(Permit site mask) (Permit site' mask' : ps) = case sameSite site site' of
    False -> seenPermit p ps
    True -> case sameMask mask mask' of
        True -> True
        False -> seenPermit p ps

headPositions :: List Ty -> List Bool
headPositions [] = []
headPositions (t : ts) = case tConSpine t of
    IsConSpine _ _ -> True : headPositions ts
    _ -> False : headPositions ts

-- | A declaration checker calls this service only after checking the coercion.
data Resolver (sig :: Sig) where
    Resolver :: (Permit -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (t :: Ty) (k :: Kind) -> Maybe (HasKind sig g t k)) -> Resolver sig

-- | Keep the previously used permissions in the scope of one derivation branch.
data Layer (sig :: Sig) = Layer (List Permit -> Resolver sig)

type CheckMember sig = Resolver sig -> foreach (g :: List Entry) -> WfCtx sig g -> foreach (t :: Ty) (k :: Kind) -> Maybe (HasKind sig g t k)

-- | Use an independent, previously established derivation before entering a declaration.
known :: FactStore sig -> foreach (g :: List Entry) (t :: Ty) (k :: Kind) -> Maybe (HasKind sig g t k)
known facts g t KType = factAt facts g t
known _ _ _ _ = Nothing

-- | Compose one permission layer for each possible mask of this telescope.
maskLayers :: forall a b. List a -> (b -> b) -> b -> b
maskLayers [] step lower = step lower
maskLayers (_ : args) step lower = maskLayers args (\next -> step (step next)) lower

-- | Add every declared family rule separately.
ruleLayers :: List FamilyRule -> (b -> b) -> b -> b
ruleLayers [] _ lower = lower
ruleLayers (MkFamilyRule _ ps _ : rs) step lower =
    maskLayers ps step (ruleLayers rs step lower)

-- | A source declaration determines the exact finite space of possible permissions.
declarationLayers :: Sig -> (b -> b) -> b -> b
declarationLayers [] _ lower = lower
declarationLayers (MkDecl _ _ : sig) step lower = declarationLayers sig step lower
declarationLayers (MkCoDecl _ _ : sig) step lower = declarationLayers sig step lower
declarationLayers (MkNewDecl ks _ : sig) step lower =
    maskLayers ks step (declarationLayers sig step lower)
declarationLayers (MkFamilyDecl _ _ rs : sig) step lower =
    ruleLayers rs step (declarationLayers sig step lower)

-- | Inspect the preceding layer only when its permission is actually requested.
extend :: FactStore sig -> CheckMember sig -> Layer sig -> Layer sig
extend facts check predecessor =
    Layer
        ( \spent ->
            Resolver
                ( \request g wg t k ->
                    case known facts g t k of
                        Just h -> Just h
                        Nothing -> case seenPermit request spent of
                            True -> Nothing
                            False -> case predecessor of
                                Layer smaller -> check (smaller (request : spent)) g wg t k
                )
        )

type CheckHint sig = Resolver sig -> foreach (g :: List Entry) (t :: Ty) -> Maybe (HasKind sig g t KType)

-- | Validate optional instance hints in order and construct the default resolver.
bootstrap :: foreach (sig :: Sig) -> List DeclarationRequest -> CheckMember sig -> CheckHint sig -> Maybe (Resolver sig)
bootstrap sig hints check hint = collect sig NoFacts hints check hint

collect :: foreach (sig :: Sig) -> FactStore sig -> List DeclarationRequest -> CheckMember sig -> CheckHint sig -> Maybe (Resolver sig)
collect sig facts hints check hint = case declarationLayers sig (extend facts check) empty of
    Layer current -> case hints of
        [] -> Just (current [])
        Instance g t : rest ->
            hint (current []) g t >>=? \hk ->
                collect sig (AddFact g t hk facts) rest check hint
  where
    empty = Layer (\_ -> Resolver (\_ g _ t k -> known facts g t k))

-- | Identify the source family rule and the rigid positions of its substituted pattern arguments.
familyPermit :: Nat -> Nat -> List Ty -> Permit
familyPermit f i actual = Permit (FamilySite f i) (headPositions actual)

-- | Identify the source newtype and the rigid positions of its actual type arguments.
representationPermit :: Nat -> List Ty -> Permit
representationPermit n args = Permit (NewtypeSite n) (headPositions args)
