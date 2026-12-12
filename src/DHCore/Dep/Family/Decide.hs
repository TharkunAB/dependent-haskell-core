{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Compute captures and rigid mismatches, and connect the results to their evidence.
module DHCore.Dep.Family.Decide (
    capturesUs (..),
    excludesUs (..),
    MatchAnswer (..),
    MissAnswer (..),
    matchingUs,
    excludingUs,
    reflectsMatches,
    reflectsMisses,
    matchExcludesNone,
) where

import DHCore.Dep.Family.Match
import DHCore.Dep.Family.Pattern
import DHCore.Dep.Sig (Is (..))
import DHCore.Dep.Untyped
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), eqNat (..))
import Data.Nat.Dependent.Properties (eqNatRefl)
import Data.Nat.Order.Dependent (Neq (..), invLTSucc, ltSucc, ltZeroSucc)
import Data.Type.Equality.Dependent (Inspect (..), inspect, (:~:) (Refl))
import GHC.List (List)

-- | Return the environment exactly when each argument matches its pattern.
capturesUs :: List FamilyPat -> List U -> List U -> Maybe (List U)
capturesUs [] [] suf = Just suf
capturesUs (p : ps) (u : us) suf = continueMatch ps us (capturesU p u suf)
capturesUs [] (_ : _) _ = Nothing
capturesUs (_ : _) [] _ = Nothing

-- | Match the remaining arguments after the current pattern succeeds.
continueMatch :: List FamilyPat -> List U -> Maybe (List U) -> Maybe (List U)
continueMatch _ _ Nothing = Nothing
continueMatch ps us (Just mid) = capturesUs ps us mid

-- | A visible promoted head uses the declaration namespace of 'UCon'.
data PromotedHead = NoPromotedHead | IsPromotedHead Nat Nat (List U)

promotedHead :: U -> PromotedHead
promotedHead (UCon (Succ d) i args) = IsPromotedHead d i args
promotedHead _ = NoPromotedHead

type PromotedHeadOf :: U -> PromotedHead -> Type
data PromotedHeadOf u head where
    UnknownPromotion :: PromotedHeadOf u NoPromotedHead
    KnownPromotion :: PromotedHeadOf (UCon (Succ d) i args) (IsPromotedHead d i args)

-- | A known head exposes the exact erased term and its field vector.
promotedHeadOf :: foreach (u :: U) -> PromotedHeadOf u (promotedHead u)
promotedHeadOf (UCon (Succ _) _ _) = KnownPromotion
promotedHeadOf (UCon Zero _ _) = UnknownPromotion
promotedHeadOf (UVar _) = UnknownPromotion
promotedHeadOf (UVisibility _) = UnknownPromotion
promotedHeadOf (ULit _) = UnknownPromotion
promotedHeadOf (ULam _) = UnknownPromotion
promotedHeadOf (UPack _ _) = UnknownPromotion
promotedHeadOf (UOpen _ _) = UnknownPromotion
promotedHeadOf (UApp _ _) = UnknownPromotion
promotedHeadOf (UNode _ _ _) = UnknownPromotion
promotedHeadOf (UTyApp _ _) = UnknownPromotion
promotedHeadOf (UBind _) = UnknownPromotion
promotedHeadOf (UNom _) = UnknownPromotion
promotedHeadOf (UCase _ _) = UnknownPromotion
promotedHeadOf (UCaseLit _ _ _ _) = UnknownPromotion
promotedHeadOf (UCaseR _ _) = UnknownPromotion
promotedHeadOf (UIntAdd _ _ _) = UnknownPromotion
promotedHeadOf (UFam _ _) = UnknownPromotion
promotedHeadOf (UFix _) = UnknownPromotion

capturesU :: FamilyPat -> U -> List U -> Maybe (List U)
capturesU Capture u suf = Just (u : suf)
capturesU (Constructor d ps) u suf = spineMatch d ps suf (uConSpine u)
capturesU (Promoted d i ps) u suf = promotedMatch d i ps suf (promotedHead u)

promotedMatch :: Nat -> Nat -> List FamilyPat -> List U -> PromotedHead -> Maybe (List U)
promotedMatch _ _ _ _ NoPromotedHead = Nothing
promotedMatch d i ps suf (IsPromotedHead e j args) =
    whenSame (eqNat d e) (whenSame (eqNat i j) (capturesUs ps args suf))

spineMatch :: Nat -> List FamilyPat -> List U -> UConSpine -> Maybe (List U)
spineMatch _ _ _ NoUConSpine = Nothing
spineMatch d ps suf (IsUConSpine e args) = whenSame (eqNat d e) (capturesUs ps args suf)

whenSame :: Bool -> Maybe (List U) -> Maybe (List U)
whenSame False _ = Nothing
whenSame True m = m

-- | An observed disagreement at any generative constructor rules out a branch.
excludesUs :: List FamilyPat -> List U -> Bool
excludesUs (p : ps) (u : us) = eitherMiss (excludesU p u) (excludesUs ps us)
excludesUs [] _ = False
excludesUs (_ : _) [] = False

eitherMiss :: Bool -> Bool -> Bool
eitherMiss True _ = True
eitherMiss False b = b

excludesU :: FamilyPat -> U -> Bool
excludesU Capture _ = False
excludesU (Constructor d ps) u = spineMiss d ps (uConSpine u)
excludesU (Promoted d i ps) u = promotedMiss d i ps (promotedHead u)

promotedMiss :: Nat -> Nat -> List FamilyPat -> PromotedHead -> Bool
promotedMiss _ _ _ NoPromotedHead = False
promotedMiss d i ps (IsPromotedHead e j args) =
    atHead (eqNat d e) (atHead (eqNat i j) (excludesUs ps args))

spineMiss :: Nat -> List FamilyPat -> UConSpine -> Bool
spineMiss _ _ NoUConSpine = False
spineMiss d ps (IsUConSpine e args) = atHead (eqNat d e) (excludesUs ps args)

atHead :: Bool -> Bool -> Bool
atHead True sub = sub
atHead False _ = True

-- | A computed capture vector together with a proof of its match.
type MatchAnswer :: (List U -> Type) -> Maybe (List U) -> Type
data MatchAnswer proof xs where
    NoCapture :: MatchAnswer proof Nothing
    HasCapture :: Is env -> proof env -> MatchAnswer proof (Just env)

-- | A positive disagreement result supplies the path to the rigid heads.
type MissAnswer :: Type -> Bool -> Type
data MissAnswer proof flag where
    NoClash :: MissAnswer proof False
    HasClash :: proof -> MissAnswer proof True

data Heads (d :: Nat) (e :: Nat) (b :: Bool) where
    SameHead :: Heads d d True
    OtherHead :: Neq d e -> Heads d e False

heads :: foreach (d :: Nat) (e :: Nat) -> Heads d e (eqNat d e)
heads Zero Zero = SameHead
heads Zero (Succ _) = OtherHead (NeqLt ltZeroSucc)
heads (Succ _) Zero = OtherHead (NeqGt ltZeroSucc)
heads (Succ d) (Succ e) = case heads d e of
    SameHead -> SameHead
    OtherHead (NeqLt p) -> OtherHead (NeqLt (ltSucc p))
    OtherHead (NeqGt p) -> OtherHead (NeqGt (ltSucc p))

matchingU :: foreach (p :: FamilyPat) (u :: U) (suf :: List U) -> MatchAnswer (MatchU p u suf) (capturesU p u suf)
matchingU Capture u suf = HasCapture (Is (u : suf)) MatchCapture
matchingU (Constructor d ps) u suf = case inspect uConSpine u of
    Reveal NoUConSpine Refl -> NoCapture
    Reveal (IsUConSpine e args) Refl -> case heads d e of
        OtherHead _ -> NoCapture
        SameHead -> case matchingUs ps args suf of
            NoCapture -> NoCapture
            HasCapture env m -> HasCapture env (MatchCon (Is args) Refl m)
matchingU (Promoted d i ps) u suf = case promotedHeadOf u of
    UnknownPromotion -> NoCapture
    KnownPromotion -> case u of
        UCon (Succ e) j args -> case heads d e of
            OtherHead _ -> NoCapture
            SameHead -> case heads i j of
                OtherHead _ -> NoCapture
                SameHead -> case matchingUs ps args suf of
                    NoCapture -> NoCapture
                    HasCapture env m -> HasCapture env (MatchPromoted m)

matchingUs :: foreach (ps :: List FamilyPat) (us :: List U) (suf :: List U) -> MatchAnswer (MatchesU ps us suf) (capturesUs ps us suf)
matchingUs [] [] suf = HasCapture (Is suf) MatchNil
matchingUs [] (_ : _) _ = NoCapture
matchingUs (_ : _) [] _ = NoCapture
matchingUs (p : ps) (u : us) suf = case matchingU p u suf of
    NoCapture -> NoCapture
    HasCapture (Is mid) m -> case matchingUs ps us mid of
        NoCapture -> NoCapture
        HasCapture env rest -> HasCapture env (MatchCons (Is mid) m rest)

excludingU :: foreach (p :: FamilyPat) (u :: U) -> MissAnswer (MissU p u) (excludesU p u)
excludingU Capture _ = NoClash
excludingU (Constructor d ps) u = case inspect uConSpine u of
    Reveal NoUConSpine Refl -> NoClash
    Reveal (IsUConSpine e args) Refl -> case heads d e of
        OtherHead neq -> HasClash (MissHead (Is args) Refl neq)
        SameHead -> case excludingUs ps args of
            NoClash -> NoClash
            HasClash m -> HasClash (MissBelow (Is args) Refl m)
excludingU (Promoted d i ps) u = case promotedHeadOf u of
    UnknownPromotion -> NoClash
    KnownPromotion -> case u of
        UCon (Succ e) j args -> case heads d e of
            OtherHead neq -> HasClash (MissPromotedDecl neq)
            SameHead -> case heads i j of
                OtherHead neq -> HasClash (MissPromotedTag neq)
                SameHead -> case excludingUs ps args of
                    NoClash -> NoClash
                    HasClash m -> HasClash (MissPromotedBelow m)

excludingUs :: foreach (ps :: List FamilyPat) (us :: List U) -> MissAnswer (MissesU ps us) (excludesUs ps us)
excludingUs [] _ = NoClash
excludingUs (_ : _) [] = NoClash
excludingUs (p : ps) (u : us) = case excludingU p u of
    HasClash m -> HasClash (MissHere m)
    NoClash -> case excludingUs ps us of
        HasClash m -> HasClash (MissThere m)
        NoClash -> NoClash

reflectsMatch :: foreach (p :: FamilyPat) (u :: U) (suf :: List U) -> MatchU p u suf env -> capturesU p u suf :~: Just env
reflectsMatch Capture _ _ MatchCapture = Refl
reflectsMatch (Constructor d ps) _ suf (MatchCon (Is args) Refl m) = case eqNatRefl d of
    Refl -> reflectsMatches ps args suf m
reflectsMatch (Promoted d i ps) (UCon (Succ _) _ args) suf (MatchPromoted m) = case eqNatRefl d of
    Refl -> case eqNatRefl i of
        Refl -> reflectsMatches ps args suf m

-- | Every matching derivation returns the same ordered environment.
reflectsMatches :: foreach (ps :: List FamilyPat) (us :: List U) (suf :: List U) -> MatchesU ps us suf env -> capturesUs ps us suf :~: Just env
reflectsMatches [] [] _ MatchNil = Refl
reflectsMatches (p : ps) (u : us) suf (MatchCons (Is mid) m ms) = case reflectsMatch p u suf m of
    Refl -> reflectsMatches ps us mid ms

different :: foreach (d :: Nat) (e :: Nat) -> Neq d e -> eqNat d e :~: False
different Zero (Succ _) _ = Refl
different (Succ _) Zero _ = Refl
different Zero Zero (NeqLt p) = case p of {}
different Zero Zero (NeqGt p) = case p of {}
different (Succ d) (Succ e) (NeqLt p) = different d e (NeqLt (invLTSucc p))
different (Succ d) (Succ e) (NeqGt p) = different d e (NeqGt (invLTSucc p))

reflectsMiss :: foreach (p :: FamilyPat) (u :: U) -> MissU p u -> excludesU p u :~: True
reflectsMiss (Constructor d _) u (MissHead _ eq neq) = case inspect uConSpine u of
    Reveal (IsUConSpine e _) Refl -> case eq of
        Refl -> case different d e neq of Refl -> Refl
    Reveal NoUConSpine Refl -> case eq of {}
reflectsMiss (Constructor d ps) _ (MissBelow (Is args) Refl m) = case eqNatRefl d of
    Refl -> reflectsMisses ps args m
reflectsMiss (Promoted d _ _) (UCon (Succ e) _ _) (MissPromotedDecl neq) = case different d e neq of
    Refl -> Refl
reflectsMiss (Promoted d i _) (UCon (Succ _) j _) (MissPromotedTag neq) = case eqNatRefl d of
    Refl -> case different i j neq of
        Refl -> Refl
reflectsMiss (Promoted d i ps) (UCon (Succ _) _ args) (MissPromotedBelow m) = case eqNatRefl d of
    Refl -> case eqNatRefl i of
        Refl -> reflectsMisses ps args m

-- | Every rigid mismatch persists in the Boolean decision.
reflectsMisses :: foreach (ps :: List FamilyPat) (us :: List U) -> MissesU ps us -> excludesUs ps us :~: True
reflectsMisses (p : _) (u : _) (MissHere m) = case reflectsMiss p u m of Refl -> Refl
reflectsMisses (p : ps) (u : us) (MissThere m) = case reflectsMisses ps us m of
    Refl -> case excludingU p u of
        NoClash -> Refl
        HasClash _ -> Refl

noMiss :: foreach (p :: FamilyPat) (u :: U) -> MatchU p u suf env -> excludesU p u :~: False
noMiss Capture _ MatchCapture = Refl
noMiss (Constructor d ps) _ (MatchCon (Is args) Refl m) = case eqNatRefl d of
    Refl -> matchExcludesNone ps args m
noMiss (Promoted d i ps) (UCon (Succ _) _ args) (MatchPromoted m) = case eqNatRefl d of
    Refl -> case eqNatRefl i of
        Refl -> matchExcludesNone ps args m

-- | A successful match has no rigid mismatch in any of its arguments.
matchExcludesNone :: foreach (ps :: List FamilyPat) (us :: List U) -> MatchesU ps us suf env -> excludesUs ps us :~: False
matchExcludesNone [] [] MatchNil = Refl
matchExcludesNone (p : ps) (u : us) (MatchCons _ m ms) = case noMiss p u m of
    Refl -> matchExcludesNone ps us ms
