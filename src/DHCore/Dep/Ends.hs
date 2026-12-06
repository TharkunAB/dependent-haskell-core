{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Pure constructor-push and telescope-application operations used in the
types of the typing and reduction judgments ('DHCore.Dep.Typing').

They live in a separate module because GHC checks the datatypes of a module
before it certifies its functions.
-}
module DHCore.Dep.Ends (
    nthMay (..),
    lookupNthMay (..),
    pushEvidenceNom (..),
    pushEvidenceRep (..),
    pushXs (..),
    pushKos (..),
    pushEs (..),
    pushXsOrd (..),
    pushKosOrd (..),
    pushEsOrd (..),
    pushXsR (..),
    pushKosR (..),
    pushEsR (..),
    pushXsOrdR (..),
    pushKosOrdR (..),
    pushEsOrdR (..),
    applyEvidence (..),
    applySlots (..),
    applyOrd (..),
) where

import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The element at a position of a list, if the list is long enough.
nthMay :: List a -> Nat -> Maybe a
nthMay [] _ = Nothing
nthMay (x : _) Zero = Just x
nthMay (_ : xs) (Succ k) = nthMay xs k

-- | The position of a lookup agrees with 'nthMay'.
lookupNthMay :: Lookup xs k x -> nthMay xs k :~: Just x
lookupNthMay LHere = Refl
lookupNthMay (LThere l) = case lookupNthMay l of
    Refl -> Refl

-- | Transport equality evidence across a nominal constructor push.
pushEvidenceNom :: Nat -> Co -> List Ty -> Nat -> List RArg -> List Expr -> RArg -> RArg
pushEvidenceNom j co xs k kos0 es0 (RANom c) = RANom (CoTrans (CoSym (CoField j k xs kos0 es0 co)) (CoTrans c (CoField j (Succ k) xs kos0 es0 co)))
pushEvidenceNom j co xs k kos0 es0 (RARep c) = RARep (RCoTrans (RCoSym (RCoSub (CoField j k xs kos0 es0 co))) (RCoTrans c (RCoSub (CoField j (Succ k) xs kos0 es0 co))))
pushEvidenceNom _ _ _ _ _ _ (RAPhant t u) = RAPhant t u

-- | Transport equality evidence across a representational constructor push.
pushEvidenceRep :: Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> RArg -> RArg
pushEvidenceRep j rco xs k kos0 es0 (RANom c) = RANom (CoTrans (CoSym (CoFieldR j k xs kos0 es0 rco)) (CoTrans c (CoFieldR j (Succ k) xs kos0 es0 rco)))
pushEvidenceRep j rco xs k kos0 es0 (RARep c) = RARep (RCoTrans (RCoSym (RCoField j k xs kos0 es0 rco)) (RCoTrans c (RCoField j (Succ k) xs kos0 es0 rco)))
pushEvidenceRep _ _ _ _ _ _ (RAPhant t u) = RAPhant t u

{- | The existential types of a pushed constructor: walk the telescope from
slot type @k@ on. See Note [The push into a GADT constructor] in
"DHCore.Dep.Step".
-}
pushXs :: List Slot -> Nat -> Co -> List Ty -> Nat -> List Ty -> List RArg -> List Expr -> List Ty
pushXs [] _ _ _ _ _ _ _ = []
pushXs (SEx KType : slots) j co (x : xs) k xs0 kos0 es0 = x : pushXs slots j co xs k xs0 kos0 es0
pushXs (SEx (KUnboxed _) : slots) j co (x : xs) k xs0 kos0 es0 = x : pushXs slots j co xs k xs0 kos0 es0
pushXs (SEx KType : slots) j co [] k xs0 kos0 es0 = pushXs slots j co [] k xs0 kos0 es0
pushXs (SEx (KUnboxed _) : slots) j co [] k xs0 kos0 es0 = pushXs slots j co [] k xs0 kos0 es0
pushXs (SEx (KTy _) : slots) j co (x : xs) k xs0 kos0 es0 =
    TTm (ECast (unreflect x) (CoField j k xs0 kos0 es0 co)) : pushXs slots j co xs (Succ k) xs0 kos0 es0
pushXs (SEx (KTy _) : slots) j co [] k xs0 kos0 es0 = pushXs slots j co [] (Succ k) xs0 kos0 es0
pushXs (SEx (KFun _ _ _) : slots) j co (x : xs) k xs0 kos0 es0 =
    TCast x (RCoSym (RCoSub (CoField j k xs0 kos0 es0 co))) : pushXs slots j co xs (Succ k) xs0 kos0 es0
pushXs (SEx (KFun _ _ _) : slots) j co [] k xs0 kos0 es0 = pushXs slots j co [] (Succ k) xs0 kos0 es0
pushXs (SEq _ : slots) j co xs k xs0 kos0 es0 = pushXs slots j co xs (Succ (Succ k)) xs0 kos0 es0
pushXs (SEqR _ : slots) j co xs k xs0 kos0 es0 = pushXs slots j co xs (Succ (Succ k)) xs0 kos0 es0
pushXs (SField _ : slots) j co xs k xs0 kos0 es0 = pushXs slots j co xs (Succ k) xs0 kos0 es0
pushXs (SPrimField _ : slots) j co xs k xs0 kos0 es0 = pushXs slots j co xs (Succ k) xs0 kos0 es0
pushXs (SRField _ : slots) j co xs k xs0 kos0 es0 = pushXs slots j co xs (Succ k) xs0 kos0 es0

{- | The equation coercions of a pushed constructor: walk the telescope
from slot type @k@ on. See Note [The push into a GADT constructor] in
"DHCore.Dep.Step".
-}
pushKos :: List Slot -> Nat -> Co -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List RArg
pushKos [] _ _ _ _ _ _ _ _ = []
pushKos (SEx KType : slots) j co xs k kos es kos0 es0 = pushKos slots j co xs k kos es kos0 es0
pushKos (SEx (KUnboxed _) : slots) j co xs k kos es kos0 es0 = pushKos slots j co xs k kos es kos0 es0
pushKos (SEx (KTy _) : slots) j co xs k kos es kos0 es0 = pushKos slots j co xs (Succ k) kos es kos0 es0
pushKos (SEx (KFun _ _ _) : slots) j co xs k kos es kos0 es0 = pushKos slots j co xs (Succ k) kos es kos0 es0
pushKos (SEq _ : slots) j co xs k (c : kos) es kos0 es0 =
    pushEvidenceNom j co xs k kos0 es0 c : pushKos slots j co xs (Succ (Succ k)) kos es kos0 es0
pushKos (SEqR _ : slots) j co xs k (c : kos) es kos0 es0 =
    pushEvidenceNom j co xs k kos0 es0 c : pushKos slots j co xs (Succ (Succ k)) kos es kos0 es0
pushKos (SEq _ : slots) j co xs k [] es kos0 es0 = pushKos slots j co xs (Succ (Succ k)) [] es kos0 es0
pushKos (SEqR _ : slots) j co xs k [] es kos0 es0 = pushKos slots j co xs (Succ (Succ k)) [] es kos0 es0
pushKos (SField _ : slots) j co xs k kos (_ : es) kos0 es0 = pushKos slots j co xs (Succ k) kos es kos0 es0
pushKos (SPrimField _ : slots) j co xs k kos (_ : es) kos0 es0 = pushKos slots j co xs (Succ k) kos es kos0 es0
pushKos (SField _ : slots) j co xs k kos [] kos0 es0 = pushKos slots j co xs (Succ k) kos [] kos0 es0
pushKos (SPrimField _ : slots) j co xs k kos [] kos0 es0 = pushKos slots j co xs (Succ k) kos [] kos0 es0
pushKos (SRField _ : slots) j co xs k kos (_ : es) kos0 es0 = pushKos slots j co xs (Succ k) kos es kos0 es0
pushKos (SRField _ : slots) j co xs k kos [] kos0 es0 = pushKos slots j co xs (Succ k) kos [] kos0 es0

{- | The fields of a pushed constructor: walk the telescope from slot type
@k@ on. The field at slot type @k@ is cast with @CoField j k xs kos0 es0 co@.
-}
pushEs :: List Slot -> Nat -> Co -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List Expr
pushEs [] _ _ _ _ _ _ _ _ = []
pushEs (SEx KType : slots) j co xs k kos es kos0 es0 = pushEs slots j co xs k kos es kos0 es0
pushEs (SEx (KUnboxed _) : slots) j co xs k kos es kos0 es0 = pushEs slots j co xs k kos es kos0 es0
pushEs (SEx (KTy _) : slots) j co xs k kos es kos0 es0 = pushEs slots j co xs (Succ k) kos es kos0 es0
pushEs (SEx (KFun _ _ _) : slots) j co xs k kos es kos0 es0 = pushEs slots j co xs (Succ k) kos es kos0 es0
pushEs (SEq _ : slots) j co xs k (_ : kos) es kos0 es0 = pushEs slots j co xs (Succ (Succ k)) kos es kos0 es0
pushEs (SEqR _ : slots) j co xs k (_ : kos) es kos0 es0 = pushEs slots j co xs (Succ (Succ k)) kos es kos0 es0
pushEs (SEq _ : slots) j co xs k [] es kos0 es0 = pushEs slots j co xs (Succ (Succ k)) [] es kos0 es0
pushEs (SEqR _ : slots) j co xs k [] es kos0 es0 = pushEs slots j co xs (Succ (Succ k)) [] es kos0 es0
pushEs (SField _ : slots) j co xs k kos (e : es) kos0 es0 = ECast e (CoField j k xs kos0 es0 co) : pushEs slots j co xs (Succ k) kos es kos0 es0
pushEs (SPrimField _ : slots) j co xs k kos (e : es) kos0 es0 = e : pushEs slots j co xs (Succ k) kos es kos0 es0
pushEs (SField _ : slots) j co xs k kos [] kos0 es0 = pushEs slots j co xs (Succ k) kos [] kos0 es0
pushEs (SPrimField _ : slots) j co xs k kos [] kos0 es0 = pushEs slots j co xs (Succ k) kos [] kos0 es0
pushEs (SRField _ : slots) j co xs k kos (e : es) kos0 es0 = ECast e (CoField j k xs kos0 es0 co) : pushEs slots j co xs (Succ k) kos es kos0 es0
pushEs (SRField _ : slots) j co xs k kos [] kos0 es0 = pushEs slots j co xs (Succ k) kos [] kos0 es0

{- | The existential types of a pushed constructor, by its tags: a 'TagTy'
existential (kind 'KType') stays unchanged, and a 'TagTyK' existential (kind
@KTy f@) is cast via 'CoField' at slot-type position @k@.
-}
pushXsOrd :: List SlotTag -> Nat -> Co -> List Ty -> Nat -> List Ty -> List RArg -> List Expr -> List Ty
pushXsOrd [] _ _ _ _ _ _ _ = []
pushXsOrd (TagTy : ord) j co (x : xs) k xs0 kos0 es0 = x : pushXsOrd ord j co xs k xs0 kos0 es0
pushXsOrd (TagTy : ord) j co [] k xs0 kos0 es0 = pushXsOrd ord j co [] k xs0 kos0 es0
pushXsOrd (TagTyK : ord) j co (x : xs) k xs0 kos0 es0 =
    TTm (ECast (unreflect x) (CoField j k xs0 kos0 es0 co)) : pushXsOrd ord j co xs (Succ k) xs0 kos0 es0
pushXsOrd (TagTyK : ord) j co [] k xs0 kos0 es0 = pushXsOrd ord j co [] (Succ k) xs0 kos0 es0
pushXsOrd (TagTyArr : ord) j co (x : xs) k xs0 kos0 es0 =
    TCast x (RCoSym (RCoSub (CoField j k xs0 kos0 es0 co))) : pushXsOrd ord j co xs (Succ k) xs0 kos0 es0
pushXsOrd (TagTyArr : ord) j co [] k xs0 kos0 es0 = pushXsOrd ord j co [] (Succ k) xs0 kos0 es0
pushXsOrd (TagCo : ord) j co xs k xs0 kos0 es0 = pushXsOrd ord j co xs (Succ (Succ k)) xs0 kos0 es0
pushXsOrd (TagTm : ord) j co xs k xs0 kos0 es0 = pushXsOrd ord j co xs (Succ k) xs0 kos0 es0
pushXsOrd (TagPrim : ord) j co xs k xs0 kos0 es0 = pushXsOrd ord j co xs (Succ k) xs0 kos0 es0
pushXsOrd (TagRet : ord) j co xs k xs0 kos0 es0 = pushXsOrd ord j co xs (Succ k) xs0 kos0 es0

{- | The equation coercions of a pushed constructor, by its tags: walk the
tags from slot type @k@ on. The last two lists are the full coercions and
fields, for the 'CoField' terms. See Note [The push into a GADT
constructor] in "DHCore.Dep.Step".
-}
pushKosOrd :: List SlotTag -> Nat -> Co -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List RArg
pushKosOrd [] _ _ _ _ _ _ _ _ = []
pushKosOrd (TagTy : ord) j co xs k kos es kos0 es0 = pushKosOrd ord j co xs k kos es kos0 es0
pushKosOrd (TagTyK : ord) j co xs k kos es kos0 es0 = pushKosOrd ord j co xs (Succ k) kos es kos0 es0
pushKosOrd (TagTyArr : ord) j co xs k kos es kos0 es0 = pushKosOrd ord j co xs (Succ k) kos es kos0 es0
pushKosOrd (TagCo : ord) j co xs k (c : kos) es kos0 es0 =
    pushEvidenceNom j co xs k kos0 es0 c : pushKosOrd ord j co xs (Succ (Succ k)) kos es kos0 es0
pushKosOrd (TagCo : ord) j co xs k [] es kos0 es0 = pushKosOrd ord j co xs (Succ (Succ k)) [] es kos0 es0
pushKosOrd (TagTm : ord) j co xs k kos (_ : es) kos0 es0 = pushKosOrd ord j co xs (Succ k) kos es kos0 es0
pushKosOrd (TagPrim : ord) j co xs k kos (_ : es) kos0 es0 = pushKosOrd ord j co xs (Succ k) kos es kos0 es0
pushKosOrd (TagTm : ord) j co xs k kos [] kos0 es0 = pushKosOrd ord j co xs (Succ k) kos [] kos0 es0
pushKosOrd (TagPrim : ord) j co xs k kos [] kos0 es0 = pushKosOrd ord j co xs (Succ k) kos [] kos0 es0
pushKosOrd (TagRet : ord) j co xs k kos (_ : es) kos0 es0 = pushKosOrd ord j co xs (Succ k) kos es kos0 es0
pushKosOrd (TagRet : ord) j co xs k kos [] kos0 es0 = pushKosOrd ord j co xs (Succ k) kos [] kos0 es0

-- | The fields of a pushed constructor, by its tags. See 'pushKosOrd'.
pushEsOrd :: List SlotTag -> Nat -> Co -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List Expr
pushEsOrd [] _ _ _ _ _ _ _ _ = []
pushEsOrd (TagTy : ord) j co xs k kos es kos0 es0 = pushEsOrd ord j co xs k kos es kos0 es0
pushEsOrd (TagTyK : ord) j co xs k kos es kos0 es0 = pushEsOrd ord j co xs (Succ k) kos es kos0 es0
pushEsOrd (TagTyArr : ord) j co xs k kos es kos0 es0 = pushEsOrd ord j co xs (Succ k) kos es kos0 es0
pushEsOrd (TagCo : ord) j co xs k (_ : kos) es kos0 es0 = pushEsOrd ord j co xs (Succ (Succ k)) kos es kos0 es0
pushEsOrd (TagCo : ord) j co xs k [] es kos0 es0 = pushEsOrd ord j co xs (Succ (Succ k)) [] es kos0 es0
pushEsOrd (TagTm : ord) j co xs k kos (e : es) kos0 es0 = ECast e (CoField j k xs kos0 es0 co) : pushEsOrd ord j co xs (Succ k) kos es kos0 es0
pushEsOrd (TagPrim : ord) j co xs k kos (e : es) kos0 es0 = e : pushEsOrd ord j co xs (Succ k) kos es kos0 es0
pushEsOrd (TagTm : ord) j co xs k kos [] kos0 es0 = pushEsOrd ord j co xs (Succ k) kos [] kos0 es0
pushEsOrd (TagPrim : ord) j co xs k kos [] kos0 es0 = pushEsOrd ord j co xs (Succ k) kos [] kos0 es0
pushEsOrd (TagRet : ord) j co xs k kos (e : es) kos0 es0 = ECast e (CoField j k xs kos0 es0 co) : pushEsOrd ord j co xs (Succ k) kos es kos0 es0
pushEsOrd (TagRet : ord) j co xs k kos [] kos0 es0 = pushEsOrd ord j co xs (Succ k) kos [] kos0 es0

-- | The existential types of a constructor pushed through a representational cast.
pushXsR :: List Slot -> Nat -> RCo -> List Ty -> Nat -> List Ty -> List RArg -> List Expr -> List Ty
pushXsR [] _ _ _ _ _ _ _ = []
pushXsR (SEx KType : slots) j rco (x : xs) k xs0 kos0 es0 = x : pushXsR slots j rco xs k xs0 kos0 es0
pushXsR (SEx (KUnboxed _) : slots) j rco (x : xs) k xs0 kos0 es0 = x : pushXsR slots j rco xs k xs0 kos0 es0
pushXsR (SEx KType : slots) j rco [] k xs0 kos0 es0 = pushXsR slots j rco [] k xs0 kos0 es0
pushXsR (SEx (KUnboxed _) : slots) j rco [] k xs0 kos0 es0 = pushXsR slots j rco [] k xs0 kos0 es0
pushXsR (SEx (KTy _) : slots) j rco (x : xs) k xs0 kos0 es0 =
    TTm (ECast (unreflect x) (CoFieldR j k xs0 kos0 es0 rco)) : pushXsR slots j rco xs (Succ k) xs0 kos0 es0
pushXsR (SEx (KTy _) : slots) j rco [] k xs0 kos0 es0 = pushXsR slots j rco [] (Succ k) xs0 kos0 es0
pushXsR (SEx (KFun _ _ _) : slots) j rco (x : xs) k xs0 kos0 es0 =
    TCast x (RCoSym (RCoSub (CoFieldR j k xs0 kos0 es0 rco))) : pushXsR slots j rco xs (Succ k) xs0 kos0 es0
pushXsR (SEx (KFun _ _ _) : slots) j rco [] k xs0 kos0 es0 = pushXsR slots j rco [] (Succ k) xs0 kos0 es0
pushXsR (SEq _ : slots) j rco xs k xs0 kos0 es0 = pushXsR slots j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsR (SEqR _ : slots) j rco xs k xs0 kos0 es0 = pushXsR slots j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsR (SField _ : slots) j rco xs k xs0 kos0 es0 = pushXsR slots j rco xs (Succ k) xs0 kos0 es0
pushXsR (SPrimField _ : slots) j rco xs k xs0 kos0 es0 = pushXsR slots j rco xs (Succ k) xs0 kos0 es0
pushXsR (SRField _ : slots) j rco xs k xs0 kos0 es0 = pushXsR slots j rco xs (Succ k) xs0 kos0 es0

-- | The equation coercions of a constructor pushed through a representational cast.
pushKosR :: List Slot -> Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List RArg
pushKosR [] _ _ _ _ _ _ _ _ = []
pushKosR (SEx KType : slots) j rco xs k kos es kos0 es0 = pushKosR slots j rco xs k kos es kos0 es0
pushKosR (SEx (KUnboxed _) : slots) j rco xs k kos es kos0 es0 = pushKosR slots j rco xs k kos es kos0 es0
pushKosR (SEx (KTy _) : slots) j rco xs k kos es kos0 es0 = pushKosR slots j rco xs (Succ k) kos es kos0 es0
pushKosR (SEx (KFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushKosR slots j rco xs (Succ k) kos es kos0 es0
pushKosR (SEq _ : slots) j rco xs k (c : kos) es kos0 es0 =
    pushEvidenceRep j rco xs k kos0 es0 c : pushKosR slots j rco xs (Succ (Succ k)) kos es kos0 es0
pushKosR (SEqR _ : slots) j rco xs k (c : kos) es kos0 es0 =
    pushEvidenceRep j rco xs k kos0 es0 c : pushKosR slots j rco xs (Succ (Succ k)) kos es kos0 es0
pushKosR (SEq _ : slots) j rco xs k [] es kos0 es0 = pushKosR slots j rco xs (Succ (Succ k)) [] es kos0 es0
pushKosR (SEqR _ : slots) j rco xs k [] es kos0 es0 = pushKosR slots j rco xs (Succ (Succ k)) [] es kos0 es0
pushKosR (SField _ : slots) j rco xs k kos (_ : es) kos0 es0 = pushKosR slots j rco xs (Succ k) kos es kos0 es0
pushKosR (SPrimField _ : slots) j rco xs k kos (_ : es) kos0 es0 = pushKosR slots j rco xs (Succ k) kos es kos0 es0
pushKosR (SField _ : slots) j rco xs k kos [] kos0 es0 = pushKosR slots j rco xs (Succ k) kos [] kos0 es0
pushKosR (SPrimField _ : slots) j rco xs k kos [] kos0 es0 = pushKosR slots j rco xs (Succ k) kos [] kos0 es0
pushKosR (SRField _ : slots) j rco xs k kos (_ : es) kos0 es0 = pushKosR slots j rco xs (Succ k) kos es kos0 es0
pushKosR (SRField _ : slots) j rco xs k kos [] kos0 es0 = pushKosR slots j rco xs (Succ k) kos [] kos0 es0

-- | The fields of a constructor pushed through a representational cast.
pushEsR :: List Slot -> Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List Expr
pushEsR [] _ _ _ _ _ _ _ _ = []
pushEsR (SEx KType : slots) j rco xs k kos es kos0 es0 = pushEsR slots j rco xs k kos es kos0 es0
pushEsR (SEx (KUnboxed _) : slots) j rco xs k kos es kos0 es0 = pushEsR slots j rco xs k kos es kos0 es0
pushEsR (SEx (KTy _) : slots) j rco xs k kos es kos0 es0 = pushEsR slots j rco xs (Succ k) kos es kos0 es0
pushEsR (SEx (KFun _ _ _) : slots) j rco xs k kos es kos0 es0 = pushEsR slots j rco xs (Succ k) kos es kos0 es0
pushEsR (SEq _ : slots) j rco xs k (_ : kos) es kos0 es0 = pushEsR slots j rco xs (Succ (Succ k)) kos es kos0 es0
pushEsR (SEqR _ : slots) j rco xs k (_ : kos) es kos0 es0 = pushEsR slots j rco xs (Succ (Succ k)) kos es kos0 es0
pushEsR (SEq _ : slots) j rco xs k [] es kos0 es0 = pushEsR slots j rco xs (Succ (Succ k)) [] es kos0 es0
pushEsR (SEqR _ : slots) j rco xs k [] es kos0 es0 = pushEsR slots j rco xs (Succ (Succ k)) [] es kos0 es0
pushEsR (SField _ : slots) j rco xs k kos (e : es) kos0 es0 = ECastR e (RCoField j k xs kos0 es0 rco) : pushEsR slots j rco xs (Succ k) kos es kos0 es0
pushEsR (SPrimField _ : slots) j rco xs k kos (e : es) kos0 es0 = e : pushEsR slots j rco xs (Succ k) kos es kos0 es0
pushEsR (SField _ : slots) j rco xs k kos [] kos0 es0 = pushEsR slots j rco xs (Succ k) kos [] kos0 es0
pushEsR (SPrimField _ : slots) j rco xs k kos [] kos0 es0 = pushEsR slots j rco xs (Succ k) kos [] kos0 es0
pushEsR (SRField _ : slots) j rco xs k kos (e : es) kos0 es0 = ECastR e (RCoField j k xs kos0 es0 rco) : pushEsR slots j rco xs (Succ k) kos es kos0 es0
pushEsR (SRField _ : slots) j rco xs k kos [] kos0 es0 = pushEsR slots j rco xs (Succ k) kos [] kos0 es0

-- | The existential types of a constructor pushed through a representational cast, by tags.
pushXsOrdR :: List SlotTag -> Nat -> RCo -> List Ty -> Nat -> List Ty -> List RArg -> List Expr -> List Ty
pushXsOrdR [] _ _ _ _ _ _ _ = []
pushXsOrdR (TagTy : ord) j rco (x : xs) k xs0 kos0 es0 = x : pushXsOrdR ord j rco xs k xs0 kos0 es0
pushXsOrdR (TagTy : ord) j rco [] k xs0 kos0 es0 = pushXsOrdR ord j rco [] k xs0 kos0 es0
pushXsOrdR (TagTyK : ord) j rco (x : xs) k xs0 kos0 es0 =
    TTm (ECast (unreflect x) (CoFieldR j k xs0 kos0 es0 rco)) : pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0
pushXsOrdR (TagTyK : ord) j rco [] k xs0 kos0 es0 = pushXsOrdR ord j rco [] (Succ k) xs0 kos0 es0
pushXsOrdR (TagTyArr : ord) j rco (x : xs) k xs0 kos0 es0 =
    TCast x (RCoSym (RCoSub (CoFieldR j k xs0 kos0 es0 rco))) : pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0
pushXsOrdR (TagTyArr : ord) j rco [] k xs0 kos0 es0 = pushXsOrdR ord j rco [] (Succ k) xs0 kos0 es0
pushXsOrdR (TagCo : ord) j rco xs k xs0 kos0 es0 = pushXsOrdR ord j rco xs (Succ (Succ k)) xs0 kos0 es0
pushXsOrdR (TagTm : ord) j rco xs k xs0 kos0 es0 = pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0
pushXsOrdR (TagPrim : ord) j rco xs k xs0 kos0 es0 = pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0
pushXsOrdR (TagRet : ord) j rco xs k xs0 kos0 es0 = pushXsOrdR ord j rco xs (Succ k) xs0 kos0 es0

-- | The equation coercions of a constructor pushed through a representational cast, by tags.
pushKosOrdR :: List SlotTag -> Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List RArg
pushKosOrdR [] _ _ _ _ _ _ _ _ = []
pushKosOrdR (TagTy : ord) j rco xs k kos es kos0 es0 = pushKosOrdR ord j rco xs k kos es kos0 es0
pushKosOrdR (TagTyK : ord) j rco xs k kos es kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagTyArr : ord) j rco xs k kos es kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagCo : ord) j rco xs k (c : kos) es kos0 es0 =
    pushEvidenceRep j rco xs k kos0 es0 c : pushKosOrdR ord j rco xs (Succ (Succ k)) kos es kos0 es0
pushKosOrdR (TagCo : ord) j rco xs k [] es kos0 es0 = pushKosOrdR ord j rco xs (Succ (Succ k)) [] es kos0 es0
pushKosOrdR (TagTm : ord) j rco xs k kos (_ : es) kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagPrim : ord) j rco xs k kos (_ : es) kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagTm : ord) j rco xs k kos [] kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos [] kos0 es0
pushKosOrdR (TagPrim : ord) j rco xs k kos [] kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos [] kos0 es0
pushKosOrdR (TagRet : ord) j rco xs k kos (_ : es) kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos es kos0 es0
pushKosOrdR (TagRet : ord) j rco xs k kos [] kos0 es0 = pushKosOrdR ord j rco xs (Succ k) kos [] kos0 es0

-- | The fields of a constructor pushed through a representational cast, by tags.
pushEsOrdR :: List SlotTag -> Nat -> RCo -> List Ty -> Nat -> List RArg -> List Expr -> List RArg -> List Expr -> List Expr
pushEsOrdR [] _ _ _ _ _ _ _ _ = []
pushEsOrdR (TagTy : ord) j rco xs k kos es kos0 es0 = pushEsOrdR ord j rco xs k kos es kos0 es0
pushEsOrdR (TagTyK : ord) j rco xs k kos es kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagTyArr : ord) j rco xs k kos es kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagCo : ord) j rco xs k (_ : kos) es kos0 es0 = pushEsOrdR ord j rco xs (Succ (Succ k)) kos es kos0 es0
pushEsOrdR (TagCo : ord) j rco xs k [] es kos0 es0 = pushEsOrdR ord j rco xs (Succ (Succ k)) [] es kos0 es0
pushEsOrdR (TagTm : ord) j rco xs k kos (e : es) kos0 es0 = ECastR e (RCoField j k xs kos0 es0 rco) : pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagPrim : ord) j rco xs k kos (e : es) kos0 es0 = e : pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagTm : ord) j rco xs k kos [] kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos [] kos0 es0
pushEsOrdR (TagPrim : ord) j rco xs k kos [] kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos [] kos0 es0
pushEsOrdR (TagRet : ord) j rco xs k kos (e : es) kos0 es0 = ECastR e (RCoField j k xs kos0 es0 rco) : pushEsOrdR ord j rco xs (Succ k) kos es kos0 es0
pushEsOrdR (TagRet : ord) j rco xs k kos [] kos0 es0 = pushEsOrdR ord j rco xs (Succ k) kos [] kos0 es0

-- | Apply one coercion argument to a branch expression.
applyEvidence :: Expr -> RArg -> Expr
applyEvidence f (RANom c) = ECoApp f c
applyEvidence f (RARep r) = ECoAppR f r
applyEvidence f (RAPhant t _) = ECoAppR f (RCoRefl t)

-- | Apply the arguments specified by the constructor telescope.
applySlots :: List Slot -> Expr -> List Ty -> List RArg -> List Expr -> Expr
applySlots [] f _ _ _ = f
applySlots (SEx _ : slots) f (x : xs) kos es = applySlots slots (ETApp f x) xs kos es
applySlots (SEx _ : _) f [] _ _ = f
applySlots (SEq _ : slots) f xs (c : kos) es = applySlots slots (applyEvidence f c) xs kos es
applySlots (SEqR _ : slots) f xs (c : kos) es = applySlots slots (applyEvidence f c) xs kos es
applySlots (SEq _ : _) f _ [] _ = f
applySlots (SEqR _ : _) f _ [] _ = f
applySlots (SField _ : slots) f xs kos (e : es) = applySlots slots (EApp f e) xs kos es
applySlots (SPrimField _ : slots) f xs kos (e : es) = applySlots slots (EApp f (ELam TMatchability (shiftE Zero e))) xs kos es
applySlots (SField _ : _) f _ _ [] = f
applySlots (SPrimField _ : _) f _ _ [] = f
applySlots (SRField _ : slots) f xs kos (e : es) = applySlots slots (EApp f e) xs kos es
applySlots (SRField _ : _) f _ _ [] = f

-- | 'applySlots' on the tags of a telescope. See 'SlotTag'.
applyOrd :: List SlotTag -> Expr -> List Ty -> List RArg -> List Expr -> Expr
applyOrd [] f _ _ _ = f
applyOrd (TagTy : ord) f (x : xs) kos es = applyOrd ord (ETApp f x) xs kos es
applyOrd (TagTy : _) f [] _ _ = f
applyOrd (TagTyK : ord) f (x : xs) kos es = applyOrd ord (ETApp f x) xs kos es
applyOrd (TagTyK : _) f [] _ _ = f
applyOrd (TagTyArr : ord) f (x : xs) kos es = applyOrd ord (ETApp f x) xs kos es
applyOrd (TagTyArr : _) f [] _ _ = f
applyOrd (TagCo : ord) f xs (c : kos) es = applyOrd ord (applyEvidence f c) xs kos es
applyOrd (TagCo : _) f _ [] _ = f
applyOrd (TagTm : ord) f xs kos (e : es) = applyOrd ord (EApp f e) xs kos es
applyOrd (TagPrim : ord) f xs kos (e : es) = applyOrd ord (EApp f (ELam TMatchability (shiftE Zero e))) xs kos es
applyOrd (TagTm : _) f _ _ [] = f
applyOrd (TagPrim : _) f _ _ [] = f
applyOrd (TagRet : ord) f xs kos (e : es) = applyOrd ord (EApp f e) xs kos es
applyOrd (TagRet : _) f _ _ [] = f
