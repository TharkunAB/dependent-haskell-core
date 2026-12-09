{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The functor @Π_f@ along an arrow @f : y -> x@ of 'NatLECat'
('natPiFunctor'), and the adjunction @f* ⊣ Π_f@ ('natPiAdj').

See Note [Slices as a positivity workaround] in
"Data.Category.Slice.Rel.Dependent".

See Note [Dependent products of the slices of naturals].
-}
module Data.Category.Slice.Rel.Nat.Pi.Dependent (
    DichR (..),
    dichR,
    natPiObj,
    natPiHom,
    natPiFunctor,
    natPiUnit,
    natPiCounit,
    natPiAdj,
) where

import Data.Category.Adjunction.Dependent (NatLECat (..))
import Data.Category.Dependent (PreorderMor (..))
import Data.Category.Slice.Rel.Adjunction.Dependent (SliceAdj (..))
import Data.Category.Slice.Rel.Dependent (SHom (..), SObj (..))
import Data.Category.Slice.Rel.Functor.Dependent (SImage (..), SliceFunctor (..))
import Data.Category.Slice.Rel.Nat.BaseChange.Dependent (natPullFunctor)
import Data.Category.Slice.Rel.Nat.Graph.Dependent (NatTri (..), PiRel (..), PullRel (..))
import Data.Category.Slice.Rel.Nat.Pullback.Dependent (
    natCompSpec,
    natIdSpec,
    natLEProofSpec,
    natPbFstSpec,
    natPbPairSpec,
    natPbSndSpec,
 )
import Data.Kind (Type)
import Data.Nat.Dependent (LE (..), LTNat, Nat (..), minNat (..))
import Data.Nat.Order.Dependent (Dich (..), dich, leAntisym, leLtTrans, leRefl, ltIrrefl, ltToLe)
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import Data.Void (absurd)

{- Note [Dependent products of the slices of naturals]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'NatLECat' is a chain. Let @f : y -> x@. Then @f*@ maps an object with
domain @c@ to an object with domain @'minNat' y c@ (see 'PullRel'). The
right adjoint @Π_f@ maps the object @p : a -> y@ to the object whose
domain is the largest @c <= x@ with @'minNat' y c <= a@:

  * if @a = y@, each @c@ is a solution, and the largest is @x@; the image
    is the identity of @x@;
  * if @a < y@, then @'minNat' y c <= a@ only when @c <= a@; the image is
    @f . p@, as for @Σ_f@.

'PiRel' in "Data.Category.Slice.Rel.Nat.Graph.Dependent" holds the two
cases. 'natPiObj' decides the case with 'dich' of dependent-math.

Two cases cannot occur, and the proofs refute them with 'ltIrrefl':

  * In 'natPiHom', a morphism from an object with domain @y@ to an
    object with domain @a < y@ needs @y <= a@.
  * In 'natPiUnit', the object @q : b -> x@ with @y < b@ has
    @'minNat' y b = y@, so its image under @f*@ is not below @y@.

The unit at @q : b -> x@ with @b <= y@ is the pairing of @b <= y@ and
the identity of @b@ into the pullback ('natPbPairSpec'). The pairing
takes the arrow @b <= y@ as a retained argument. 'Dich' of dependent-math
does not retain its proof, so 'DichR' is a comparison that retains the
proof of @m <= n@.

The functions pass only local variables as retained arguments. They get
an identity or an arrow from a specification ('natIdSpec',
'natStepSpec'), and do not build it at the call: a built value is not
always a retained index (GHC-83605).
-}

{- | A comparison of two naturals that retains the proof of @m <= n@.
See Note [Dependent products of the slices of naturals].
-}
type DichR :: Nat -> Nat -> Type
data DichR m n where
    DichLeR :: forall {m :: Nat} {n :: Nat}. foreach (mn :: LE m n) -> DichR m n
    DichGtR :: forall {m :: Nat} {n :: Nat}. LTNat n m -> DichR m n

-- | Compare two naturals, and retain the proof of @m <= n@.
dichR :: foreach (m :: Nat) -> foreach (n :: Nat) -> DichR m n
dichR Zero _ = DichLeR LEZero
dichR (Succ _) Zero = DichGtR (LESucc LEZero)
dichR (Succ m) (Succ n) = dichRSucc (dichR m n)

-- | The comparison of the successors.
dichRSucc :: forall {m :: Nat} {n :: Nat}. DichR m n -> DichR (Succ m) (Succ n)
dichRSucc (DichLeR mn) = DichLeR (LESucc mn)
dichRSucc (DichGtR nm) = DichGtR (LESucc nm)

-- | A lower bound of two naturals is at most their minimum.
leMinLower :: forall {z :: Nat} {m :: Nat} {n :: Nat}. LE z m -> LE z n -> LE z (minNat m n)
leMinLower LEZero _ = LEZero
leMinLower (LESucc zm) (LESucc zn) = LESucc (leMinLower zm zn)

-- | The domain of an arrow of 'NatLECat'.
natDomSpec :: forall {m :: Nat} {n :: Nat}. foreach (f :: NatLECat m n) -> Inspect m
natDomSpec (MkNatLECat m _ _) = Reveal m Refl

-- | The arrow of 'NatLECat' with the proof @mn@.
natStepSpec :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (mn :: LE m n) -> Inspect (MkNatLECat m n (PreStep mn))
natStepSpec m n mn = Reveal (MkNatLECat m n (PreStep mn)) Refl

-- | The codomain of an arrow of 'NatLECat'.
natCodSpec :: forall {m :: Nat} {n :: Nat}. foreach (f :: NatLECat m n) -> Inspect n
natCodSpec (MkNatLECat _ n _) = Reveal n Refl

{- | The object map of @Π_f@: the object @p : a -> y@ goes to the identity
of @x@ if @y <= a@, and to @f . p@ if @a < y@. The index of the
constructor of 'PiRel' gives the image.
-}
natPiObj ::
    forall {y :: Nat} {x :: Nat}.
    foreach (f :: NatLECat y x) ->
    foreach (s :: SObj NatLECat y) ->
    SImage (PiRel f) s
natPiObj (MkNatLECat y _ _) (MkSObj (Reveal a Refl) (Reveal p Refl)) = case dich y a of
    DichLe ya -> case natLEProofSpec p of
        Reveal ay Refl -> MkSImage (MkPiTop (leAntisym ay ya))
    DichGt ay -> MkSImage (MkPiBelow ay)

{- | The morphism map of @Π_f@. A morphism between two objects below @y@
keeps its arrow. A morphism into the identity of @x@ is the arrow of its
source. See Note [Dependent products of the slices of naturals].
-}
natPiHom ::
    forall {y :: Nat} {x :: Nat} {s' :: SObj NatLECat x} {t' :: SObj NatLECat x}.
    foreach (f :: NatLECat y x) ->
    foreach (s :: SObj NatLECat y) ->
    foreach (t :: SObj NatLECat y) ->
    PiRel f s s' ->
    PiRel f t t' ->
    SHom NatLECat y (NatTri y) s t ->
    SHom NatLECat x (NatTri x) s' t'
natPiHom (MkNatLECat _ x _) _ _ (MkPiTop _) (MkPiTop _) _ = MkSHom (natIdSpec x) MkNatTri
natPiHom f (MkSObj _ (Reveal p Refl)) _ (MkPiBelow _) (MkPiTop _) _ = MkSHom (natCompSpec f p) MkNatTri
natPiHom _ _ _ (MkPiBelow _) (MkPiBelow _) (MkSHom em _) = MkSHom em MkNatTri
natPiHom _ _ _ (MkPiTop Refl) (MkPiBelow lt) (MkSHom (Reveal m Refl) _) = case natLEProofSpec m of
    Reveal ya Refl -> absurd (ltIrrefl (leLtTrans ya lt))

-- | The functor @Π_f@ from the slice over @y@ to the slice over @x@.
natPiFunctor ::
    forall {y :: Nat} {x :: Nat}.
    foreach (f :: NatLECat y x) ->
    SliceFunctor NatLECat y x (NatTri y) (NatTri x) (PiRel f)
natPiFunctor f = MkSliceFunctor (\s -> natPiObj f s) (\s t rs rt h -> natPiHom f s t rs rt h)

{- | The unit of @f* ⊣ Π_f@ at @q : b -> x@: the arrow @q@ if the image is
the identity of @x@, else the pairing of @b <= y@ and the identity of
@b@ into the pullback of @f@ and @q@.
-}
natPiUnit ::
    forall {y :: Nat} {x :: Nat} {s' :: SObj NatLECat y} {s'' :: SObj NatLECat x}.
    foreach (f :: NatLECat y x) ->
    foreach (s :: SObj NatLECat x) ->
    PullRel f s s' ->
    PiRel f s' s'' ->
    SHom NatLECat x (NatTri x) s s''
natPiUnit _ (MkSObj _ eq) MkPullRel (MkPiTop _) = MkSHom eq MkNatTri
natPiUnit f (MkSObj (Reveal b Refl) (Reveal q Refl)) MkPullRel (MkPiBelow lt) = case natDomSpec f of
    Reveal y Refl -> natPiUnitBelow f q lt (dichR b y)

-- | The unit of @f* ⊣ Π_f@ when the image is below @y@.
natPiUnitBelow ::
    forall
        {y :: Nat}
        {x :: Nat}
        {b :: Nat}
        {p :: NatLECat b x}
        {r :: NatLECat (minNat y b) x}
        {eb :: Inspect b}
        {ep :: Inspect p}
        {ec :: Inspect (minNat y b)}
        {er :: Inspect r}.
    foreach (f :: NatLECat y x) ->
    foreach (q :: NatLECat b x) ->
    LTNat (minNat y b) y ->
    DichR b y ->
    SHom NatLECat x (NatTri x) (MkSObj eb ep) (MkSObj ec er)
natPiUnitBelow f q _ (DichLeR by) = case natDomSpec f of
    Reveal y Refl -> case natDomSpec q of
        Reveal b Refl -> case natStepSpec b y by of
            Reveal h1 Refl -> case natIdSpec b of
                Reveal idb Refl -> MkSHom (natPbPairSpec f q h1 idb) MkNatTri
natPiUnitBelow f _ lt (DichGtR yb) = case natDomSpec f of
    Reveal y Refl -> absurd (ltIrrefl (leLtTrans (leMinLower (leRefl y) (ltToLe yb)) lt))

{- | The counit of @f* ⊣ Π_f@ at @p : a -> y@: the first projection of
the pullback of @f@ and the identity of @x@ if @a = y@, else the second
projection of the pullback of @f@ and @f . p@.
-}
natPiCounit ::
    forall {y :: Nat} {x :: Nat} {t' :: SObj NatLECat x} {t'' :: SObj NatLECat y}.
    foreach (f :: NatLECat y x) ->
    foreach (t :: SObj NatLECat y) ->
    PiRel f t t' ->
    PullRel f t' t'' ->
    SHom NatLECat y (NatTri y) t'' t
natPiCounit f (MkSObj _ _) (MkPiTop Refl) MkPullRel = case natCodSpec f of
    Reveal x Refl -> case natIdSpec x of
        Reveal idx Refl -> MkSHom (natPbFstSpec f idx) MkNatTri
natPiCounit f (MkSObj _ (Reveal p Refl)) (MkPiBelow _) MkPullRel = case natCompSpec f p of
    Reveal fp Refl -> MkSHom (natPbSndSpec f fp) MkNatTri

{- | The adjunction @f* ⊣ Π_f@ along @f : y -> x@. 'SliceAdj' holds the
left adjoint @f*@ first, as for @Σ_f ⊣ f*@.
-}
natPiAdj ::
    forall {y :: Nat} {x :: Nat}.
    foreach (f :: NatLECat y x) ->
    SliceAdj NatLECat y x (NatTri y) (NatTri x) (PullRel f) (PiRel f)
natPiAdj f =
    MkSliceAdj
        (natPullFunctor f)
        (natPiFunctor f)
        (\s rp rq -> natPiUnit f s rp rq)
        (\t rq rp -> natPiCounit f t rq rp)
