{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Resource-semantics models that separate the substructural Hilbert tiers.

See Note [Resource semantics separate the substructural tiers].
-}
module Data.Logic.Hilbert.FiniteModels.Dependent (
    -- * Model 1: BCI
    AtomBCI,
    SemBCI,
    bciSound (..),
    noBCIDerivK (..),
    noBCIDerivW (..),

    -- * Model 2: BCK
    AtomBCK,
    SemBCK,
    bckSound (..),
    noBCKDerivW (..),

    -- * Model 3: BCIW
    AtomBCIW,
    SemBCIW,
    bciwSound (..),
    noBCIWDerivK (..),

    -- * Model 4: SK
    AtomSK,
    SemSK,
    skSound (..),
    noPeirceSK (..),
) where

import Data.Kind (Type)
import Data.Logic.Hilbert.Bracket.Dependent (HilbertBCI (..), HilbertBCIW (..), HilbertBCK (..), HilbertSK (..), SplitLin (..), SplitRel (..))
import Data.Logic.Hilbert.Dependent (Form (..))
import Data.Nat.Dependent (Nat (..), maxNat (..), plus (..))
import Data.Nat.Dependent.Properties (leRefl, plusAssoc, plusComm)
import Data.Nat.Order.Dependent (LE (..), addLe, leAddL, leTrans, maxNatLeL, maxNatLeR)
import Data.Type.Equality (sym, trans, (:~:) (Refl))
import Data.Type.Equality.Dependent (cong)
import Data.Void (Void, absurd)

{- Note [Resource semantics separate the substructural tiers]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Goal: show that K, W or Peirce's law has no closed derivation in a tier.

The axiom constructors of the tiers bind their formulas as erased type
variables. A proof cannot split on the value of such a formula. Hence a
finite truth table does not work, because soundness of an axiom needs a case
split on the values of its subformulas. A resource semantics avoids the split.
It interprets a formula as a type indexed by a retained stage (a Nat). The
interpretation is a closed type family on Form with a foreach right-hand
side, as RedSN in Data.Logic.SystemT.StrongNormalization.Dependent.
Each axiom is then a polymorphic program. Only arithmetic on stages is
proved, and the arithmetic uses retained Nat arguments.

A stage is a resource amount. A model has an operation on stages: plus
(models 1 and 2) or max (models 3 and 4). It also has a predicate for each
atom. The semantics of an arrow is

    sem (FArr a b) r = foreach r' -> D a r' -> D b (op r r')

and sem (FAtom n) r is the atom predicate. In the exact models (1 and 3),
D is sem. In the closed models (2 and 4),
D a r = foreach s -> LE r s -> sem a s. Closure makes every D monotone in
the stage by construction. A closed derivation has D a Zero. Modus ponens
applies the function at stage Zero, and op Zero Zero is Zero.

The four models:

  1. BCI, exact, plus. Atom 0 holds at stage 1 only. Atom 1 holds at stage
     2 only. K fails (a at 1, b at 1 needs a at 2). W fails.
  2. BCK, closed, plus. Atom 0 holds from stage 1. Atom 1 holds from stage
     2. K holds by monotonicity. W fails.
  3. BCIW, exact, max. Same atoms as model 1. W holds because max is
     idempotent. K fails: a at 1 and b at 2 need a at 2.
  4. SK, closed, max (the Goedel/Kripke chain). Atom 0 holds from stage 1.
     Atom 1 never holds. Then (p -> q) holds at no stage, so Peirce's law
     fails.

Wrapper data types for the arrow case are not strictly positive.
The totality checker rejects them (verdict non-positive-type). A closed
type family has no wrapper type.

Finite truth tables (Z/2, Lukasiewicz 3, Sugihara RM3, Goedel 3) were
the first plan of PLAN.md Slice 13a. We replaced them for the reason above.

References:
  * Urquhart, "Semantics for relevant logics", JSL 37 (1972): semilattice
    semantics for R->. Model 3 is of this kind.
  * Dosen, "Sequent systems and groupoid models", Studia Logica 47 (1988)
    and 48 (1989): monoid semantics for BCI and BCK. Models 1 and 2.
  * Kripke, "Semantical analysis of intuitionistic logic I" (1965):
    model 4.
  * Lean, paperlib, related results: contraction_not_derivable_fle and
    weakening_not_derivable_fle.
-}

--------------------------------------------------------------------------------
-- Model 1: BCI, exact, op = plus
--------------------------------------------------------------------------------

-- | Atom predicates of the BCI model.
type AtomBCI :: Nat -> Nat -> Type
type family AtomBCI n r where
    AtomBCI Zero r = r :~: Succ Zero
    AtomBCI (Succ _) r = r :~: Succ (Succ Zero)

-- | Resource semantics of a formula at a stage (BCI model).
type SemBCI :: Form -> Nat -> Type
type family SemBCI a r where
    SemBCI (FAtom n) r = AtomBCI n r
    SemBCI (FArr a b) r = foreach (r' :: Nat) -> SemBCI a r' -> SemBCI b (plus r r')

castBCI :: forall c m n. m :~: n -> SemBCI c m -> SemBCI c n
castBCI Refl x = x

swap3 :: foreach (r1 :: Nat) -> foreach (r2 :: Nat) -> foreach (r3 :: Nat) -> plus (plus r1 r3) r2 :~: plus (plus r1 r2) r3
swap3 r1 r2 r3 = trans (plusAssoc r1 r3 r2) (trans (cong (plus r1) (plusComm r3 r2)) (sym (plusAssoc r1 r2 r3)))

bB :: forall a b c. foreach (r1 :: Nat) -> SemBCI (FArr b c) r1 -> SemBCI (FArr (FArr a b) (FArr a c)) (plus Zero r1)
bB r1 f = \r2 g r3 x -> castBCI @c (sym (plusAssoc r1 r2 r3)) (f (plus r2 r3) (g r3 x))

cB :: forall a b c. foreach (r1 :: Nat) -> SemBCI (FArr a (FArr b c)) r1 -> SemBCI (FArr b (FArr a c)) (plus Zero r1)
cB r1 f = \r2 y r3 x -> castBCI @c (swap3 r1 r2 r3) (f r3 x r2 y)

iI :: forall a. foreach (r :: Nat) -> SemBCI a r -> SemBCI a (plus Zero r)
iI _ x = x

appBCI :: forall a b. SemBCI (FArr a b) Zero -> SemBCI a Zero -> SemBCI b Zero
appBCI f x = f Zero x

-- | Soundness of the BCI calculus in the BCI model.
bciSound :: HilbertBCI [] e a -> SemBCI a Zero
bciSound (HVarBCI v) = case v of {}
bciSound (HBBCI @_ @b @c @a _) = bB @a @b @c
bciSound (HCBCI @_ @a @b @c _) = cB @a @b @c
bciSound (HIBCI @_ @a _) = iI @a
bciSound (HAppBCI @_ @_ @_ @_ @a @b @_ SLNil f x) = appBCI @a @b (bciSound f) (bciSound x)

-- | The BCI calculus does not derive K.
noBCIDerivK :: HilbertBCI [] e (FArr (FAtom Zero) (FArr (FAtom (Succ Zero)) (FAtom Zero))) -> Void
noBCIDerivK d = useKBCI (bciSound d)

useKBCI :: SemBCI (FArr (FAtom Zero) (FArr (FAtom (Succ Zero)) (FAtom Zero))) Zero -> Void
useKBCI k = case k (Succ Zero) Refl (Succ (Succ Zero)) Refl of {}

wf2 :: foreach (s :: Nat) -> s :~: Succ Zero -> foreach (s' :: Nat) -> s' :~: Succ Zero -> plus (plus Zero s) s' :~: Succ (Succ Zero)
wf2 _ Refl _ Refl = Refl

-- | The BCI calculus does not derive W.
noBCIDerivW :: HilbertBCI [] e (FArr (FArr (FAtom Zero) (FArr (FAtom Zero) (FAtom (Succ Zero)))) (FArr (FAtom Zero) (FAtom (Succ Zero)))) -> Void
noBCIDerivW d = useWBCI (bciSound d)

useWBCI :: SemBCI (FArr (FArr (FAtom Zero) (FArr (FAtom Zero) (FAtom (Succ Zero)))) (FArr (FAtom Zero) (FAtom (Succ Zero)))) Zero -> Void
useWBCI sw = case sw Zero wf2 (Succ Zero) Refl of {}

--------------------------------------------------------------------------------
-- Model 2: BCK, closed, op = plus
--------------------------------------------------------------------------------

-- | Atom predicates of the BCK model (upward closed).
type AtomBCK :: Nat -> Nat -> Type
type family AtomBCK n r where
    AtomBCK Zero r = LE (Succ Zero) r
    AtomBCK (Succ _) r = LE (Succ (Succ Zero)) r

-- | Resource semantics of a formula at a stage (BCK model). The arrow clause contains the monotone closure.
type SemBCK :: Form -> Nat -> Type
type family SemBCK a r where
    SemBCK (FAtom n) r = AtomBCK n r
    SemBCK (FArr a b) r = foreach (r' :: Nat) -> (foreach (s :: Nat) -> LE r' s -> SemBCK a s) -> foreach (s' :: Nat) -> LE (plus r r') s' -> SemBCK b s'

leCastL :: m :~: n -> LE m w -> LE n w
leCastL Refl x = x

leAddRn :: foreach (u :: Nat) -> foreach (r :: Nat) -> LE u (plus u r)
leAddRn Zero _ = LEZero
leAddRn (Succ u) r = LESucc (leAddRn u r)

leBase :: foreach (s :: Nat) -> foreach (r1 :: Nat) -> foreach (r2 :: Nat) -> foreach (r3 :: Nat) -> foreach (u :: Nat) -> foreach (v :: Nat) -> foreach (w :: Nat) -> LE (plus s r1) u -> LE (plus u r2) v -> LE (plus v r3) w -> LE (plus (plus r1 r2) r3) w
leBase s r1 r2 r3 u v _ leu lev lew =
    leTrans
        (addLe (plus (plus s r1) r2) (addLe (plus s r1) (leAddL s r1) (leRefl r2)) (leRefl r3))
        (leTrans (addLe v (leTrans (addLe u leu (leRefl r2)) lev) (leRefl r3)) lew)

bClBCK :: forall a b c. foreach (s0 :: Nat) -> LE Zero s0 -> SemBCK (FArr (FArr b c) (FArr (FArr a b) (FArr a c))) s0
bClBCK s0 _ = \r1 f u leu r2 g v lev r3 x w lew -> f r1 (leRefl r1) (plus r2 r3) (g r2 (leRefl r2) r3 x) w (leCastL (plusAssoc r1 r2 r3) (leBase s0 r1 r2 r3 u v w leu lev lew))

cClBCK :: forall a b c. foreach (s0 :: Nat) -> LE Zero s0 -> SemBCK (FArr (FArr a (FArr b c)) (FArr b (FArr a c))) s0
cClBCK s0 _ = \r1 f u leu r2 y v lev r3 x w lew -> f r1 (leRefl r1) r3 x (plus r1 r3) (leRefl (plus r1 r3)) r2 y w (leCastL (swap3 r1 r3 r2) (leBase s0 r1 r2 r3 u v w leu lev lew))

kClBCK :: forall a b. foreach (s0 :: Nat) -> LE Zero s0 -> SemBCK (FArr a (FArr b a)) s0
kClBCK s0 _ = \r1 x u leu r2 _ w lew -> x w (leTrans (leTrans (leAddL s0 r1) leu) (leTrans (leAddRn u r2) lew))

appBCK :: forall a b. SemBCK (FArr a b) Zero -> (foreach (s :: Nat) -> LE Zero s -> SemBCK a s) -> foreach (s :: Nat) -> LE Zero s -> SemBCK b s
appBCK f x s le = f Zero x s le

-- | Soundness of the BCK calculus in the BCK model (stage 0 closure).
bckSound :: HilbertBCK [] e a -> foreach (s :: Nat) -> LE Zero s -> SemBCK a s
bckSound (HVarBCK v) _ _ = case v of {}
bckSound (HBBCK @_ @b @c @a) s le = bClBCK @a @b @c s le
bckSound (HCBCK @_ @a @b @c) s le = cClBCK @a @b @c s le
bckSound (HKBCK @_ @a @b) s le = kClBCK @a @b s le
bckSound (HAppBCK @_ @_ @_ @_ @a @b @_ SLNil f x) s le = appBCK @a @b (bckSound f Zero LEZero) (bckSound x) s le

wArgBCK :: foreach (s0 :: Nat) -> LE Zero s0 -> SemBCK (FArr (FAtom Zero) (FArr (FAtom Zero) (FAtom (Succ Zero)))) s0
wArgBCK s0 _ = \r1 x u leu r2 y _ lew ->
    leTrans
        (addLe r1 (x r1 (leRefl r1)) (y r2 (leRefl r2)))
        (leTrans (addLe (plus s0 r1) (leAddL s0 r1) (leRefl r2)) (leTrans (addLe u leu (leRefl r2)) lew))

oneBCK :: foreach (w :: Nat) -> LE (Succ Zero) w -> LE (Succ Zero) w
oneBCK _ le = le

noLE10 :: LE (Succ Zero) Zero -> Void
noLE10 le = case le of {}

noLE21 :: LE (Succ (Succ Zero)) (Succ Zero) -> Void
noLE21 (LESucc le) = noLE10 le

-- | The BCK calculus does not derive W.
noBCKDerivW :: HilbertBCK [] e (FArr (FArr (FAtom Zero) (FArr (FAtom Zero) (FAtom (Succ Zero)))) (FArr (FAtom Zero) (FAtom (Succ Zero)))) -> Void
noBCKDerivW d = useWBCK (bckSound d Zero LEZero)

useWBCK :: SemBCK (FArr (FArr (FAtom Zero) (FArr (FAtom Zero) (FAtom (Succ Zero)))) (FArr (FAtom Zero) (FAtom (Succ Zero)))) Zero -> Void
useWBCK sw = noLE21 (sw Zero wArgBCK Zero LEZero (Succ Zero) oneBCK (Succ Zero) (leRefl (Succ Zero)))

--------------------------------------------------------------------------------
-- Model 3: BCIW, exact, op = max
--------------------------------------------------------------------------------

maxZeroR :: foreach (m :: Nat) -> maxNat m Zero :~: m
maxZeroR Zero = Refl
maxZeroR (Succ _) = Refl

maxAssoc :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat) -> maxNat (maxNat m n) p :~: maxNat m (maxNat n p)
maxAssoc Zero _ _ = Refl
maxAssoc (Succ _) Zero _ = Refl
maxAssoc (Succ _) (Succ _) Zero = Refl
maxAssoc (Succ m) (Succ n) (Succ p) = cong Succ (maxAssoc m n p)

maxComm :: foreach (m :: Nat) -> foreach (n :: Nat) -> maxNat m n :~: maxNat n m
maxComm Zero n = sym (maxZeroR n)
maxComm (Succ _) Zero = Refl
maxComm (Succ m) (Succ n) = cong Succ (maxComm m n)

maxIdem :: foreach (m :: Nat) -> maxNat m m :~: m
maxIdem Zero = Refl
maxIdem (Succ m) = cong Succ (maxIdem m)

maxSwap :: foreach (r1 :: Nat) -> foreach (r2 :: Nat) -> foreach (r3 :: Nat) -> maxNat (maxNat r1 r3) r2 :~: maxNat (maxNat r1 r2) r3
maxSwap r1 r2 r3 = trans (maxAssoc r1 r3 r2) (trans (cong (maxNat r1) (maxComm r3 r2)) (sym (maxAssoc r1 r2 r3)))

-- | Atom predicates of the BCIW model.
type AtomBCIW :: Nat -> Nat -> Type
type family AtomBCIW n r where
    AtomBCIW Zero r = r :~: Succ Zero
    AtomBCIW (Succ _) r = r :~: Succ (Succ Zero)

-- | Resource semantics of a formula at a stage (BCIW model).
type SemBCIW :: Form -> Nat -> Type
type family SemBCIW a r where
    SemBCIW (FAtom n) r = AtomBCIW n r
    SemBCIW (FArr a b) r = foreach (r' :: Nat) -> SemBCIW a r' -> SemBCIW b (maxNat r r')

castBCIW :: forall c m n. m :~: n -> SemBCIW c m -> SemBCIW c n
castBCIW Refl x = x

bBW :: forall a b c. foreach (r1 :: Nat) -> SemBCIW (FArr b c) r1 -> SemBCIW (FArr (FArr a b) (FArr a c)) (maxNat Zero r1)
bBW r1 f = \r2 g r3 x -> castBCIW @c (sym (maxAssoc r1 r2 r3)) (f (maxNat r2 r3) (g r3 x))

cBW :: forall a b c. foreach (r1 :: Nat) -> SemBCIW (FArr a (FArr b c)) r1 -> SemBCIW (FArr b (FArr a c)) (maxNat Zero r1)
cBW r1 f = \r2 y r3 x -> castBCIW @c (maxSwap r1 r2 r3) (f r3 x r2 y)

iIW :: forall a. foreach (r :: Nat) -> SemBCIW a r -> SemBCIW a (maxNat Zero r)
iIW _ x = x

wWW :: forall a b. foreach (r1 :: Nat) -> SemBCIW (FArr a (FArr a b)) r1 -> SemBCIW (FArr a b) (maxNat Zero r1)
wWW r1 f = \r2 x -> castBCIW @b (trans (maxAssoc r1 r2 r2) (cong (maxNat r1) (maxIdem r2))) (f r2 x r2 x)

appBCIW :: forall a b. SemBCIW (FArr a b) Zero -> SemBCIW a Zero -> SemBCIW b Zero
appBCIW f x = f Zero x

-- | Soundness of the BCIW calculus in the BCIW model.
bciwSound :: HilbertBCIW [] e a -> SemBCIW a Zero
bciwSound (HVarBCIW v) = case v of {}
bciwSound (HBBCIW @_ @b @c @a _) = bBW @a @b @c
bciwSound (HCBCIW @_ @a @b @c _) = cBW @a @b @c
bciwSound (HIBCIW @_ @a _) = iIW @a
bciwSound (HWBCIW @_ @a @b _) = wWW @a @b
bciwSound (HAppBCIW @_ @_ @_ @_ @a @b @_ SRNil f x) = appBCIW @a @b (bciwSound f) (bciwSound x)

-- | The BCIW calculus does not derive K.
noBCIWDerivK :: HilbertBCIW [] e (FArr (FAtom Zero) (FArr (FAtom (Succ Zero)) (FAtom Zero))) -> Void
noBCIWDerivK d = useKBCIW (bciwSound d)

useKBCIW :: SemBCIW (FArr (FAtom Zero) (FArr (FAtom (Succ Zero)) (FAtom Zero))) Zero -> Void
useKBCIW k = case k (Succ Zero) Refl (Succ (Succ Zero)) Refl of {}

--------------------------------------------------------------------------------
-- Model 4: SK, closed, op = max
--------------------------------------------------------------------------------

-- | Atom predicates of the SK model.
type AtomSK :: Nat -> Nat -> Type
type family AtomSK n r where
    AtomSK Zero r = LE (Succ Zero) r
    AtomSK (Succ _) _ = Void

-- | Resource semantics of a formula at a stage (SK model). The arrow clause contains the monotone closure.
type SemSK :: Form -> Nat -> Type
type family SemSK a r where
    SemSK (FAtom n) r = AtomSK n r
    SemSK (FArr a b) r = foreach (r' :: Nat) -> (foreach (s :: Nat) -> LE r' s -> SemSK a s) -> foreach (s' :: Nat) -> LE (maxNat r r') s' -> SemSK b s'

maxLub :: foreach (a :: Nat) -> foreach (b :: Nat) -> LE a w -> LE b w -> LE (maxNat a b) w
maxLub Zero _ _ lb = lb
maxLub (Succ _) Zero la _ = la
maxLub (Succ a) (Succ b) (LESucc la) (LESucc lb) = LESucc (maxLub a b la lb)

lm1 :: foreach (s :: Nat) -> foreach (r1 :: Nat) -> foreach (r2 :: Nat) -> foreach (r3 :: Nat) -> foreach (u :: Nat) -> foreach (v :: Nat) -> foreach (w :: Nat) -> LE (maxNat s r1) u -> LE (maxNat u r2) v -> LE (maxNat v r3) w -> LE r1 w
lm1 s r1 r2 r3 u v _ leu lev lew = leTrans (leTrans (maxNatLeR s r1) leu) (leTrans (maxNatLeL u r2) (leTrans lev (leTrans (maxNatLeL v r3) lew)))

lm2 :: foreach (u :: Nat) -> foreach (r2 :: Nat) -> foreach (v :: Nat) -> foreach (r3 :: Nat) -> foreach (w :: Nat) -> LE (maxNat u r2) v -> LE (maxNat v r3) w -> LE r2 w
lm2 u r2 v r3 _ lev lew = leTrans (leTrans (maxNatLeR u r2) lev) (leTrans (maxNatLeL v r3) lew)

lm3 :: foreach (v :: Nat) -> foreach (r3 :: Nat) -> foreach (w :: Nat) -> LE (maxNat v r3) w -> LE r3 w
lm3 v r3 _ lew = leTrans (maxNatLeR v r3) lew

sClSK :: forall a b c. foreach (s0 :: Nat) -> LE Zero s0 -> SemSK (FArr (FArr a (FArr b c)) (FArr (FArr a b) (FArr a c))) s0
sClSK s0 _ = \r1 f u leu r2 g v lev r3 x w lew -> f r1 (leRefl r1) r3 x (maxNat r1 r3) (leRefl (maxNat r1 r3)) (maxNat r2 r3) (g r2 (leRefl r2) r3 x) w (maxLub (maxNat r1 r3) (maxNat r2 r3) (maxLub r1 r3 (lm1 s0 r1 r2 r3 u v w leu lev lew) (lm3 v r3 w lew)) (maxLub r2 r3 (lm2 u r2 v r3 w lev lew) (lm3 v r3 w lew)))

kClSK :: forall a b. foreach (s0 :: Nat) -> LE Zero s0 -> SemSK (FArr a (FArr b a)) s0
kClSK s0 _ = \r1 x u leu r2 _ w lew -> x w (leTrans (leTrans (maxNatLeR s0 r1) leu) (leTrans (maxNatLeL u r2) lew))

appSK :: forall a b. SemSK (FArr a b) Zero -> (foreach (s :: Nat) -> LE Zero s -> SemSK a s) -> foreach (s :: Nat) -> LE Zero s -> SemSK b s
appSK f x s le = f Zero x s le

-- | Soundness of the SK calculus in the SK model (stage 0 closure).
skSound :: HilbertSK [] e a -> foreach (s :: Nat) -> LE Zero s -> SemSK a s
skSound (HVarSK v) _ _ = case v of {}
skSound (HSSK @_ @a @b @c) s le = sClSK @a @b @c s le
skSound (HKSK @_ @a @b) s le = kClSK @a @b s le
skSound (HAppSK @_ @_ @a @b @_ f x) s le = appSK @a @b (skSound f Zero LEZero) (skSound x) s le

oneSK :: foreach (w :: Nat) -> LE (Succ Zero) w -> LE (Succ Zero) w
oneSK _ le = le

noPQ :: foreach (r1 :: Nat) -> (foreach (s :: Nat) -> LE r1 s -> SemSK (FArr (FAtom Zero) (FAtom (Succ Zero))) s) -> Void
noPQ r1 h = h r1 (leRefl r1) (Succ Zero) oneSK (maxNat r1 (Succ Zero)) (leRefl (maxNat r1 (Succ Zero)))

pArgSK :: foreach (s0 :: Nat) -> LE Zero s0 -> SemSK (FArr (FArr (FAtom Zero) (FAtom (Succ Zero))) (FAtom Zero)) s0
pArgSK _ _ = \r1 h _ _ -> absurd (noPQ r1 h)

-- | The SK calculus does not derive Peirce's law.
noPeirceSK :: HilbertSK [] e (FArr (FArr (FArr (FAtom Zero) (FAtom (Succ Zero))) (FAtom Zero)) (FAtom Zero)) -> Void
noPeirceSK d = usePeirceSK (skSound d Zero LEZero)

usePeirceSK :: SemSK (FArr (FArr (FArr (FAtom Zero) (FAtom (Succ Zero))) (FAtom Zero)) (FAtom Zero)) Zero -> Void
usePeirceSK sp = noLE10 (sp Zero pArgSK Zero LEZero)
