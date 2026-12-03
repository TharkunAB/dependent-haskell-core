{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Call-by-name reduction of the second kernel, with values and
determinism.

See Note [Reduction with expressions in types].
-}
module DHCore.Dep.Step (
    PackedWitness (..),
    witnessOfPack (..),
    pushedParts (..),
    Value (..),
    LamValue (..),
    CastRValue (..),
    PrimFieldReduction (..),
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
    Step (..),
    Star (..),
    StepsTo,
    valueNoStep (..),
    stepUnique (..),
) where

import DHCore.Dep.Ends
import DHCore.Dep.Fresh (Neq (..), neqIrrefl)
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Sig
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Reduction with expressions in types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The reduction is call by name, as in Pico (Eisenberg's thesis, section
5.7). A beta step, a @let@ and a @fix@ substitute the argument with
'termRepl': its 'reflect' at type positions, because any variable of an
index datatype type can occur in a type.

A cast does not step to its body in general, because a coercion that
contains 'CoStep' relates two different types. The nominal cast steps are:

  * 'SCastCong': the body steps;
  * 'SCastLam': the body is a lambda value. The nominal cast downgrades to
    a representational cast via 'RCoSub', which is a value ('CRVLam') and
    reuses the representational lambda-push rules on elimination;
  * 'SCastPack': the payload of a package is a value. The nominal cast
    becomes a representational cast on the whole package;
  * 'SCastCon': the body is a constructor and the coercion target is a
    spine headed by 'TCast' or 'TFam' ('IsCastSpine'). The nominal cast downgrades to
    a representational cast via 'RCoSub' ('CRVCast');
  * 'SCastNomR': the body is a representational-cast value. The nominal
    cast collapses into the representational cast via 'RCoSub';
  * 'SPush': the body is a constructor and the coercion target is a
    datatype spine ('IsConSpine'). The cast moves into the fields,
    dependent existentials, and equation coercions ('CoField'), as in the
    rule @S_KPush@ of Pico (section 5.9). The target type arguments come
    from the coercion ('coRight'). See Note [The push into a GADT
    constructor].

Representational casts ('ECastR') keep a value on lambdas ('CRVLam'), on
constructors whose target type is a different type constructor (a newtype,
'CRVNew'), and on constructors whose target type is a 'TCast'-headed spine
('CRVCast'), and on packages whose payload is a value ('CRVPack').
Nested representational casts compose ('SCastRTrans'), a cast
of a constructor targeting the same datatype pushes into its slots
('SPushRCon'), and elimination of a cast lambda pushes the cast through
the application ('SPushRApp', 'SPushRAppR', 'SPushRTApp', 'SPushRTAppK',
'SPushRTAppArr', 'SPushRCoApp').

A match on a cast scrutinee steps the scrutinee first, so the push rule
also covers @S_KPush@ for matches. A retained match keeps the index of its
alternatives and extends its coercion with 'CoStep' when its scrutinee
steps ('SCaseRScrut'); see Note [Retained matches] in "DHCore.Dep.Typing".
-}

{- Note [Repeated fields at an observed witness]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An ordinary case demands one occurrence of the package. At a package
value its actual witness can instantiate all the case alternatives.
A cast package supplies its witness at the target binder kind.

EObservedField retains the original package as the starting expression
for each captured payload. Its typing derivation records a trace from
the current occurrence to the known terminal package. Every step
advances that occurrence alone. At a value, determinism identifies
the terminal package and its witness. The field can then be released
at the instantiated schema. See DHCore.Dep.Trace.
-}

-- | The known witness of a concrete package WHNF, optionally behind a cast.
type PackedWitness :: Sig -> Expr -> Ty -> Ty -> Type
data PackedWitness sig p schema w where
    BareWitness :: Value sig e -> PackedWitness sig (EPack schema w e) schema w
    CastWitness :: Value sig e -> PackedWitness sig (ECastR (EPack (TExists f k1 b1) w e) co) (TExists h k2 b2) (PushedWitness f k1 b1 k2 w e co)

-- | Recover the witness carried by the observed package syntax.
witnessOfPack :: foreach (p :: Expr) (schema :: Ty) -> PackedWitness sig p schema w -> Is w
witnessOfPack (EPack _ w _) _ (BareWitness _) = Is w
witnessOfPack (ECastR (EPack (TExists f k1 b1) w e) co) (TExists _ k2 b2) (CastWitness _) = case pushedParts f k1 b1 k2 b2 w e co of Is2 w2 _ -> Is w2

-- | The values at function types.
type LamValue :: Expr -> Type
data LamValue e where
    LVLam :: LamValue (ELam a b)
    LVLamR :: LamValue (ELamR vis a b)
    LVTLam :: LamValue (ETLam k b)
    LVCoLam :: LamValue (ECoLam t1 t2 b)
    LVCoLamR :: LamValue (ECoLamR t1 t2 b)

-- | A representational cast that is itself a value (does not step).
type CastRValue :: Sig -> Expr -> RCo -> Type
data CastRValue sig v rco where
    CRVLam :: LamValue v -> CastRValue sig v rco
    CRVMatch :: CastRValue sig (EMatch m) rco
    CRVLit :: CastRValue sig (ELit l) rco
    CRVPack :: Value sig v -> CastRValue sig (EPack schema w v) rco
    CRVNew ::
        FieldsReady ELit ord es ->
        Neq d d' ->
        conEndOf (rcoRight sig rco) :~: IsConSpine d' ts' ->
        CastRValue sig (ECon d j ts ord xs kos es) rco
    CRVCast ::
        FieldsReady ELit ord es ->
        conEndOf (rcoRight sig rco) :~: IsCastSpine ->
        CastRValue sig (ECon d j ts ord xs kos es) rco

-- | A primitive field steps or removes the cast on an observed literal.
type PrimFieldReduction :: Sig -> Expr -> Expr -> Type
data PrimFieldReduction sig e e' where
    FieldReduces :: Step sig e e' -> PrimFieldReduction sig e e'
    FieldDropsCast :: PrimFieldReduction sig (ECastR (ELit l) r) (ELit l)

-- | Closed values.
type Value :: Sig -> Expr -> Type
data Value sig e where
    VLam :: Value sig (ELam a b)
    VLamR :: Value sig (ELamR vis a b)
    VTLam :: Value sig (ETLam k b)
    VCoLam :: Value sig (ECoLam t1 t2 b)
    VCoLamR :: Value sig (ECoLamR t1 t2 b)
    VLit :: Value sig (ELit l)
    VCon :: FieldsReady ELit ord es -> Value sig (ECon d i ts ord xs kos es)
    VMatch :: Value sig (EMatch m)
    VPack :: Value sig v -> Value sig (EPack schema w v)
    VCastR :: CastRValue sig v rco -> Value sig (ECastR v rco)

{- Note [The push into a GADT constructor]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A cast @co : TCon d ts ~ TCon d ts'@ of a constructor @ECon d j ts ord xs
kos es@ moves into the constructor. Each existential type of kind 'KType'
('TagTy') stays unchanged; each existential of a dependent term kind @KTy f@
('TagTyK') is cast with 'CoField' at its slot-type position @k@ ('pushXsOrd').
Slot type @k@ of the constructor (Note [Constructor telescopes] in
"DHCore.Dep.Sig") has the coercion @CoField j k xs kos es co@ between its
instantiated types at @ts@ and at @ts'@. So a field becomes a cast of the
field, and the coercion @c@ of an equation @l ~ r@ becomes @Sym (CoField l) ;
c ; CoField r@, as @cast_kpush_arg@ of Pico does (section 5.9, Figure 5.14).
The walks 'pushXsOrd', 'pushKosOrd' and 'pushEsOrd' follow the tags @ord@ of
the telescope, because @ECon@ gives its existentials, coercions and fields in
three lists. NOTES.md explains why the kernel keeps 'CoField' symbolic.

A representational cast @rco : TCon d ts ~R TCon d ts'@ pushes in the same
way ('pushXsOrdR', 'pushKosOrdR', 'pushEsOrdR'): dependent existentials and
equation coercions use nominal 'CoFieldR' (sound because existential kinds
and equation slots demand 'RNom') and fields use representational 'ECastR'
with 'RCoField'.
-}

{- | The existential types of a pushed constructor: walk the telescope from
slot type @k@ on. See Note [The push into a GADT constructor].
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
from slot type @k@ on. See Note [The push into a GADT constructor].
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

{- | Apply an alternative to the existential types, the equation coercions
and the fields of a construction, in telescope order.
-}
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

-- | One call-by-name step. See Note [Reduction with expressions in types].
type Step :: Sig -> Expr -> Expr -> Type
data Step sig e e' where
    SConField :: FieldStep ELit (PrimFieldReduction sig) ord es fs -> Step sig (ECon d i ts ord xs kos es) (ECon d i ts ord xs kos fs)
    SBeta :: Step sig (EApp (ELam a b) e) (substE Zero (termRepl e) b)
    SBetaR :: Step sig (EApp (ELamR vis a b) e) (substE Zero (termRepl e) b)
    STBeta :: Step sig (ETApp (ETLam k b) t) (substE Zero (typeRepl t) b)
    SCoBeta :: Step sig (ECoApp (ECoLam t1 t2 b) co) (substE Zero (coerRepl co) b)
    SCoBetaR :: Step sig (ECoAppR (ECoLamR t1 t2 b) co) (substE Zero (repRepl co) b)
    SAppL :: Step sig f f' -> Step sig (EApp f e) (EApp f' e)
    STAppL :: Step sig e e' -> Step sig (ETApp e t) (ETApp e' t)
    SCoAppL :: Step sig f f' -> Step sig (ECoApp f co) (ECoApp f' co)
    SCoAppLR :: Step sig f f' -> Step sig (ECoAppR f co) (ECoAppR f' co)
    SUnpack :: TypeRetKind k -> Step sig (EUnpack (TExists f k b) p r body) (openPackBody (THidden p) (EPrivateField (TExists f k b) p p) body)
    SSuspendScrut :: Step sig cur cur' -> Step sig (EPrivateField schema orig cur) (EPrivateField schema orig cur')
    SSuspendPack ::
        TypeRetKind k ->
        Value sig e ->
        Step
            sig
            (EPrivateField (TExists h k b) orig (EPack schema w e))
            (ECastR e (RCoReplay (instTy b w) (instTy b (THidden orig)) orig (EPack schema w e)))
    SSuspendCast ::
        TypeRetKind k ->
        Value sig e ->
        Step
            sig
            (EPrivateField (TExists h k b) orig (ECastR (EPack (TExists f k1 b1) w e) co))
            (ECastR (PushedPayload f k1 b1 k b w e co) (RCoReplay (instTy b (PushedWitness f k1 b1 k w e co)) (instTy b (THidden orig)) orig (ECastR (EPack (TExists f k1 b1) w e) co)))
    SObservedScrut :: Step sig p q -> Step sig (EObservedCase schema orig p r arms) (EObservedCase schema orig q r arms)
    SObservedPack ::
        Value sig e ->
        Step
            sig
            (EObservedCase schema orig (EPack declared w e) r arms)
            (ECase e r (openPackArms w (EObservedField schema orig (EPack declared w e)) arms))
    SObservedCast ::
        Value sig e ->
        Step
            sig
            (EObservedCase (TExists h k2 b2) orig (ECastR (EPack (TExists f k1 b1) w e) co) r arms)
            ( ECase
                (PushedPayload f k1 b1 k2 b2 w e co)
                r
                (openPackArms (PushedWitness f k1 b1 k2 w e co) (EObservedField (TExists h k2 b2) orig (ECastR (EPack (TExists f k1 b1) w e) co)) arms)
            )
    SObservedFieldScrut :: Step sig cur next -> Step sig (EObservedField schema cur terminal) (EObservedField schema next terminal)
    SObservedFieldPack :: Value sig e -> Step sig (EObservedField schema (EPack declared w e) terminal) e
    SObservedFieldCast ::
        Value sig e ->
        Step
            sig
            (EObservedField (TExists h k2 b2) (ECastR (EPack (TExists f k1 b1) w e) co) terminal)
            (PushedPayload f k1 b1 k2 b2 w e co)
    SNestedScrut :: Step sig p q -> Step sig (EUnpackNested schema p r arms) (EUnpackNested schema q r arms)
    SNestedPack ::
        Value sig e ->
        Step
            sig
            (EUnpackNested (TExists h k inner) (EPack declared w e) r arms)
            (EUnpackCase (instTy inner w) e r (substEs (Succ Zero) (shiftRepl Zero (typeRepl w)) arms))
    SNestedCast ::
        Value sig e ->
        Step
            sig
            (EUnpackNested (TExists h k2 inner) (ECastR (EPack (TExists f k1 b1) w e) co) r arms)
            (EUnpackCase (instTy inner (PushedWitness f k1 b1 k2 w e co)) (PushedPayload f k1 b1 k2 inner w e co) r (substEs (Succ Zero) (shiftRepl Zero (typeRepl (PushedWitness f k1 b1 k2 w e co))) arms))
    SOpenCaseScrut :: Step sig p p' -> Step sig (EUnpackCase schema p r arms) (EUnpackCase schema p' r arms)
    SOpenCasePack :: Value sig e -> Step sig (EUnpackCase schema (EPack declared w e) r arms) (ECase e r (substEs Zero (typeRepl w) arms))
    SOpenCaseCast ::
        Value sig e ->
        Step
            sig
            (EUnpackCase (TExists h k2 b2) (ECastR (EPack (TExists f k1 b1) w e) co) r arms)
            (ECase (PushedPayload f k1 b1 k2 b2 w e co) r (substEs Zero (typeRepl (PushedWitness f k1 b1 k2 w e co)) arms))
    SUnpackPack :: Step sig (EUnpackPack schema w payload body) (openPackBody w payload body)
    SPackCong :: Step sig e e' -> Step sig (EPack schema w e) (EPack schema w e')
    SCastCong :: Step sig e e' -> Step sig (ECast e co) (ECast e' co)
    SCastLam :: LamValue v -> Step sig (ECast v co) (ECastR v (RCoSub co))
    SCastMatch :: Step sig (ECast (EMatch m) co) (ECastR (EMatch m) (RCoSub co))
    SCastLit :: Step sig (ECast (ELit l) co) (ECastR (ELit l) (RCoSub co))
    SCastPack :: Value sig v -> Step sig (ECast (EPack schema w v) co) (ECastR (EPack schema w v) (RCoSub co))
    SCastCon ::
        FieldsReady ELit ord es ->
        conEndOf (coRight sig co) :~: IsCastSpine ->
        Step sig (ECast (ECon d j ts ord xs kos es) co) (ECastR (ECon d j ts ord xs kos es) (RCoSub co))
    SCastNomR :: CastRValue sig v rco -> Step sig (ECast (ECastR v rco) co) (ECastR v (RCoTrans rco (RCoSub co)))
    SPush ::
        FieldsReady ELit ord es ->
        conEndOf (coRight sig co) :~: IsConSpine d ts' ->
        Step
            sig
            (ECast (ECon d j ts ord xs kos es) co)
            ( ECon
                d
                j
                ts'
                ord
                (pushXsOrd ord j co xs Zero xs kos es)
                (pushKosOrd ord j co xs Zero kos es kos es)
                (pushEsOrd ord j co xs Zero kos es kos es)
            )
    SCastRCong :: Step sig e e' -> Step sig (ECastR e rco) (ECastR e' rco)
    SCastRTrans :: CastRValue sig v r1 -> Step sig (ECastR (ECastR v r1) r2) (ECastR v (RCoTrans r1 r2))
    SPushRCon ::
        FieldsReady ELit ord es ->
        conEndOf (rcoRight sig rco) :~: IsConSpine d ts' ->
        Step
            sig
            (ECastR (ECon d j ts ord xs kos es) rco)
            ( ECon
                d
                j
                ts'
                ord
                (pushXsOrdR ord j rco xs Zero xs kos es)
                (pushKosOrdR ord j rco xs Zero kos es kos es)
                (pushEsOrdR ord j rco xs Zero kos es kos es)
            )
    SPushRApp ::
        Step
            sig
            (EApp (ECastR (ELam a b) rco) e)
            (ECastR (EApp (ELam a b) (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e))
    SPushRAppR ::
        Step
            sig
            (EApp (ECastR (ELamR vis a b) rco) e)
            (ECastR (EApp (ELamR vis a b) (ECastR e (RCoSym (RCoFunDom rco)))) (RCoFunInst rco e))
    SPushRTApp ::
        Step
            sig
            (ETApp (ECastR (ETLam KType b) rco) t)
            (ECastR (ETApp (ETLam KType b) t) (RCoInst rco t))
    SPushRTAppK ::
        Step
            sig
            (ETApp (ECastR (ETLam (KTy a) b) rco) t)
            (ECastR (ETApp (ETLam (KTy a) b) (TTm (ECast (unreflect t) (CoSym (CoAllDom rco))))) (RCoInstK rco t))
    SPushRTAppArr ::
        Step
            sig
            (ETApp (ECastR (ETLam (KFun m k1 k2) b) rco) t)
            (ECastR (ETApp (ETLam (KFun m k1 k2) b) (TCast t rco)) (RCoInstArr rco t))
    SPushRCoApp ::
        Step
            sig
            (ECoApp (ECastR (ECoLam t1 t2 b) rco) co)
            (ECastR (ECoApp (ECoLam t1 t2 b) (CoTrans (CoCoArrL rco) (CoTrans co (CoSym (CoCoArrR rco))))) (RCoCoInst rco co))
    SPushRCoAppR ::
        Step
            sig
            (ECoAppR (ECastR (ECoLamR t1 t2 b) rco) co)
            (ECastR (ECoAppR (ECoLamR t1 t2 b) (RCoTrans (RCoRCoArrL rco) (RCoTrans co (RCoSym (RCoRCoArrR rco))))) (RCoRCoInst rco co))
    SCase :: FieldsReady ELit ord es -> Lookup alts i alt -> Step sig (ECase (ECon d i ts ord xs kos es) r alts) (applyOrd ord alt xs kos es)
    SCaseMatchScrut :: Step sig e e' -> Step sig (ECaseMatch e r m u) (ECaseMatch e' r m u)
    SCaseMatchM :: Step sig (ECaseMatch (EMatch Matchable) r m u) m
    SCaseMatchU :: Step sig (ECaseMatch (EMatch Unmatchable) r m u) u
    SCaseMatchCastM :: Step sig (ECaseMatch (ECastR (EMatch Matchable) rco) r m u) m
    SCaseMatchCastU :: Step sig (ECaseMatch (ECastR (EMatch Unmatchable) rco) r m u) u
    SCaseLitScrut :: Step sig e e' -> Step sig (ECaseLit e r ks arms def) (ECaseLit e' r ks arms def)
    SLitCase :: Step sig (ECaseLit (ELit l) r ks arms def) (substE Zero (termRepl (ELit l)) (branchAt (findLit l ks) arms def))
    SLitCaseCast :: Step sig (ECaseLit (ECastR (ELit l) rco) r ks arms def) (substE Zero (termRepl (ELit l)) (branchAt (findLit l ks) arms def))
    SCaseScrut :: Step sig e e' -> Step sig (ECase e r alts) (ECase e' r alts)
    SCaseR :: FieldsReady ELit ord es -> Lookup alts j alt -> Step sig (ECaseR i (ECon d j ts ord [] [] es) co r alts) (ECoApp (applyOrd ord alt [] [] es) co)
    SCaseRScrut :: Step sig e e' -> Step sig (ECaseR i e co r alts) (ECaseR i e' (CoTrans co (CoStep e e')) r alts)
    SLet :: Step sig (ELet a e b) (substE Zero (termRepl e) b)
    SFix :: Step sig (EFix a e) (substE Zero (termRepl (EFix a e)) e)

-- | The reflexive and transitive closure of 'Step'.
type StepsTo sig = Star (Step sig)

-- | A value does not step.
valueNoStep :: Value sig e -> Step sig e e' -> a
valueNoStep VMatch s = case s of {}
valueNoStep VLam s = case s of {}
valueNoStep VLamR s = case s of {}
valueNoStep VTLam s = case s of {}
valueNoStep VCoLam s = case s of {}
valueNoStep VCoLamR s = case s of {}
valueNoStep (VCon ready) (SConField s) = readyNoFieldStep literalNoReduction ready s
valueNoStep VLit s = case s of {}
valueNoStep (VPack vp) (SPackCong s) = valueNoStep vp s
valueNoStep (VCastR CRVMatch) (SCastRCong s) = case s of {}
valueNoStep (VCastR CRVLit) (SCastRCong s) = case s of {}
valueNoStep (VCastR (CRVPack vp)) (SCastRCong (SPackCong s)) = valueNoStep vp s
valueNoStep (VCastR (CRVLam lv)) (SCastRCong s) = lamNoStep lv s
valueNoStep (VCastR (CRVLam lv)) (SCastRTrans _) = case lv of {}
valueNoStep (VCastR (CRVLam lv)) (SPushRCon _ _) = case lv of {}
valueNoStep (VCastR (CRVNew ready _ _)) (SCastRCong s) = valueNoStep (VCon ready) s
valueNoStep (VCastR (CRVNew _ neq eq1)) (SPushRCon _ eq2) = case eq1 of
    Refl -> case eq2 of
        Refl -> neqIrrefl neq
valueNoStep (VCastR (CRVCast ready _)) (SCastRCong s) = valueNoStep (VCon ready) s
valueNoStep (VCastR (CRVCast _ eq1)) (SPushRCon _ eq2) = case eq1 of
    Refl -> case eq2 of {}

-- | A stored literal does not take a field step.
literalNoReduction :: PrimFieldReduction sig (ELit l) e -> a
literalNoReduction (FieldReduces s) = case s of {}

-- | An observed cast is already a value in the ordinary term semantics.
fieldReductionUnique :: PrimFieldReduction sig e a -> PrimFieldReduction sig e b -> a :~: b
fieldReductionUnique (FieldReduces s) (FieldReduces t) = stepUnique s t
fieldReductionUnique (FieldReduces s) FieldDropsCast = valueNoStep (VCastR CRVLit) s
fieldReductionUnique FieldDropsCast (FieldReduces s) = valueNoStep (VCastR CRVLit) s
fieldReductionUnique FieldDropsCast FieldDropsCast = Refl

-- | A lambda value does not step.
lamNoStep :: LamValue e -> Step sig e e' -> a
lamNoStep LVLam s = case s of {}
lamNoStep LVLamR s = case s of {}
lamNoStep LVTLam s = case s of {}
lamNoStep LVCoLam s = case s of {}
lamNoStep LVCoLamR s = case s of {}

-- | The step relation is deterministic.
stepUnique :: Step sig e e1 -> Step sig e e2 -> e1 :~: e2
stepUnique (SConField s) (SConField t) = case fieldStepUnique literalNoReduction fieldReductionUnique s t of Refl -> Refl
stepUnique SBeta SBeta = Refl
stepUnique SBeta (SAppL s) = valueNoStep VLam s
stepUnique (SAppL s) SBeta = valueNoStep VLam s
stepUnique SBetaR SBetaR = Refl
stepUnique SBetaR (SAppL s) = valueNoStep VLamR s
stepUnique (SAppL s) SBetaR = valueNoStep VLamR s
stepUnique SPushRApp SPushRApp = Refl
stepUnique SPushRApp (SAppL s) = valueNoStep (VCastR (CRVLam LVLam)) s
stepUnique (SAppL s) SPushRApp = valueNoStep (VCastR (CRVLam LVLam)) s
stepUnique SPushRAppR SPushRAppR = Refl
stepUnique SPushRAppR (SAppL s) = valueNoStep (VCastR (CRVLam LVLamR)) s
stepUnique (SAppL s) SPushRAppR = valueNoStep (VCastR (CRVLam LVLamR)) s
stepUnique (SAppL s) (SAppL t) = case stepUnique s t of
    Refl -> Refl
stepUnique STBeta STBeta = Refl
stepUnique STBeta (STAppL s) = valueNoStep VTLam s
stepUnique (STAppL s) STBeta = valueNoStep VTLam s
stepUnique SPushRTApp SPushRTApp = Refl
stepUnique SPushRTApp (STAppL s) = valueNoStep (VCastR (CRVLam LVTLam)) s
stepUnique (STAppL s) SPushRTApp = valueNoStep (VCastR (CRVLam LVTLam)) s
stepUnique SPushRTAppK SPushRTAppK = Refl
stepUnique SPushRTAppK (STAppL s) = valueNoStep (VCastR (CRVLam LVTLam)) s
stepUnique (STAppL s) SPushRTAppK = valueNoStep (VCastR (CRVLam LVTLam)) s
stepUnique SPushRTAppArr SPushRTAppArr = Refl
stepUnique SPushRTAppArr (STAppL s) = valueNoStep (VCastR (CRVLam LVTLam)) s
stepUnique (STAppL s) SPushRTAppArr = valueNoStep (VCastR (CRVLam LVTLam)) s
stepUnique (STAppL s) (STAppL t) = case stepUnique s t of
    Refl -> Refl
stepUnique SCoBeta SCoBeta = Refl
stepUnique SCoBetaR SCoBetaR = Refl
stepUnique SCoBeta (SCoAppL s) = valueNoStep VCoLam s
stepUnique SCoBetaR (SCoAppLR s) = valueNoStep VCoLamR s
stepUnique (SCoAppL s) SCoBeta = valueNoStep VCoLam s
stepUnique (SCoAppLR s) SCoBetaR = valueNoStep VCoLamR s
stepUnique SPushRCoApp SPushRCoApp = Refl
stepUnique SPushRCoAppR SPushRCoAppR = Refl
stepUnique SPushRCoApp (SCoAppL s) = valueNoStep (VCastR (CRVLam LVCoLam)) s
stepUnique SPushRCoAppR (SCoAppLR s) = valueNoStep (VCastR (CRVLam LVCoLamR)) s
stepUnique (SCoAppL s) SPushRCoApp = valueNoStep (VCastR (CRVLam LVCoLam)) s
stepUnique (SCoAppLR s) SPushRCoAppR = valueNoStep (VCastR (CRVLam LVCoLamR)) s
stepUnique (SCoAppL s) (SCoAppL t) = case stepUnique s t of
    Refl -> Refl
stepUnique (SCoAppLR s) (SCoAppLR t) = case stepUnique s t of
    Refl -> Refl
stepUnique (SUnpack _) (SUnpack _) = Refl
stepUnique (SSuspendScrut s) (SSuspendScrut t) = case stepUnique s t of Refl -> Refl
stepUnique (SSuspendPack _ _) (SSuspendPack _ _) = Refl
stepUnique (SSuspendCast _ _) (SSuspendCast _ _) = Refl
stepUnique (SSuspendScrut s) (SSuspendPack _ v) = valueNoStep (VPack v) s
stepUnique (SSuspendPack _ v) (SSuspendScrut s) = valueNoStep (VPack v) s
stepUnique (SSuspendScrut s) (SSuspendCast _ v) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SSuspendCast _ v) (SSuspendScrut s) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SObservedScrut s) (SObservedScrut t) = case stepUnique s t of Refl -> Refl
stepUnique (SObservedFieldScrut s) (SObservedFieldScrut t) = case stepUnique s t of Refl -> Refl
stepUnique (SNestedScrut s) (SNestedScrut t) = case stepUnique s t of Refl -> Refl
stepUnique (SOpenCaseScrut s) (SOpenCaseScrut t) = case stepUnique s t of Refl -> Refl
stepUnique (SObservedPack _) (SObservedPack _) = Refl
stepUnique (SObservedFieldPack _) (SObservedFieldPack _) = Refl
stepUnique (SNestedPack _) (SNestedPack _) = Refl
stepUnique (SOpenCasePack _) (SOpenCasePack _) = Refl
stepUnique (SObservedCast _) (SObservedCast _) = Refl
stepUnique (SObservedFieldCast _) (SObservedFieldCast _) = Refl
stepUnique (SNestedCast _) (SNestedCast _) = Refl
stepUnique (SOpenCaseCast _) (SOpenCaseCast _) = Refl
stepUnique (SObservedScrut s) (SObservedPack v) = valueNoStep (VPack v) s
stepUnique (SObservedFieldScrut s) (SObservedFieldPack v) = valueNoStep (VPack v) s
stepUnique (SNestedScrut s) (SNestedPack v) = valueNoStep (VPack v) s
stepUnique (SOpenCaseScrut s) (SOpenCasePack v) = valueNoStep (VPack v) s
stepUnique (SObservedPack v) (SObservedScrut s) = valueNoStep (VPack v) s
stepUnique (SObservedFieldPack v) (SObservedFieldScrut s) = valueNoStep (VPack v) s
stepUnique (SNestedPack v) (SNestedScrut s) = valueNoStep (VPack v) s
stepUnique (SOpenCasePack v) (SOpenCaseScrut s) = valueNoStep (VPack v) s
stepUnique (SObservedScrut s) (SObservedCast v) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SObservedFieldScrut s) (SObservedFieldCast v) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SNestedScrut s) (SNestedCast v) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SOpenCaseScrut s) (SOpenCaseCast v) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SObservedCast v) (SObservedScrut s) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SObservedFieldCast v) (SObservedFieldScrut s) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SNestedCast v) (SNestedScrut s) = valueNoStep (VCastR (CRVPack v)) s
stepUnique (SOpenCaseCast v) (SOpenCaseScrut s) = valueNoStep (VCastR (CRVPack v)) s
stepUnique SUnpackPack SUnpackPack = Refl
stepUnique (SPackCong s) (SPackCong t) = case stepUnique s t of
    Refl -> Refl
stepUnique SCastMatch SCastMatch = Refl
stepUnique SCastMatch (SCastCong s) = case s of {}
stepUnique (SCastCong s) SCastMatch = case s of {}
stepUnique SCastMatch (SCastLam l) = case l of {}
stepUnique (SCastLam l) SCastMatch = case l of {}
stepUnique SCastLit SCastLit = Refl
stepUnique SCastLit (SCastCong s) = case s of {}
stepUnique (SCastCong s) SCastLit = case s of {}
stepUnique SCastLit (SCastLam l) = case l of {}
stepUnique (SCastLam l) SCastLit = case l of {}
stepUnique (SCastPack _) (SCastPack _) = Refl
stepUnique (SCastPack vp) (SCastCong s) = valueNoStep (VPack vp) s
stepUnique (SCastCong s) (SCastPack vp) = valueNoStep (VPack vp) s
stepUnique (SCastPack _) (SCastLam lv) = case lv of {}
stepUnique (SCastLam lv) (SCastPack _) = case lv of {}
stepUnique (SCastCong s) (SCastCong t) = case stepUnique s t of
    Refl -> Refl
stepUnique (SCastCong s) (SCastLam v) = lamNoStep v s
stepUnique (SCastLam v) (SCastCong s) = lamNoStep v s
stepUnique (SCastCong s) (SCastCon ready _) = valueNoStep (VCon ready) s
stepUnique (SCastCon ready _) (SCastCong s) = valueNoStep (VCon ready) s
stepUnique (SCastCong s) (SCastNomR crv) = valueNoStep (VCastR crv) s
stepUnique (SCastNomR crv) (SCastCong s) = valueNoStep (VCastR crv) s
stepUnique (SCastCong s) (SPush ready _) = valueNoStep (VCon ready) s
stepUnique (SPush ready _) (SCastCong s) = valueNoStep (VCon ready) s
stepUnique (SCastLam _) (SCastLam _) = Refl
stepUnique (SCastLam v) (SCastCon _ _) = case v of {}
stepUnique (SCastCon _ _) (SCastLam v) = case v of {}
stepUnique (SCastLam v) (SCastNomR _) = case v of {}
stepUnique (SCastNomR _) (SCastLam v) = case v of {}
stepUnique (SCastLam v) (SPush _ _) = case v of {}
stepUnique (SPush _ _) (SCastLam v) = case v of {}
stepUnique (SCastCon _ _) (SCastCon _ _) = Refl
stepUnique (SCastCon _ eq1) (SPush _ eq2) = case eq1 of
    Refl -> case eq2 of {}
stepUnique (SPush _ eq1) (SCastCon _ eq2) = case eq1 of
    Refl -> case eq2 of {}
stepUnique (SCastNomR _) (SCastNomR _) = Refl
stepUnique (SPush _ Refl) (SPush _ Refl) = Refl
stepUnique (SCastRCong s) (SCastRCong t) = case stepUnique s t of
    Refl -> Refl
stepUnique (SCastRCong s) (SCastRTrans crv) = valueNoStep (VCastR crv) s
stepUnique (SCastRTrans crv) (SCastRCong s) = valueNoStep (VCastR crv) s
stepUnique (SCastRCong s) (SPushRCon ready _) = valueNoStep (VCon ready) s
stepUnique (SPushRCon ready _) (SCastRCong s) = valueNoStep (VCon ready) s
stepUnique (SCastRTrans _) (SCastRTrans _) = Refl
stepUnique (SPushRCon _ Refl) (SPushRCon _ Refl) = Refl
stepUnique SCaseMatchM SCaseMatchM = Refl
stepUnique SCaseMatchM (SCaseMatchScrut s) = valueNoStep VMatch s
stepUnique (SCaseMatchScrut s) SCaseMatchM = valueNoStep VMatch s
stepUnique SCaseMatchU SCaseMatchU = Refl
stepUnique SCaseMatchU (SCaseMatchScrut s) = valueNoStep VMatch s
stepUnique (SCaseMatchScrut s) SCaseMatchU = valueNoStep VMatch s
stepUnique SCaseMatchCastM SCaseMatchCastM = Refl
stepUnique SCaseMatchCastM (SCaseMatchScrut s) = valueNoStep (VCastR CRVMatch) s
stepUnique (SCaseMatchScrut s) SCaseMatchCastM = valueNoStep (VCastR CRVMatch) s
stepUnique SCaseMatchCastU SCaseMatchCastU = Refl
stepUnique SCaseMatchCastU (SCaseMatchScrut s) = valueNoStep (VCastR CRVMatch) s
stepUnique (SCaseMatchScrut s) SCaseMatchCastU = valueNoStep (VCastR CRVMatch) s
stepUnique (SCaseMatchScrut s) (SCaseMatchScrut t) = case stepUnique s t of Refl -> Refl
stepUnique SLitCase SLitCase = Refl
stepUnique SLitCaseCast SLitCaseCast = Refl
stepUnique SLitCase (SCaseLitScrut s) = valueNoStep VLit s
stepUnique (SCaseLitScrut s) SLitCase = valueNoStep VLit s
stepUnique SLitCaseCast (SCaseLitScrut s) = valueNoStep (VCastR CRVLit) s
stepUnique (SCaseLitScrut s) SLitCaseCast = valueNoStep (VCastR CRVLit) s
stepUnique (SCaseLitScrut s) (SCaseLitScrut t) = case stepUnique s t of Refl -> Refl
stepUnique (SCase _ l) (SCase _ m) = case lookupUnique l m of
    Refl -> Refl
stepUnique (SCase ready _) (SCaseScrut s) = valueNoStep (VCon ready) s
stepUnique (SCaseScrut s) (SCase ready _) = valueNoStep (VCon ready) s
stepUnique (SCaseScrut s) (SCaseScrut t) = case stepUnique s t of
    Refl -> Refl
stepUnique (SCaseR _ l) (SCaseR _ m) = case lookupUnique l m of
    Refl -> Refl
stepUnique (SCaseR ready _) (SCaseRScrut s) = valueNoStep (VCon ready) s
stepUnique (SCaseRScrut s) (SCaseR ready _) = valueNoStep (VCon ready) s
stepUnique (SCaseRScrut s) (SCaseRScrut t) = case stepUnique s t of
    Refl -> Refl
stepUnique SLet SLet = Refl
stepUnique SFix SFix = Refl

-- | Compute both erased arguments of a pushed known package.
pushedParts ::
    foreach (f :: ExistsFlag) (k1 :: Kind) (b1 :: Ty) (k2 :: Kind) (b2 :: Ty) (w :: Ty) (e :: Expr) (co :: RCo) ->
    Is2 (PushedWitness f k1 b1 k2 w e co) (PushedPayload f k1 b1 k2 b2 w e co)
pushedParts f k1 b1 k2 b2 w e co =
    let pkg = EPack (TExists f k1 b1) w e
        marker = RCoPackPush (TAll (TTm (EMatch Unmatchable)) k1 TMatchability) (TAll (TTm (EMatch Unmatchable)) k2 TMatchability) pkg co
        w2 = adjustPackWitness k2 w marker
     in Is2 w2 (ECastR e (RCoPackPush (instTy b1 w) (instTy b2 w2) pkg co))
