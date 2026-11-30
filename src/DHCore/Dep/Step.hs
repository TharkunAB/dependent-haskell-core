{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Call-by-name reduction of the second kernel, with values and
determinism.

See Note [Reduction with expressions in types].
-}
module DHCore.Dep.Step (
    Value (..),
    LamValue (..),
    pushKos (..),
    pushEs (..),
    pushKosOrd (..),
    pushEsOrd (..),
    applySlots (..),
    applyOrd (..),
    Step (..),
    StepsTo (..),
    valueNoStep (..),
    stepUnique (..),
) where

import DHCore.Dep.Ends
import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Reduction with expressions in types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The reduction is call by name, as in Pico (Eisenberg's thesis, section
5.7). A beta step, a @let@ and a @fix@ substitute the argument with
'termRepl': its 'reflect' at type positions, because any variable of an
index datatype type can occur in a type.

A cast does not step to its body in general, because a coercion that
contains 'CoStep' relates two different types. The cast steps are:

  * 'SCastCong': the body steps;
  * 'SCastLam': the body is a lambda value. A closed coercion from a
    function type relates equal types (consistency), so the cast can go;
  * 'SPush': the body is a constructor. The cast moves into the fields
    and the equation coercions ('CoField'), as in the rule @S_KPush@ of
    Pico (section 5.9). The target type arguments come from the coercion
    ('coRight'). See Note [The push into a GADT constructor].

A match on a cast scrutinee steps the scrutinee first, so the push rule
also covers @S_KPush@ for matches. A retained match keeps the index of its
alternatives and extends its coercion with 'CoStep' when its scrutinee
steps ('SCaseRScrut'); see Note [Retained matches] in "DHCore.Dep.Typing".
-}

-- | Closed values.
type Value :: Expr -> Type
data Value e where
    VLam :: Value (ELam a b)
    VLamR :: Value (ELamR a b)
    VTLam :: Value (ETLam k b)
    VCoLam :: Value (ECoLam t1 t2 b)
    VCon :: Value (ECon d i ts ord xs kos es)

-- | The values at function types.
type LamValue :: Expr -> Type
data LamValue e where
    LVLam :: LamValue (ELam a b)
    LVLamR :: LamValue (ELamR a b)
    LVTLam :: LamValue (ETLam k b)
    LVCoLam :: LamValue (ECoLam t1 t2 b)

{- Note [The push into a GADT constructor]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A cast @co : TCon d ts ~ TCon d ts'@ of a constructor @ECon d j ts ord xs
kos es@ moves into the constructor. The existential types @xs@ do not
change, because their kinds are closed. Slot type @k@ of the constructor
(Note [Constructor telescopes] in "DHCore.Dep.Sig") has the coercion
@CoField j k xs co@ between its types at @ts ++ xs@ and at @ts' ++ xs@. So
a field becomes a cast of the field, and the coercion @c@ of an equation
@l ~ r@ becomes @Sym (CoField l) ; c ; CoField r@, as @cast_kpush_arg@ of
Pico does (section 5.9, Figure 5.14). The walks 'pushKosOrd' and
'pushEsOrd' follow the tags @ord@ of the telescope, because @ECon@ gives
its coercions and fields in two lists. NOTES.md explains why the kernel
keeps 'CoField' symbolic.
-}

{- | The equation coercions of a pushed constructor: walk the telescope
from slot type @k@ on. See Note [The push into a GADT constructor].
-}
pushKos :: List Slot -> Nat -> Co -> List Ty -> Nat -> List Co -> List Expr -> List Co
pushKos [] _ _ _ _ _ _ = []
pushKos (SEx _ : slots) j co xs k kos es = pushKos slots j co xs k kos es
pushKos (SEq _ : slots) j co xs k (c : kos) es =
    CoTrans (CoSym (CoField j k xs co)) (CoTrans c (CoField j (Succ k) xs co)) : pushKos slots j co xs (Succ (Succ k)) kos es
pushKos (SEq _ : slots) j co xs k [] es = pushKos slots j co xs (Succ (Succ k)) [] es
pushKos (SField _ : slots) j co xs k kos (_ : es) = pushKos slots j co xs (Succ k) kos es
pushKos (SField _ : slots) j co xs k kos [] = pushKos slots j co xs (Succ k) kos []

{- | The fields of a pushed constructor: walk the telescope from slot type
@k@ on. The field at slot type @k@ is cast with @CoField j k xs co@.
-}
pushEs :: List Slot -> Nat -> Co -> List Ty -> Nat -> List Co -> List Expr -> List Expr
pushEs [] _ _ _ _ _ _ = []
pushEs (SEx _ : slots) j co xs k kos es = pushEs slots j co xs k kos es
pushEs (SEq _ : slots) j co xs k (_ : kos) es = pushEs slots j co xs (Succ (Succ k)) kos es
pushEs (SEq _ : slots) j co xs k [] es = pushEs slots j co xs (Succ (Succ k)) [] es
pushEs (SField _ : slots) j co xs k kos (e : es) = ECast e (CoField j k xs co) : pushEs slots j co xs (Succ k) kos es
pushEs (SField _ : slots) j co xs k kos [] = pushEs slots j co xs (Succ k) kos []

{- | Apply an alternative to the existential types, the equation coercions
and the fields of a construction, in telescope order.
-}
applySlots :: List Slot -> Expr -> List Ty -> List Co -> List Expr -> Expr
applySlots [] f _ _ _ = f
applySlots (SEx _ : slots) f (x : xs) kos es = applySlots slots (ETApp f x) xs kos es
applySlots (SEx _ : _) f [] _ _ = f
applySlots (SEq _ : slots) f xs (c : kos) es = applySlots slots (ECoApp f c) xs kos es
applySlots (SEq _ : _) f _ [] _ = f
applySlots (SField _ : slots) f xs kos (e : es) = applySlots slots (EApp f e) xs kos es
applySlots (SField _ : _) f _ _ [] = f

-- | 'pushKos' on the tags of a telescope. See 'SlotTag'.
pushKosOrd :: List SlotTag -> Nat -> Co -> List Ty -> Nat -> List Co -> List Expr -> List Co
pushKosOrd [] _ _ _ _ _ _ = []
pushKosOrd (TagTy : ord) j co xs k kos es = pushKosOrd ord j co xs k kos es
pushKosOrd (TagCo : ord) j co xs k (c : kos) es =
    CoTrans (CoSym (CoField j k xs co)) (CoTrans c (CoField j (Succ k) xs co)) : pushKosOrd ord j co xs (Succ (Succ k)) kos es
pushKosOrd (TagCo : ord) j co xs k [] es = pushKosOrd ord j co xs (Succ (Succ k)) [] es
pushKosOrd (TagTm : ord) j co xs k kos (_ : es) = pushKosOrd ord j co xs (Succ k) kos es
pushKosOrd (TagTm : ord) j co xs k kos [] = pushKosOrd ord j co xs (Succ k) kos []

-- | 'pushEs' on the tags of a telescope. See 'SlotTag'.
pushEsOrd :: List SlotTag -> Nat -> Co -> List Ty -> Nat -> List Co -> List Expr -> List Expr
pushEsOrd [] _ _ _ _ _ _ = []
pushEsOrd (TagTy : ord) j co xs k kos es = pushEsOrd ord j co xs k kos es
pushEsOrd (TagCo : ord) j co xs k (_ : kos) es = pushEsOrd ord j co xs (Succ (Succ k)) kos es
pushEsOrd (TagCo : ord) j co xs k [] es = pushEsOrd ord j co xs (Succ (Succ k)) [] es
pushEsOrd (TagTm : ord) j co xs k kos (e : es) = ECast e (CoField j k xs co) : pushEsOrd ord j co xs (Succ k) kos es
pushEsOrd (TagTm : ord) j co xs k kos [] = pushEsOrd ord j co xs (Succ k) kos []

-- | 'applySlots' on the tags of a telescope. See 'SlotTag'.
applyOrd :: List SlotTag -> Expr -> List Ty -> List Co -> List Expr -> Expr
applyOrd [] f _ _ _ = f
applyOrd (TagTy : ord) f (x : xs) kos es = applyOrd ord (ETApp f x) xs kos es
applyOrd (TagTy : _) f [] _ _ = f
applyOrd (TagCo : ord) f xs (c : kos) es = applyOrd ord (ECoApp f c) xs kos es
applyOrd (TagCo : _) f _ [] _ = f
applyOrd (TagTm : ord) f xs kos (e : es) = applyOrd ord (EApp f e) xs kos es
applyOrd (TagTm : _) f _ _ [] = f

-- | One call-by-name step. See Note [Reduction with expressions in types].
type Step :: Sig -> Expr -> Expr -> Type
data Step sig e e' where
    SBeta :: Step sig (EApp (ELam a b) e) (substE Zero (termRepl e) b)
    SBetaR :: Step sig (EApp (ELamR a b) e) (substE Zero (termRepl e) b)
    STBeta :: Step sig (ETApp (ETLam k b) t) (substE Zero (typeRepl t) b)
    SCoBeta :: Step sig (ECoApp (ECoLam t1 t2 b) co) (substE Zero (coerRepl co) b)
    SAppL :: Step sig f f' -> Step sig (EApp f e) (EApp f' e)
    STAppL :: Step sig e e' -> Step sig (ETApp e t) (ETApp e' t)
    SCoAppL :: Step sig f f' -> Step sig (ECoApp f co) (ECoApp f' co)
    SCastCong :: Step sig e e' -> Step sig (ECast e co) (ECast e' co)
    SCastLam :: LamValue v -> Step sig (ECast v co) v
    SPush ::
        coRight sig co :~: Just (TCon d ts') ->
        Step
            sig
            (ECast (ECon d j ts ord xs kos es) co)
            (ECon d j ts' ord xs (pushKosOrd ord j co xs Zero kos es) (pushEsOrd ord j co xs Zero kos es))
    SCase :: Lookup alts i alt -> Step sig (ECase (ECon d i ts ord xs kos es) r alts) (applyOrd ord alt xs kos es)
    SCaseScrut :: Step sig e e' -> Step sig (ECase e r alts) (ECase e' r alts)
    SCaseR :: Lookup alts j alt -> Step sig (ECaseR i (ECon d j [] ord [] [] es) co r alts) (ECoApp (applyOrd ord alt [] [] es) co)
    SCaseRScrut :: Step sig e e' -> Step sig (ECaseR i e co r alts) (ECaseR i e' (CoTrans co (CoStep e e')) r alts)
    SLet :: Step sig (ELet a e b) (substE Zero (termRepl e) b)
    SFix :: Step sig (EFix a e) (substE Zero (termRepl (EFix a e)) e)

-- | The reflexive and transitive closure of 'Step'.
type StepsTo :: Sig -> Expr -> Expr -> Type
data StepsTo sig e e' where
    StepsRefl :: StepsTo sig e e
    StepsCons :: Step sig e e1 -> StepsTo sig e1 e2 -> StepsTo sig e e2

-- | A value does not step.
valueNoStep :: Value e -> Step sig e e' -> a
valueNoStep VLam s = case s of {}
valueNoStep VLamR s = case s of {}
valueNoStep VTLam s = case s of {}
valueNoStep VCoLam s = case s of {}
valueNoStep VCon s = case s of {}

-- | A lambda value does not step.
lamNoStep :: LamValue e -> Step sig e e' -> a
lamNoStep LVLam s = case s of {}
lamNoStep LVLamR s = case s of {}
lamNoStep LVTLam s = case s of {}
lamNoStep LVCoLam s = case s of {}

-- | The step relation is deterministic.
stepUnique :: Step sig e e1 -> Step sig e e2 -> e1 :~: e2
stepUnique SBeta SBeta = Refl
stepUnique SBeta (SAppL s) = valueNoStep VLam s
stepUnique (SAppL s) SBeta = valueNoStep VLam s
stepUnique SBetaR SBetaR = Refl
stepUnique SBetaR (SAppL s) = valueNoStep VLamR s
stepUnique (SAppL s) SBetaR = valueNoStep VLamR s
stepUnique (SAppL s) (SAppL t) = case stepUnique s t of
    Refl -> Refl
stepUnique STBeta STBeta = Refl
stepUnique STBeta (STAppL s) = valueNoStep VTLam s
stepUnique (STAppL s) STBeta = valueNoStep VTLam s
stepUnique (STAppL s) (STAppL t) = case stepUnique s t of
    Refl -> Refl
stepUnique SCoBeta SCoBeta = Refl
stepUnique SCoBeta (SCoAppL s) = valueNoStep VCoLam s
stepUnique (SCoAppL s) SCoBeta = valueNoStep VCoLam s
stepUnique (SCoAppL s) (SCoAppL t) = case stepUnique s t of
    Refl -> Refl
stepUnique (SCastCong s) (SCastCong t) = case stepUnique s t of
    Refl -> Refl
stepUnique (SCastCong s) (SCastLam v) = lamNoStep v s
stepUnique (SCastLam v) (SCastCong s) = lamNoStep v s
stepUnique (SCastCong s) (SPush _) = valueNoStep VCon s
stepUnique (SPush _) (SCastCong s) = valueNoStep VCon s
stepUnique (SCastLam _) (SCastLam _) = Refl
stepUnique (SCastLam v) (SPush _) = case v of {}
stepUnique (SPush _) (SCastLam v) = case v of {}
stepUnique (SPush Refl) (SPush Refl) = Refl
stepUnique (SCase l) (SCase m) = case lookupUnique l m of
    Refl -> Refl
stepUnique (SCase _) (SCaseScrut s) = valueNoStep VCon s
stepUnique (SCaseScrut s) (SCase _) = valueNoStep VCon s
stepUnique (SCaseScrut s) (SCaseScrut t) = case stepUnique s t of
    Refl -> Refl
stepUnique (SCaseR l) (SCaseR m) = case lookupUnique l m of
    Refl -> Refl
stepUnique (SCaseR _) (SCaseRScrut s) = valueNoStep VCon s
stepUnique (SCaseRScrut s) (SCaseR _) = valueNoStep VCon s
stepUnique (SCaseRScrut s) (SCaseRScrut t) = case stepUnique s t of
    Refl -> Refl
stepUnique SLet SLet = Refl
stepUnique SFix SFix = Refl
