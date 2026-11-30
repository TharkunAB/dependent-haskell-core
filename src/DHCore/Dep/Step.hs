{-# LANGUAGE DependentTypes, NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Call-by-name reduction of the second kernel, with values and
determinism.

See Note [Reduction with expressions in types].
-}
module DHCore.Dep.Step (
    Value (..),
    LamValue (..),
    eqOffset (..),
    pushEqs (..),
    pushFields (..),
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
    VCon :: Value (ECon d i ts xs kos es)

-- | The values at function types.
type LamValue :: Expr -> Type
data LamValue e where
    LVLam :: LamValue (ELam a b)
    LVLamR :: LamValue (ELamR a b)
    LVTLam :: LamValue (ETLam k b)
    LVCoLam :: LamValue (ECoLam t1 t2 b)

{- Note [The push into a GADT constructor]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A cast @co : TCon d ts ~ TCon d ts'@ of a constructor @ECon d j ts xs kos
es@ moves into the constructor. The existential types @xs@ do not change,
because their kinds are closed. Slot @k@ of the constructor (Note
[Constructor telescopes] in "DHCore.Dep.Sig") has the coercion
@CoField j k xs co@ between its types at @ts ++ xs@ and at @ts' ++ xs@. So
a field becomes a cast of the field, and the coercion @c@ of an equation
@l ~ r@ becomes @Sym (CoField l) ; c ; CoField r@, as @cast_kpush_arg@ of
Pico does (section 5.9, Figure 5.14). NOTES.md explains why the kernel
keeps 'CoField' symbolic.
-}

-- | The slot of the first field: two slots for each equation.
eqOffset :: List Co -> Nat
eqOffset [] = Zero
eqOffset (_ : kos) = Succ (Succ (eqOffset kos))

{- | The equation coercions of a pushed constructor, from slot @k@ on. See
Note [The push into a GADT constructor].
-}
pushEqs :: Nat -> Co -> List Ty -> Nat -> List Co -> List Co
pushEqs _ _ _ _ [] = []
pushEqs j co xs k (c : kos) =
    CoTrans (CoSym (CoField j k xs co)) (CoTrans c (CoField j (Succ k) xs co)) : pushEqs j co xs (Succ (Succ k)) kos

-- | The fields of a pushed constructor: the field at slot @k@ is cast with @CoField j k xs co@.
pushFields :: Nat -> Co -> List Ty -> Nat -> List Expr -> List Expr
pushFields _ _ _ _ [] = []
pushFields j co xs k (e : es) = ECast e (CoField j k xs co) : pushFields j co xs (Succ k) es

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
            (ECast (ECon d j ts xs kos es) co)
            (ECon d j ts' xs (pushEqs j co xs Zero kos) (pushFields j co xs (eqOffset kos) es))
    SCase :: Lookup alts i alt -> Step sig (ECase (ECon d i ts xs kos es) r alts) (applyArgs (applyCos (applyTys alt xs) kos) es)
    SCaseScrut :: Step sig e e' -> Step sig (ECase e r alts) (ECase e' r alts)
    SCaseR :: Lookup alts j alt -> Step sig (ECaseR i (ECon d j [] [] [] es) co r alts) (ECoApp (applyArgs alt es) co)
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
