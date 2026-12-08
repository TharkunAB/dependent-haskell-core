{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Vector substitution across all seven judgments of the second kernel
(Eisenberg's thesis, Appendix C, Lemma C.37):

  * Uniform entry-telescope vector substitution 'VecSubstOk' built directly on
    "DHCore.Dep.Subst".'DHCore.Dep.Subst.Hit' (covering all six context entry
    forms: 'EType', 'ETerm', 'ERet', 'ECoer', 'ECoerR', and 'ETypeR');
  * Lemma C.37 across all seven judgments with an arbitrary suffix context
    @loc@ above the substituted telescope @delta@:
      1. 'vecSubstWfKind' ('WfKind');
      2. 'vecSubstKindThm' ('HasKind');
      3. 'vecSubstType' ('HasType');
      4. 'vecSubstCoThm' ('CoHas');
      5. 'vecSubstRCoThm' ('RCoHas');
      6. 'vecSubstWfCtx' ('WfCtx');
      7. 'vecSubstStep' ('Step');
  * Empty-suffix specializations ('vecSubstWfKind0' .. 'vecSubstStep0');
  * Bridges from both heterogeneous quantifier vectors ('teleVecToSubst') and
    mixed expression-spine vectors ('exprTeleVecToSubst').

See Note [Iterated vector substitution across all seven judgments].
-}
module DHCore.Dep.AppendixC.VecSubst (
    -- * Substitution items, entry telescopes, and iterated vector substitution
    SubItem (..),
    subItemRepl (..),
    substEntryTele (..),
    lenSubstEntryTele (..),
    extendTeleCtx (..),
    extendTeleCtxAppend (..),
    lenExtendTeleCtx (..),
    substCtxLocal (..),
    substCtxAt (..),
    lenSubstCtxAt (..),
    vecSubstCtx (..),
    vecSubstKind (..),
    vecSubstTy (..),
    vecSubstCo (..),
    vecSubstRCo (..),
    vecSubstE (..),
    VecSubstOk (..),
    lenSubItems (..),
    vecSubstLen (..),

    -- * Lifted head substitution helper
    liftSubLocal (..),
    vecSubstHeadSub (..),

    -- * Lemma C.37 (Vector substitution across all seven judgments)
    vecSubstWfKind (..),
    vecSubstKindThm (..),
    vecSubstType (..),
    vecSubstCoThm (..),
    vecSubstRCoThm (..),
    vecSubstWfCtx (..),
    vecSubstStep (..),

    -- * Empty-suffix corollaries (loc = [])
    vecSubstWfKind0 (..),
    vecSubstKind0 (..),
    vecSubstType0 (..),
    vecSubstCo0 (..),
    vecSubstRCo0 (..),
    vecSubstWfCtx0 (..),
    vecSubstStep0 (..),

    -- * Bridges from TeleVecOk and ExprTeleVecOk
    teleEntryToCtxEntry (..),
    teleToCtxEntries (..),
    teleValToSubItem (..),
    teleValsToSubItems (..),
    teleVecToSubst (..),
    exprTeleToCtxEntries (..),
    exprArgToSubItemOpt (..),
    exprTeleArgsToSubItems (..),
    exprTeleVecToSubst (..),
) where

import DHCore.Dep.AppendixC.AppSpine (
    ExprArg (..),
    ExprTeleEntry (..),
    ExprTeleVecOk (..),
    substExprTele (..),
 )
import DHCore.Dep.AppendixC.ContextLemmas (wfCtxSubst)
import DHCore.Dep.AppendixC.SubcontextLookup (shiftEntryN (..))
import DHCore.Dep.AppendixC.Telescopes (
    TeleEntry (..),
    TeleVal (..),
    TeleVecOk (..),
    appendCtx (..),
    substTele (..),
 )
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.LocalContext (WfCtx)
import DHCore.Dep.Params (addNatSuccR, addNatZeroR, shiftReplNCoh)
import DHCore.Dep.Step (Step)
import DHCore.Dep.Subst (
    Hit (..),
    SubstAt (..),
    coSubst,
    kindSubst,
    rcoSubst,
    stepSubst,
    tySubst,
    under,
    wfKindSubst,
 )
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo,
    Repl,
    TermMode (..),
    Ty (..),
    addNat (..),
    coerRepl (..),
    cohEvidence (..),
    repRepl (..),
    shiftEN (..),
    shiftEvidenceN (..),
    shiftRepl (..),
    shiftReplN (..),
    substCo (..),
    substE (..),
    substKind (..),
    substRCo (..),
    substTy (..),
    termRepl (..),
    typeRepl (..),
    unreflect (..),
 )
import DHCore.Dep.Typing (
    CoHas,
    Entry (..),
    HasKind,
    HasType,
    RCoHas,
    Sig,
    WfKind,
    lenCtx (..),
    substEntry (..),
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Iterated vector substitution across all seven judgments]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Eisenberg's thesis (Appendix C, Lemma C.37, page 229) proves vector
substitution for @Sigma; G, Delta, G' |- J@ from @Sigma; G |- psi : Delta@ by
induction on the source-order telescope @Delta@, applying single-variable
substitution (Lemmas C.35 and C.36) to the outermost binder of @Delta@ at each
step.

In our kernel:

  * A source-order telescope @delta = [h_0, ..., h_{n-1}]@ extends ambient
    context @g@ as @extendTeleCtx g delta@, and sits below an innermost-first
    suffix context @loc@ as @appendCtx loc (extendTeleCtx g delta)@.
  * 'VecSubstOk' checks a list of coherent replacement items 'SubItem' against
    @delta@ using "DHCore.Dep.Subst".'Hit', covering all six context entry
    forms ('EType', 'ETerm', 'ERet', 'ECoer', 'ECoerR', and 'ETypeR') without
    needing finite-scope side conditions.
  * 'vecSubstHeadSub' builds the single lifted 'SubstAt' derivation for the
    outermost entry @h_0@ once, so all seven judgment theorems
    ('vecSubstWfKind', 'vecSubstKindThm', 'vecSubstType', 'vecSubstCoThm',
    'vecSubstRCoThm', 'vecSubstWfCtx', and 'vecSubstStep') discharge directly
    from "DHCore.Dep.Subst" and "DHCore.Dep.AppendixC.ContextLemmas".
-}

--------------------------------------------------------------------------------
-- Part 1: Substitution items, entry telescopes, and context arithmetic
--------------------------------------------------------------------------------

-- | One coherent substitution replacement @(k0, e0)@ matching 'Hit'.
data SubItem = MkSubItem RArg Expr
    deriving (Eq, Show)

-- | Replacement triple carried by a 'SubItem'.
subItemRepl :: SubItem -> Repl
subItemRepl (MkSubItem k0 e0) = cohEvidence k0 e0

-- | Substitute at position @c@ into a source-order entry telescope.
substEntryTele :: Nat -> Repl -> List Entry -> List Entry
substEntryTele _ _ [] = []
substEntryTele c s (h : ds) = substEntry c s h : substEntryTele (Succ c) (shiftRepl Zero s) ds

-- | 'substEntryTele' preserves telescope length.
lenSubstEntryTele ::
    foreach (c :: Nat) (s :: Repl) (ds :: List Entry) ->
    lenCtx (substEntryTele c s ds) :~: lenCtx ds
lenSubstEntryTele _ _ [] = Refl
lenSubstEntryTele c s (_ : ds) = case lenSubstEntryTele (Succ c) (shiftRepl Zero s) ds of
    Refl -> Refl

-- | Extend ambient context @g@ with a source-order telescope @delta@ (outermost binder first).
extendTeleCtx :: List Entry -> List Entry -> List Entry
extendTeleCtx g [] = g
extendTeleCtx g (h : ds) = extendTeleCtx (h : g) ds

-- | Associativity of 'appendCtx'.
appendCtxAssoc ::
    foreach (g1 :: List Entry) (g2 :: List Entry) (g3 :: List Entry) ->
    appendCtx (appendCtx g1 g2) g3 :~: appendCtx g1 (appendCtx g2 g3)
appendCtxAssoc [] _ _ = Refl
appendCtxAssoc (_ : g1) g2 g3 = case appendCtxAssoc g1 g2 g3 of
    Refl -> Refl

-- | Length of 'appendCtx'.
lenAppendCtx ::
    foreach (g1 :: List Entry) (g2 :: List Entry) ->
    lenCtx (appendCtx g1 g2) :~: addNat (lenCtx g1) (lenCtx g2)
lenAppendCtx [] _ = Refl
lenAppendCtx (_ : g1) g2 = case lenAppendCtx g1 g2 of
    Refl -> Refl

-- | Split 'extendTeleCtx' over 'appendCtx'.
extendTeleCtxAppend ::
    foreach (g1 :: List Entry) (g2 :: List Entry) (ds :: List Entry) ->
    extendTeleCtx (appendCtx g1 g2) ds :~: appendCtx (extendTeleCtx g1 ds) g2
extendTeleCtxAppend _ _ [] = Refl
extendTeleCtxAppend g1 g2 (h : ds) = extendTeleCtxAppend (h : g1) g2 ds

-- | Length of 'extendTeleCtx'.
lenExtendTeleCtx ::
    foreach (g :: List Entry) (ds :: List Entry) ->
    lenCtx (extendTeleCtx g ds) :~: addNat (lenCtx ds) (lenCtx g)
lenExtendTeleCtx _ [] = Refl
lenExtendTeleCtx g (h : ds) = case lenExtendTeleCtx (h : g) ds of
    Refl -> addNatSuccR (lenCtx ds) (lenCtx g)

-- | Length of 'extendTeleCtx' on an empty base context.
lenExtendTeleCtxZero ::
    foreach (ds :: List Entry) ->
    lenCtx (extendTeleCtx [] ds) :~: lenCtx ds
lenExtendTeleCtxZero ds = case lenExtendTeleCtx [] ds of
    Refl -> addNatZeroR (lenCtx ds)

-- | Substitute @s@ for the entry immediately below an innermost-first prefix @loc@.
substCtxLocal :: List Entry -> Repl -> List Entry
substCtxLocal [] _ = []
substCtxLocal (en : loc) s = substEntry (lenCtx loc) (shiftReplN (lenCtx loc) s) en : substCtxLocal loc s

-- | Substitute @s@ at depth @base@ below an innermost-first prefix @loc@.
substCtxAt :: Nat -> List Entry -> Repl -> List Entry
substCtxAt _ [] _ = []
substCtxAt base (en : loc) s =
    substEntry (addNat (lenCtx loc) base) (shiftReplN (addNat (lenCtx loc) base) s) en : substCtxAt base loc s

-- | 'substCtxAt' preserves context length.
lenSubstCtxAt ::
    foreach (base :: Nat) (loc :: List Entry) (s :: Repl) ->
    lenCtx (substCtxAt base loc s) :~: lenCtx loc
lenSubstCtxAt _ [] _ = Refl
lenSubstCtxAt base (_ : loc) s = case lenSubstCtxAt base loc s of
    Refl -> Refl

-- | Distribute 'substCtxLocal' across 'appendCtx'.
substCtxAppend ::
    foreach (loc :: List Entry) (revDs :: List Entry) (s :: Repl) ->
    substCtxLocal (appendCtx loc revDs) s
        :~: appendCtx (substCtxAt (lenCtx revDs) loc s) (substCtxLocal revDs s)
substCtxAppend [] _ _ = Refl
substCtxAppend (_ : loc) revDs s = case lenAppendCtx loc revDs of
    Refl -> case substCtxAppend loc revDs s of
        Refl -> Refl

-- | Commute 'substCtxLocal' with 'extendTeleCtx'.
substCtxExtendTele ::
    foreach (acc :: List Entry) (ds :: List Entry) (s :: Repl) ->
    substCtxLocal (extendTeleCtx acc ds) s
        :~: extendTeleCtx (substCtxLocal acc s) (substEntryTele (lenCtx acc) (shiftReplN (lenCtx acc) s) ds)
substCtxExtendTele _ [] _ = Refl
substCtxExtendTele acc (h : ds) s = substCtxExtendTele (h : acc) ds s

-- | Symmetry of propositional equality.
symEq :: a :~: b -> b :~: a
symEq Refl = Refl

--------------------------------------------------------------------------------
-- Part 2: Iterated left-to-right vector substitution functions and VecSubstOk
--------------------------------------------------------------------------------

-- | Iterated vector substitution on suffix context @loc@ sitting above a telescope of length @n@.
vecSubstCtx :: Nat -> List SubItem -> List Entry -> List Entry
vecSubstCtx Zero _ loc = loc
vecSubstCtx (Succ _) [] loc = loc
vecSubstCtx (Succ n) (item : items) loc =
    vecSubstCtx n items (substCtxAt n loc (subItemRepl item))

-- | Iterated vector substitution on a kind at suffix depth @base@ above a telescope of length @n@.
vecSubstKind :: Nat -> Nat -> List SubItem -> Kind -> Kind
vecSubstKind _ Zero _ k = k
vecSubstKind _ (Succ _) [] k = k
vecSubstKind base (Succ n) (item : items) k =
    vecSubstKind base n items (substKind (addNat base n) (shiftReplN (addNat base n) (subItemRepl item)) k)

-- | Iterated vector substitution on a type at suffix depth @base@ above a telescope of length @n@.
vecSubstTy :: Nat -> Nat -> List SubItem -> Ty -> Ty
vecSubstTy _ Zero _ t = t
vecSubstTy _ (Succ _) [] t = t
vecSubstTy base (Succ n) (item : items) t =
    vecSubstTy base n items (substTy (addNat base n) (shiftReplN (addNat base n) (subItemRepl item)) t)

-- | Iterated vector substitution on a nominal coercion at suffix depth @base@ above a telescope of length @n@.
vecSubstCo :: Nat -> Nat -> List SubItem -> Co -> Co
vecSubstCo _ Zero _ co = co
vecSubstCo _ (Succ _) [] co = co
vecSubstCo base (Succ n) (item : items) co =
    vecSubstCo base n items (substCo (addNat base n) (shiftReplN (addNat base n) (subItemRepl item)) co)

-- | Iterated vector substitution on a representational coercion at suffix depth @base@ above a telescope of length @n@.
vecSubstRCo :: Nat -> Nat -> List SubItem -> RCo -> RCo
vecSubstRCo _ Zero _ rco = rco
vecSubstRCo _ (Succ _) [] rco = rco
vecSubstRCo base (Succ n) (item : items) rco =
    vecSubstRCo base n items (substRCo (addNat base n) (shiftReplN (addNat base n) (subItemRepl item)) rco)

-- | Iterated vector substitution on an expression at suffix depth @base@ above a telescope of length @n@.
vecSubstE :: Nat -> Nat -> List SubItem -> Expr -> Expr
vecSubstE _ Zero _ e = e
vecSubstE _ (Succ _) [] e = e
vecSubstE base (Succ n) (item : items) e =
    vecSubstE base n items (substE (addNat base n) (shiftReplN (addNat base n) (subItemRepl item)) e)

-- | Number of replacement items in a vector substitution.
lenSubItems :: List SubItem -> Nat
lenSubItems [] = Zero
lenSubItems (_ : items) = Succ (lenSubItems items)

-- | @VecSubstOk sig g items delta@: replacement vector @items@ checks against entry telescope @delta@ in @g@.
type VecSubstOk :: Sig -> List Entry -> List SubItem -> List Entry -> Type
data VecSubstOk sig g items delta where
    VSNil :: VecSubstOk sig g [] []
    VSCons ::
        Is h ->
        Hit sig g k0 e0 h ->
        VecSubstOk sig g items (substEntryTele Zero (cohEvidence k0 e0) ds) ->
        VecSubstOk sig g (MkSubItem k0 e0 : items) (h : ds)

-- | Lemma C.28 companion for 'VecSubstOk': replacement count matches telescope length.
vecSubstLen ::
    foreach (sig :: Sig) (g :: List Entry) (items :: List SubItem) (delta :: List Entry) ->
    VecSubstOk sig g items delta ->
    lenSubItems items :~: lenCtx delta
vecSubstLen sig g items delta vs = case vs of
    VSNil -> Refl
    VSCons _ _ rest -> case items of
        MkSubItem k0 e0 : items' -> case delta of
            _ : ds ->
                case vecSubstLen sig g items' (substEntryTele Zero (cohEvidence k0 e0) ds) rest of
                    Refl -> case lenSubstEntryTele Zero (cohEvidence k0 e0) ds of
                        Refl -> Refl

--------------------------------------------------------------------------------
-- Part 3: Lifted head substitution and Lemma C.37 across all seven judgments
--------------------------------------------------------------------------------

-- | Lift a single base 'Hit' across an innermost-first prefix @above@.
liftSubLocal ::
    forall h0.
    foreach (sig :: Sig) (g :: List Entry) (k0 :: RArg) (e0 :: Expr) (above :: List Entry) ->
    Is h0 ->
    Hit sig g k0 e0 h0 ->
    SubstAt
        sig
        (lenCtx above)
        (appendCtx above (h0 : g))
        (appendCtx (substCtxLocal above (cohEvidence k0 e0)) g)
        (shiftEvidenceN (lenCtx above) k0)
        (shiftEN (lenCtx above) e0)
        (shiftEntryN (lenCtx above) h0)
liftSubLocal _ _ _ _ [] ih hit = SZ ih hit
liftSubLocal sig g k0 e0 (_ : above) ih hit =
    case shiftReplNCoh (lenCtx above) k0 e0 of
        Refl ->
            under
                sig
                (lenCtx above)
                (appendCtx (substCtxLocal above (cohEvidence k0 e0)) g)
                (liftSubLocal sig g k0 e0 above ih hit)

-- | Build the lifted 'SubstAt' derivation for the outermost binder @h@ of @(h : ds)@ below @loc@.
vecSubstHeadSub ::
    foreach (sig :: Sig) (g :: List Entry) (loc :: List Entry) (k0 :: RArg) (e0 :: Expr) (h :: Entry) (ds :: List Entry) ->
    Hit sig g k0 e0 h ->
    SubstAt
        sig
        (addNat (lenCtx loc) (lenCtx ds))
        (appendCtx loc (extendTeleCtx (h : g) ds))
        (appendCtx (substCtxAt (lenCtx ds) loc (cohEvidence k0 e0)) (extendTeleCtx g (substEntryTele Zero (cohEvidence k0 e0) ds)))
        (shiftEvidenceN (addNat (lenCtx loc) (lenCtx ds)) k0)
        (shiftEN (addNat (lenCtx loc) (lenCtx ds)) e0)
        (shiftEntryN (addNat (lenCtx loc) (lenCtx ds)) h)
vecSubstHeadSub sig g loc k0 e0 h ds hit =
    let revDs = extendTeleCtx [] ds
        above = appendCtx loc revDs
        s = cohEvidence k0 e0
        ds' = substEntryTele Zero s ds
        loc' = substCtxAt (lenCtx ds) loc s
     in case lenAppendCtx loc revDs of
            Refl -> case lenExtendTeleCtxZero ds of
                Refl -> case appendCtxAssoc loc revDs (h : g) of
                    Refl -> case symEq (extendTeleCtxAppend [] (h : g) ds) of
                        Refl -> case substCtxAppend loc revDs s of
                            Refl -> case substCtxExtendTele [] ds s of
                                Refl -> case appendCtxAssoc loc' (extendTeleCtx [] ds') g of
                                    Refl -> case symEq (extendTeleCtxAppend [] g ds') of
                                        Refl -> liftSubLocal sig g k0 e0 above (Is h) hit

-- | Lemma C.37 (part 1): vector substitution preserves well-formed kinds ('WfKind').
vecSubstWfKind ::
    foreach (sig :: Sig) (g :: List Entry) (loc :: List Entry) (items :: List SubItem) (delta :: List Entry) (k :: Kind) ->
    VecSubstOk sig g items delta ->
    WfKind sig (appendCtx loc (extendTeleCtx g delta)) k ->
    WfKind sig (appendCtx (vecSubstCtx (lenCtx delta) items loc) g) (vecSubstKind (lenCtx loc) (lenCtx delta) items k)
vecSubstWfKind sig g loc items delta k vs wk = case vs of
    VSNil -> wk
    VSCons (Is h) hit rest -> case items of
        MkSubItem k0 e0 : items' -> case delta of
            _ : ds ->
                let n = addNat (lenCtx loc) (lenCtx ds)
                    s = cohEvidence k0 e0
                    loc' = substCtxAt (lenCtx ds) loc s
                    ds' = substEntryTele Zero s ds
                    sub = vecSubstHeadSub sig g loc k0 e0 h ds hit
                 in case shiftReplNCoh n k0 e0 of
                        Refl ->
                            let wk1 =
                                    wfKindSubst
                                        sig
                                        n
                                        (appendCtx loc (extendTeleCtx (h : g) ds))
                                        (appendCtx loc' (extendTeleCtx g ds'))
                                        (shiftEvidenceN n k0)
                                        (shiftEN n e0)
                                        k
                                        sub
                                        wk
                             in case lenSubstCtxAt (lenCtx ds) loc s of
                                    Refl -> case lenSubstEntryTele Zero s ds of
                                        Refl ->
                                            vecSubstWfKind
                                                sig
                                                g
                                                loc'
                                                items'
                                                ds'
                                                (substKind n (shiftReplN n s) k)
                                                rest
                                                wk1

-- | Lemma C.37 (part 2): vector substitution preserves kinding ('HasKind').
vecSubstKindThm ::
    forall k.
    foreach (sig :: Sig) (g :: List Entry) (loc :: List Entry) (items :: List SubItem) (delta :: List Entry) (t :: Ty) ->
    VecSubstOk sig g items delta ->
    HasKind sig (appendCtx loc (extendTeleCtx g delta)) t k ->
    HasKind
        sig
        (appendCtx (vecSubstCtx (lenCtx delta) items loc) g)
        (vecSubstTy (lenCtx loc) (lenCtx delta) items t)
        (vecSubstKind (lenCtx loc) (lenCtx delta) items k)
vecSubstKindThm sig g loc items delta t vs hk = case vs of
    VSNil -> hk
    VSCons (Is h) hit rest -> case items of
        MkSubItem k0 e0 : items' -> case delta of
            _ : ds ->
                let n = addNat (lenCtx loc) (lenCtx ds)
                    s = cohEvidence k0 e0
                    loc' = substCtxAt (lenCtx ds) loc s
                    ds' = substEntryTele Zero s ds
                    sub = vecSubstHeadSub sig g loc k0 e0 h ds hit
                 in case shiftReplNCoh n k0 e0 of
                        Refl ->
                            let hk1 =
                                    kindSubst
                                        sig
                                        n
                                        (appendCtx loc (extendTeleCtx (h : g) ds))
                                        (appendCtx loc' (extendTeleCtx g ds'))
                                        (shiftEvidenceN n k0)
                                        (shiftEN n e0)
                                        t
                                        sub
                                        hk
                             in case lenSubstCtxAt (lenCtx ds) loc s of
                                    Refl -> case lenSubstEntryTele Zero s ds of
                                        Refl ->
                                            vecSubstKindThm
                                                sig
                                                g
                                                loc'
                                                items'
                                                ds'
                                                (substTy n (shiftReplN n s) t)
                                                rest
                                                hk1

-- | Lemma C.37 (part 3): vector substitution preserves typing ('HasType').
vecSubstType ::
    forall r.
    foreach (sig :: Sig) (g :: List Entry) (loc :: List Entry) (items :: List SubItem) (delta :: List Entry) (e :: Expr) ->
    VecSubstOk sig g items delta ->
    HasType sig (appendCtx loc (extendTeleCtx g delta)) e r ->
    HasType
        sig
        (appendCtx (vecSubstCtx (lenCtx delta) items loc) g)
        (vecSubstE (lenCtx loc) (lenCtx delta) items e)
        (vecSubstTy (lenCtx loc) (lenCtx delta) items r)
vecSubstType sig g loc items delta e vs ht = case vs of
    VSNil -> ht
    VSCons (Is h) hit rest -> case items of
        MkSubItem k0 e0 : items' -> case delta of
            _ : ds ->
                let n = addNat (lenCtx loc) (lenCtx ds)
                    s = cohEvidence k0 e0
                    loc' = substCtxAt (lenCtx ds) loc s
                    ds' = substEntryTele Zero s ds
                    sub = vecSubstHeadSub sig g loc k0 e0 h ds hit
                 in case shiftReplNCoh n k0 e0 of
                        Refl ->
                            let ht1 =
                                    tySubst
                                        sig
                                        n
                                        (appendCtx loc (extendTeleCtx (h : g) ds))
                                        (appendCtx loc' (extendTeleCtx g ds'))
                                        (shiftEvidenceN n k0)
                                        (shiftEN n e0)
                                        e
                                        sub
                                        ht
                             in case lenSubstCtxAt (lenCtx ds) loc s of
                                    Refl -> case lenSubstEntryTele Zero s ds of
                                        Refl ->
                                            vecSubstType
                                                sig
                                                g
                                                loc'
                                                items'
                                                ds'
                                                (substE n (shiftReplN n s) e)
                                                rest
                                                ht1

-- | Lemma C.37 (part 4): vector substitution preserves nominal coercions ('CoHas').
vecSubstCoThm ::
    forall t1 t2.
    foreach (sig :: Sig) (g :: List Entry) (loc :: List Entry) (items :: List SubItem) (delta :: List Entry) (co :: Co) ->
    VecSubstOk sig g items delta ->
    CoHas sig (appendCtx loc (extendTeleCtx g delta)) co t1 t2 ->
    CoHas
        sig
        (appendCtx (vecSubstCtx (lenCtx delta) items loc) g)
        (vecSubstCo (lenCtx loc) (lenCtx delta) items co)
        (vecSubstTy (lenCtx loc) (lenCtx delta) items t1)
        (vecSubstTy (lenCtx loc) (lenCtx delta) items t2)
vecSubstCoThm sig g loc items delta co vs hc = case vs of
    VSNil -> hc
    VSCons (Is h) hit rest -> case items of
        MkSubItem k0 e0 : items' -> case delta of
            _ : ds ->
                let n = addNat (lenCtx loc) (lenCtx ds)
                    s = cohEvidence k0 e0
                    loc' = substCtxAt (lenCtx ds) loc s
                    ds' = substEntryTele Zero s ds
                    sub = vecSubstHeadSub sig g loc k0 e0 h ds hit
                 in case shiftReplNCoh n k0 e0 of
                        Refl ->
                            let hc1 =
                                    coSubst
                                        sig
                                        n
                                        (appendCtx loc (extendTeleCtx (h : g) ds))
                                        (appendCtx loc' (extendTeleCtx g ds'))
                                        (shiftEvidenceN n k0)
                                        (shiftEN n e0)
                                        co
                                        sub
                                        hc
                             in case lenSubstCtxAt (lenCtx ds) loc s of
                                    Refl -> case lenSubstEntryTele Zero s ds of
                                        Refl ->
                                            vecSubstCoThm
                                                sig
                                                g
                                                loc'
                                                items'
                                                ds'
                                                (substCo n (shiftReplN n s) co)
                                                rest
                                                hc1

-- | Lemma C.37 (part 5): vector substitution preserves representational coercions ('RCoHas').
vecSubstRCoThm ::
    forall t1 t2.
    foreach (sig :: Sig) (g :: List Entry) (loc :: List Entry) (items :: List SubItem) (delta :: List Entry) (rco :: RCo) ->
    VecSubstOk sig g items delta ->
    RCoHas sig (appendCtx loc (extendTeleCtx g delta)) rco t1 t2 ->
    RCoHas
        sig
        (appendCtx (vecSubstCtx (lenCtx delta) items loc) g)
        (vecSubstRCo (lenCtx loc) (lenCtx delta) items rco)
        (vecSubstTy (lenCtx loc) (lenCtx delta) items t1)
        (vecSubstTy (lenCtx loc) (lenCtx delta) items t2)
vecSubstRCoThm sig g loc items delta rco vs hr = case vs of
    VSNil -> hr
    VSCons (Is h) hit rest -> case items of
        MkSubItem k0 e0 : items' -> case delta of
            _ : ds ->
                let n = addNat (lenCtx loc) (lenCtx ds)
                    s = cohEvidence k0 e0
                    loc' = substCtxAt (lenCtx ds) loc s
                    ds' = substEntryTele Zero s ds
                    sub = vecSubstHeadSub sig g loc k0 e0 h ds hit
                 in case shiftReplNCoh n k0 e0 of
                        Refl ->
                            let hr1 =
                                    rcoSubst
                                        sig
                                        n
                                        (appendCtx loc (extendTeleCtx (h : g) ds))
                                        (appendCtx loc' (extendTeleCtx g ds'))
                                        (shiftEvidenceN n k0)
                                        (shiftEN n e0)
                                        rco
                                        sub
                                        hr
                             in case lenSubstCtxAt (lenCtx ds) loc s of
                                    Refl -> case lenSubstEntryTele Zero s ds of
                                        Refl ->
                                            vecSubstRCoThm
                                                sig
                                                g
                                                loc'
                                                items'
                                                ds'
                                                (substRCo n (shiftReplN n s) rco)
                                                rest
                                                hr1

-- | Lemma C.37 (part 6): vector substitution preserves well-formed contexts ('WfCtx').
vecSubstWfCtx ::
    foreach (sig :: Sig) (g :: List Entry) (loc :: List Entry) (items :: List SubItem) (delta :: List Entry) ->
    VecSubstOk sig g items delta ->
    WfCtx sig (appendCtx loc (extendTeleCtx g delta)) ->
    WfCtx sig (appendCtx (vecSubstCtx (lenCtx delta) items loc) g)
vecSubstWfCtx sig g loc items delta vs wg = case vs of
    VSNil -> wg
    VSCons (Is h) hit rest -> case items of
        MkSubItem k0 e0 : items' -> case delta of
            _ : ds ->
                let n = addNat (lenCtx loc) (lenCtx ds)
                    s = cohEvidence k0 e0
                    loc' = substCtxAt (lenCtx ds) loc s
                    ds' = substEntryTele Zero s ds
                    sub = vecSubstHeadSub sig g loc k0 e0 h ds hit
                 in case wfCtxSubst
                        sig
                        n
                        (appendCtx loc (extendTeleCtx (h : g) ds))
                        (appendCtx loc' (extendTeleCtx g ds'))
                        (shiftEvidenceN n k0)
                        (shiftEN n e0)
                        sub
                        wg of
                        wg1 -> case lenSubstEntryTele Zero s ds of
                            Refl -> vecSubstWfCtx sig g loc' items' ds' rest wg1

-- | Lemma C.37 (part 7): vector substitution preserves contextual evaluation steps ('Step').
vecSubstStep ::
    forall e'.
    foreach (sig :: Sig) (g :: List Entry) (loc :: List Entry) (items :: List SubItem) (delta :: List Entry) (e :: Expr) ->
    VecSubstOk sig g items delta ->
    Step sig (appendCtx loc (extendTeleCtx g delta)) e e' ->
    Step
        sig
        (appendCtx (vecSubstCtx (lenCtx delta) items loc) g)
        (vecSubstE (lenCtx loc) (lenCtx delta) items e)
        (vecSubstE (lenCtx loc) (lenCtx delta) items e')
vecSubstStep sig g loc items delta e vs st = case vs of
    VSNil -> st
    VSCons (Is h) hit rest -> case items of
        MkSubItem k0 e0 : items' -> case delta of
            _ : ds ->
                let n = addNat (lenCtx loc) (lenCtx ds)
                    s = cohEvidence k0 e0
                    loc' = substCtxAt (lenCtx ds) loc s
                    ds' = substEntryTele Zero s ds
                    sub = vecSubstHeadSub sig g loc k0 e0 h ds hit
                 in case shiftReplNCoh n k0 e0 of
                        Refl ->
                            let st1 =
                                    stepSubst
                                        sig
                                        n
                                        (appendCtx loc (extendTeleCtx (h : g) ds))
                                        (appendCtx loc' (extendTeleCtx g ds'))
                                        (shiftEvidenceN n k0)
                                        (shiftEN n e0)
                                        e
                                        sub
                                        st
                             in case lenSubstCtxAt (lenCtx ds) loc s of
                                    Refl -> case lenSubstEntryTele Zero s ds of
                                        Refl ->
                                            vecSubstStep
                                                sig
                                                g
                                                loc'
                                                items'
                                                ds'
                                                (substE n (shiftReplN n s) e)
                                                rest
                                                st1

--------------------------------------------------------------------------------
-- Part 4: Empty-suffix corollaries (loc = [])
--------------------------------------------------------------------------------

-- | 'vecSubstCtx' on an empty suffix context is always empty.
vecSubstCtxNil ::
    foreach (n :: Nat) (items :: List SubItem) ->
    vecSubstCtx n items [] :~: []
vecSubstCtxNil Zero _ = Refl
vecSubstCtxNil (Succ _) [] = Refl
vecSubstCtxNil (Succ n) (_ : items) = vecSubstCtxNil n items

-- | Empty-suffix corollary of 'vecSubstWfKind'.
vecSubstWfKind0 ::
    foreach (sig :: Sig) (g :: List Entry) (items :: List SubItem) (delta :: List Entry) (k :: Kind) ->
    VecSubstOk sig g items delta ->
    WfKind sig (extendTeleCtx g delta) k ->
    WfKind sig g (vecSubstKind Zero (lenCtx delta) items k)
vecSubstWfKind0 sig g items delta k vs wk =
    case vecSubstCtxNil (lenCtx delta) items of
        Refl -> vecSubstWfKind sig g [] items delta k vs wk

-- | Empty-suffix corollary of 'vecSubstKindThm'.
vecSubstKind0 ::
    forall k.
    foreach (sig :: Sig) (g :: List Entry) (items :: List SubItem) (delta :: List Entry) (t :: Ty) ->
    VecSubstOk sig g items delta ->
    HasKind sig (extendTeleCtx g delta) t k ->
    HasKind sig g (vecSubstTy Zero (lenCtx delta) items t) (vecSubstKind Zero (lenCtx delta) items k)
vecSubstKind0 sig g items delta t vs hk =
    case vecSubstCtxNil (lenCtx delta) items of
        Refl -> vecSubstKindThm sig g [] items delta t vs hk

-- | Empty-suffix corollary of 'vecSubstType'.
vecSubstType0 ::
    forall r.
    foreach (sig :: Sig) (g :: List Entry) (items :: List SubItem) (delta :: List Entry) (e :: Expr) ->
    VecSubstOk sig g items delta ->
    HasType sig (extendTeleCtx g delta) e r ->
    HasType sig g (vecSubstE Zero (lenCtx delta) items e) (vecSubstTy Zero (lenCtx delta) items r)
vecSubstType0 sig g items delta e vs ht =
    case vecSubstCtxNil (lenCtx delta) items of
        Refl -> vecSubstType sig g [] items delta e vs ht

-- | Empty-suffix corollary of 'vecSubstCoThm'.
vecSubstCo0 ::
    forall t1 t2.
    foreach (sig :: Sig) (g :: List Entry) (items :: List SubItem) (delta :: List Entry) (co :: Co) ->
    VecSubstOk sig g items delta ->
    CoHas sig (extendTeleCtx g delta) co t1 t2 ->
    CoHas sig g (vecSubstCo Zero (lenCtx delta) items co) (vecSubstTy Zero (lenCtx delta) items t1) (vecSubstTy Zero (lenCtx delta) items t2)
vecSubstCo0 sig g items delta co vs hc =
    case vecSubstCtxNil (lenCtx delta) items of
        Refl -> vecSubstCoThm sig g [] items delta co vs hc

-- | Empty-suffix corollary of 'vecSubstRCoThm'.
vecSubstRCo0 ::
    forall t1 t2.
    foreach (sig :: Sig) (g :: List Entry) (items :: List SubItem) (delta :: List Entry) (rco :: RCo) ->
    VecSubstOk sig g items delta ->
    RCoHas sig (extendTeleCtx g delta) rco t1 t2 ->
    RCoHas sig g (vecSubstRCo Zero (lenCtx delta) items rco) (vecSubstTy Zero (lenCtx delta) items t1) (vecSubstTy Zero (lenCtx delta) items t2)
vecSubstRCo0 sig g items delta rco vs hr =
    case vecSubstCtxNil (lenCtx delta) items of
        Refl -> vecSubstRCoThm sig g [] items delta rco vs hr

-- | Empty-suffix corollary of 'vecSubstWfCtx'.
vecSubstWfCtx0 ::
    foreach (sig :: Sig) (g :: List Entry) (items :: List SubItem) (delta :: List Entry) ->
    VecSubstOk sig g items delta ->
    WfCtx sig (extendTeleCtx g delta) ->
    WfCtx sig g
vecSubstWfCtx0 sig g items delta vs wg =
    case vecSubstCtxNil (lenCtx delta) items of
        Refl -> vecSubstWfCtx sig g [] items delta vs wg

-- | Empty-suffix corollary of 'vecSubstStep'.
vecSubstStep0 ::
    forall e'.
    foreach (sig :: Sig) (g :: List Entry) (items :: List SubItem) (delta :: List Entry) (e :: Expr) ->
    VecSubstOk sig g items delta ->
    Step sig (extendTeleCtx g delta) e e' ->
    Step sig g (vecSubstE Zero (lenCtx delta) items e) (vecSubstE Zero (lenCtx delta) items e')
vecSubstStep0 sig g items delta e vs st =
    case vecSubstCtxNil (lenCtx delta) items of
        Refl -> vecSubstStep sig g [] items delta e vs st

--------------------------------------------------------------------------------
-- Part 5: Bridges from TeleVecOk and ExprTeleVecOk into VecSubstOk
--------------------------------------------------------------------------------

-- | Convert a quantifier telescope binder to its context entry.
teleEntryToCtxEntry :: TeleEntry -> Entry
teleEntryToCtxEntry (TeleAll _ _ k) = EType k
teleEntryToCtxEntry (TelePi _ _ _ a) = EType (KTy a)
teleEntryToCtxEntry (TeleCo l rt) = ECoer l rt

-- | Convert a heterogeneous quantifier telescope to a source-order entry telescope.
teleToCtxEntries :: List TeleEntry -> List Entry
teleToCtxEntries [] = []
teleToCtxEntries (d : ds) = teleEntryToCtxEntry d : teleToCtxEntries ds

-- | Commute 'teleToCtxEntries' with 'substTele'.
teleToCtxSubstComm ::
    foreach (c :: Nat) (s :: Repl) (ds :: List TeleEntry) ->
    teleToCtxEntries (substTele c s ds) :~: substEntryTele c s (teleToCtxEntries ds)
teleToCtxSubstComm _ _ [] = Refl
teleToCtxSubstComm c s (d : ds) = case d of
    TeleAll _ _ _ -> case teleToCtxSubstComm (Succ c) (shiftRepl Zero s) ds of Refl -> Refl
    TelePi _ _ _ _ -> case teleToCtxSubstComm (Succ c) (shiftRepl Zero s) ds of Refl -> Refl
    TeleCo _ _ -> case teleToCtxSubstComm (Succ c) (shiftRepl Zero s) ds of Refl -> Refl

-- | Convert one 'TeleVal' to its coherent 'SubItem'.
teleValToSubItem :: TeleVal -> SubItem
teleValToSubItem (TVTy t) =
    MkSubItem
        (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))))
        (unreflect t)
teleValToSubItem (TVCo co) =
    MkSubItem
        (RANom co)
        (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))

-- | Convert a list of 'TeleVal's to 'SubItem's.
teleValsToSubItems :: List TeleVal -> List SubItem
teleValsToSubItems [] = []
teleValsToSubItems (v : vs) = teleValToSubItem v : teleValsToSubItems vs

-- | Bridge: convert a heterogeneous 'TeleVecOk' derivation into 'VecSubstOk'.
teleVecToSubst ::
    foreach (sig :: Sig) (g :: List Entry) (vs :: List TeleVal) (ds :: List TeleEntry) ->
    TeleVecOk sig g vs ds ->
    VecSubstOk sig g (teleValsToSubItems vs) (teleToCtxEntries ds)
teleVecToSubst sig g vs ds ok = case ok of
    TVNil -> VSNil
    TVAll ht rest -> case vs of
        TVTy t : vs' -> case ds of
            TeleAll _ _ k : ds' ->
                case teleToCtxSubstComm Zero (typeRepl t) ds' of
                    Refl ->
                        VSCons
                            (Is (EType k))
                            (HitType (Is t) ht)
                            (teleVecToSubst sig g vs' (substTele Zero (typeRepl t) ds') rest)
    TVPi ht rest -> case vs of
        TVTy t : vs' -> case ds of
            TelePi _ _ _ a : ds' ->
                case teleToCtxSubstComm Zero (typeRepl t) ds' of
                    Refl ->
                        VSCons
                            (Is (EType (KTy a)))
                            (HitType (Is t) ht)
                            (teleVecToSubst sig g vs' (substTele Zero (typeRepl t) ds') rest)
    TVCoer hc rest -> case vs of
        TVCo co : vs' -> case ds of
            TeleCo l rt : ds' ->
                case teleToCtxSubstComm Zero (coerRepl co) ds' of
                    Refl ->
                        VSCons
                            (Is (ECoer l rt))
                            (HitCoer (Is co) hc)
                            (teleVecToSubst sig g vs' (substTele Zero (coerRepl co) ds') rest)

-- | Convert an expression telescope to its source-order entry telescope (skipping non-dependent 'ETeleArr').
exprTeleToCtxEntries :: List ExprTeleEntry -> List Entry
exprTeleToCtxEntries [] = []
exprTeleToCtxEntries (d : ds) = case d of
    ETeleAll _ _ k -> EType k : exprTeleToCtxEntries ds
    ETelePi _ _ _ a -> ERet a : exprTeleToCtxEntries ds
    ETeleArr _ _ _ _ -> exprTeleToCtxEntries ds
    ETeleCo l rt -> ECoer l rt : exprTeleToCtxEntries ds
    ETeleRCo l rt -> ECoerR l rt : exprTeleToCtxEntries ds

-- | Commute 'exprTeleToCtxEntries' with 'substExprTele'.
exprTeleToCtxSubstComm ::
    foreach (c :: Nat) (s :: Repl) (ds :: List ExprTeleEntry) ->
    exprTeleToCtxEntries (substExprTele c s ds) :~: substEntryTele c s (exprTeleToCtxEntries ds)
exprTeleToCtxSubstComm _ _ [] = Refl
exprTeleToCtxSubstComm c s (d : ds) = case d of
    ETeleAll _ _ _ -> case exprTeleToCtxSubstComm (Succ c) (shiftRepl Zero s) ds of Refl -> Refl
    ETelePi _ _ _ _ -> case exprTeleToCtxSubstComm (Succ c) (shiftRepl Zero s) ds of Refl -> Refl
    ETeleArr _ _ _ _ -> exprTeleToCtxSubstComm c s ds
    ETeleCo _ _ -> case exprTeleToCtxSubstComm (Succ c) (shiftRepl Zero s) ds of Refl -> Refl
    ETeleRCo _ _ -> case exprTeleToCtxSubstComm (Succ c) (shiftRepl Zero s) ds of Refl -> Refl

-- | Convert one expression argument paired with its binder to zero or one 'SubItem'.
exprArgToSubItemOpt :: ExprTeleEntry -> ExprArg -> List SubItem -> List SubItem
exprArgToSubItemOpt (ETeleArr _ _ _ _) _ rest = rest
exprArgToSubItemOpt (ETeleAll _ _ _) (EATy t) rest =
    MkSubItem (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect t) : rest
exprArgToSubItemOpt (ETeleAll _ _ _) (EATM e) rest =
    MkSubItem (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) e : rest
exprArgToSubItemOpt (ETeleAll _ _ _) (EACo co) rest =
    MkSubItem (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) : rest
exprArgToSubItemOpt (ETeleAll _ _ _) (EARCo rco) rest =
    MkSubItem (RARep rco) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) : rest
exprArgToSubItemOpt (ETelePi _ _ _ _) (EATy t) rest =
    MkSubItem (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect t) : rest
exprArgToSubItemOpt (ETelePi _ _ _ _) (EATM e) rest =
    MkSubItem (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) e : rest
exprArgToSubItemOpt (ETelePi _ _ _ _) (EACo co) rest =
    MkSubItem (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) : rest
exprArgToSubItemOpt (ETelePi _ _ _ _) (EARCo rco) rest =
    MkSubItem (RARep rco) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) : rest
exprArgToSubItemOpt (ETeleCo _ _) (EATy t) rest =
    MkSubItem (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect t) : rest
exprArgToSubItemOpt (ETeleCo _ _) (EATM e) rest =
    MkSubItem (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) e : rest
exprArgToSubItemOpt (ETeleCo _ _) (EACo co) rest =
    MkSubItem (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) : rest
exprArgToSubItemOpt (ETeleCo _ _) (EARCo rco) rest =
    MkSubItem (RARep rco) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) : rest
exprArgToSubItemOpt (ETeleRCo _ _) (EATy t) rest =
    MkSubItem (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) (unreflect t) : rest
exprArgToSubItemOpt (ETeleRCo _ _) (EATM e) rest =
    MkSubItem (RANom (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))) e : rest
exprArgToSubItemOpt (ETeleRCo _ _) (EACo co) rest =
    MkSubItem (RANom co) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) : rest
exprArgToSubItemOpt (ETeleRCo _ _) (EARCo rco) rest =
    MkSubItem (RARep rco) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) : rest

-- | Convert a mixed expression spine matching telescope @ds@ into 'SubItem's (dropping 'ETeleArr' arguments).
exprTeleArgsToSubItems :: List ExprTeleEntry -> List ExprArg -> List SubItem
exprTeleArgsToSubItems [] _ = []
exprTeleArgsToSubItems (_ : _) [] = []
exprTeleArgsToSubItems (d : ds) (a : args) = exprArgToSubItemOpt d a (exprTeleArgsToSubItems ds args)

-- | 'exprTeleArgsToSubItems' ignores binder-type substitutions (depends only on binder tags).
exprTeleArgsSubItemsSubst ::
    foreach (c :: Nat) (s :: Repl) (ds :: List ExprTeleEntry) (args :: List ExprArg) ->
    exprTeleArgsToSubItems (substExprTele c s ds) args :~: exprTeleArgsToSubItems ds args
exprTeleArgsSubItemsSubst _ _ [] _ = Refl
exprTeleArgsSubItemsSubst _ _ (_ : _) [] = Refl
exprTeleArgsSubItemsSubst c s (d : ds) (a : args) = case d of
    ETeleAll _ _ _ -> case exprTeleArgsSubItemsSubst (Succ c) (shiftRepl Zero s) ds args of
        Refl -> case a of
            EATy _ -> Refl
            EATM _ -> Refl
            EACo _ -> Refl
            EARCo _ -> Refl
    ETelePi _ _ _ _ -> case exprTeleArgsSubItemsSubst (Succ c) (shiftRepl Zero s) ds args of
        Refl -> case a of
            EATy _ -> Refl
            EATM _ -> Refl
            EACo _ -> Refl
            EARCo _ -> Refl
    ETeleArr _ _ _ _ -> exprTeleArgsSubItemsSubst c s ds args
    ETeleCo _ _ -> case exprTeleArgsSubItemsSubst (Succ c) (shiftRepl Zero s) ds args of
        Refl -> case a of
            EATy _ -> Refl
            EATM _ -> Refl
            EACo _ -> Refl
            EARCo _ -> Refl
    ETeleRCo _ _ -> case exprTeleArgsSubItemsSubst (Succ c) (shiftRepl Zero s) ds args of
        Refl -> case a of
            EATy _ -> Refl
            EATM _ -> Refl
            EACo _ -> Refl
            EARCo _ -> Refl

-- | Bridge: convert a mixed expression-spine 'ExprTeleVecOk' derivation into 'VecSubstOk'.
exprTeleVecToSubst ::
    foreach (sig :: Sig) (g :: List Entry) (args :: List ExprArg) (ds :: List ExprTeleEntry) ->
    ExprTeleVecOk sig g args ds ->
    VecSubstOk sig g (exprTeleArgsToSubItems ds args) (exprTeleToCtxEntries ds)
exprTeleVecToSubst sig g args ds ok = case ok of
    ETVNil -> VSNil
    ETVAll ht rest -> case args of
        EATy t : args' -> case ds of
            ETeleAll _ _ k : ds' ->
                case exprTeleToCtxSubstComm Zero (typeRepl t) ds' of
                    Refl -> case exprTeleArgsSubItemsSubst Zero (typeRepl t) ds' args' of
                        Refl ->
                            VSCons
                                (Is (EType k))
                                (HitType (Is t) ht)
                                (exprTeleVecToSubst sig g args' (substExprTele Zero (typeRepl t) ds') rest)
    ETVPi he rest -> case args of
        EATM e : args' -> case ds of
            ETelePi _ _ _ a : ds' ->
                case exprTeleToCtxSubstComm Zero (termRepl e) ds' of
                    Refl -> case exprTeleArgsSubItemsSubst Zero (termRepl e) ds' args' of
                        Refl ->
                            VSCons
                                (Is (ERet a))
                                (HitRet (Is e) he)
                                (exprTeleVecToSubst sig g args' (substExprTele Zero (termRepl e) ds') rest)
    ETVArr _ rest -> case args of
        _ : args' -> case ds of
            ETeleArr _ _ _ _ : ds' -> exprTeleVecToSubst sig g args' ds' rest
    ETVCo hc rest -> case args of
        EACo co : args' -> case ds of
            ETeleCo l rt : ds' ->
                case exprTeleToCtxSubstComm Zero (coerRepl co) ds' of
                    Refl -> case exprTeleArgsSubItemsSubst Zero (coerRepl co) ds' args' of
                        Refl ->
                            VSCons
                                (Is (ECoer l rt))
                                (HitCoer (Is co) hc)
                                (exprTeleVecToSubst sig g args' (substExprTele Zero (coerRepl co) ds') rest)
    ETVRCo hr rest -> case args of
        EARCo rco : args' -> case ds of
            ETeleRCo l rt : ds' ->
                case exprTeleToCtxSubstComm Zero (repRepl rco) ds' of
                    Refl -> case exprTeleArgsSubItemsSubst Zero (repRepl rco) ds' args' of
                        Refl ->
                            VSCons
                                (Is (ECoerR l rt))
                                (HitRep (Is rco) hr)
                                (exprTeleVecToSubst sig g args' (substExprTele Zero (repRepl rco) ds') rest)
