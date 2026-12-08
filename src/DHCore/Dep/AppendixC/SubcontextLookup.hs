{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Subcontext-returning context lookup lemmas for the second kernel
(Eisenberg's thesis, Appendix C, Lemmas C.7 and C.8).

See Note [Subcontext lookup without full-context weakening].
-}
module DHCore.Dep.AppendixC.SubcontextLookup (
    -- * Context suffixes and iterated shifts
    Suffix (..),
    StrictSuffix (..),
    suffixTrans (..),
    suffixRel (..),
    strictSuffixRel (..),
    suffixLenLE (..),
    strictSuffixLen (..),
    shiftKindN (..),
    shiftEntryN (..),
    shiftEntryNType (..),
    shiftEntryNTerm (..),
    shiftEntryNRet (..),
    shiftEntryNTypeR (..),
    shiftEntryNCoer (..),
    shiftEntryNCoerR (..),

    -- * Generic subcontext lookup and bridge to full weakening
    SubctxEntry (..),
    lookupSubctxEntry (..),
    weakenFromSuffix (..),

    -- * Lemma C.7 (Type and term variable kinds in a strict suffix)
    SubctxTypeVar (..),
    SubctxTermVar (..),
    lookupTypeVarSubctx (..),
    lookupTermVarSubctx (..),
    lookupRetVarSubctx (..),
    lookupRelVarSubctx (..),

    -- * Lemma C.8 (Coercion variable propositions in a strict suffix)
    SubctxCoerVar (..),
    SubctxRepVar (..),
    lookupCoerVarSubctx (..),
    lookupRepVarSubctx (..),
) where

import DHCore.Arith (LE (..), LTNat, leSuccR)
import DHCore.Dep.AppendixC.ContextLemmas (rxRuntime, rxWfEntry, rxWfKind)
import DHCore.Dep.Context (Is (..), relaxAll)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..), weakenWfEntry)
import DHCore.Dep.Prim (PrimTy, primRep (..))
import DHCore.Dep.Rel (rxKind)
import DHCore.Dep.Syntax (Kind (..), Ty (..), addNat (..), shiftKind (..), shiftTyN (..))
import DHCore.Dep.Typing (
    Entry (..),
    HasKind,
    LookupEntry (..),
    RuntimeType,
    Sig,
    WfKind,
    lenCtx (..),
    relCtx (..),
    shiftEntry (..),
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (leRefl)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Subcontext lookup without full-context weakening]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In Eisenberg's thesis (Appendix C, page 223):

  * Lemma C.7 states that if @S |-ctx G ok@ and @a:_r k in G@, then there
    exists @G' <= Rel(G)@ such that @S; G' |-ty k : Type@ with a strictly
    smaller derivation than @S |-ctx G ok@.
  * Lemma C.8 states the same for @c:phi in G@ yielding @S; G' |-prop phi ok@.

"DHCore.Dep.LocalContext".'DHCore.Dep.LocalContext.lookupEntryWf' weakens the
entry all the way back to the full context @G@. This module extracts the
unweakened 'WfEntry' directly in the strict suffix subcontext @g0@ that
precedes the binding in @G@, together with:

  * depth-indexed 'Suffix' and 'StrictSuffix' witnesses @g0 < g@ and
    @relCtx g0 < relCtx g@;
  * the strict context-length bound @LTNat (lenCtx g0) (lenCtx g)@ (matching
    the strictly smaller prefix 'WfCtx' sub-derivation @wg0 :: WfCtx sig g0@);
  * the exact shift equation @en :~: shiftEntryN (Succ x) en0@ relating the
    looked-up entry @en@ in @g@ to its unshifted declaration @en0@ in @g0@;
  * both the original evidence in @g0@ and its relaxed evidence in @relCtx g0@.

'weakenFromSuffix' recovers full-context weakening along any 'Suffix' proof.
-}

-- | @Suffix n g0 g@: @g0@ is a suffix of @g@ obtained by dropping @n@ binders.
type Suffix :: Nat -> List Entry -> List Entry -> Type
data Suffix n g0 g where
    SufRefl :: Suffix Zero g g
    SufCons :: Suffix n g0 g -> Suffix (Succ n) g0 (b : g)

-- | @StrictSuffix g0 g@: @g0@ is a strict suffix of @g@ (at least one binder dropped).
type StrictSuffix :: List Entry -> List Entry -> Type
data StrictSuffix g0 g where
    SSufStep :: Suffix n g0 g -> StrictSuffix g0 (b : g)

-- | Transitivity of 'Suffix'.
suffixTrans :: Suffix n g0 g1 -> Suffix m g1 g2 -> Suffix (addNat m n) g0 g2
suffixTrans s SufRefl = s
suffixTrans s (SufCons r) = SufCons (suffixTrans s r)

-- | Relaxing contexts preserves 'Suffix'.
suffixRel :: Suffix n g0 g -> Suffix n (relCtx g0) (relCtx g)
suffixRel SufRefl = SufRefl
suffixRel (SufCons s) = SufCons (suffixRel s)

-- | Relaxing contexts preserves 'StrictSuffix'.
strictSuffixRel :: StrictSuffix g0 g -> StrictSuffix (relCtx g0) (relCtx g)
strictSuffixRel (SSufStep s) = SSufStep (suffixRel s)

-- | A suffix has length at most that of the full context.
suffixLenLE :: foreach (g0 :: List Entry) -> Suffix n g0 g -> LE (lenCtx g0) (lenCtx g)
suffixLenLE g0 SufRefl = leRefl (lenCtx g0)
suffixLenLE g0 (SufCons s) = leSuccR (suffixLenLE g0 s)

-- | A strict suffix has strictly smaller length than the full context.
strictSuffixLen :: foreach (g0 :: List Entry) -> StrictSuffix g0 g -> LTNat (lenCtx g0) (lenCtx g)
strictSuffixLen g0 (SSufStep s) = LESucc (suffixLenLE g0 s)

-- | Shift a kind @n@ times at cutoff @Zero@.
shiftKindN :: Nat -> Kind -> Kind
shiftKindN Zero k = k
shiftKindN (Succ n) k = shiftKind Zero (shiftKindN n k)

-- | Shift a context entry @n@ times at cutoff @Zero@.
shiftEntryN :: Nat -> Entry -> Entry
shiftEntryN Zero en = en
shiftEntryN (Succ n) en = shiftEntry Zero (shiftEntryN n en)

-- | 'shiftEntryN' preserves 'EType'.
shiftEntryNType :: foreach (n :: Nat) (k :: Kind) -> shiftEntryN n (EType k) :~: EType (shiftKindN n k)
shiftEntryNType Zero _ = Refl
shiftEntryNType (Succ n) k = case shiftEntryNType n k of
    Refl -> Refl

-- | 'shiftEntryN' preserves 'ETerm'.
shiftEntryNTerm :: foreach (n :: Nat) (a :: Ty) -> shiftEntryN n (ETerm a) :~: ETerm (shiftTyN n a)
shiftEntryNTerm Zero _ = Refl
shiftEntryNTerm (Succ n) a = case shiftEntryNTerm n a of
    Refl -> Refl

-- | 'shiftEntryN' preserves 'ERet'.
shiftEntryNRet :: foreach (n :: Nat) (a :: Ty) -> shiftEntryN n (ERet a) :~: ERet (shiftTyN n a)
shiftEntryNRet Zero _ = Refl
shiftEntryNRet (Succ n) a = case shiftEntryNRet n a of
    Refl -> Refl

-- | 'shiftEntryN' preserves 'ETypeR'.
shiftEntryNTypeR :: foreach (n :: Nat) (a :: Ty) -> shiftEntryN n (ETypeR a) :~: ETypeR (shiftTyN n a)
shiftEntryNTypeR Zero _ = Refl
shiftEntryNTypeR (Succ n) a = case shiftEntryNTypeR n a of
    Refl -> Refl

-- | 'shiftEntryN' preserves 'ECoer'.
shiftEntryNCoer ::
    foreach (n :: Nat) (a :: Ty) (b :: Ty) ->
    shiftEntryN n (ECoer a b) :~: ECoer (shiftTyN n a) (shiftTyN n b)
shiftEntryNCoer Zero _ _ = Refl
shiftEntryNCoer (Succ n) a b = case shiftEntryNCoer n a b of
    Refl -> Refl

-- | 'shiftEntryN' preserves 'ECoerR'.
shiftEntryNCoerR ::
    foreach (n :: Nat) (a :: Ty) (b :: Ty) ->
    shiftEntryN n (ECoerR a b) :~: ECoerR (shiftTyN n a) (shiftTyN n b)
shiftEntryNCoerR Zero _ _ = Refl
shiftEntryNCoerR (Succ n) a b = case shiftEntryNCoerR n a b of
    Refl -> Refl

-- | 'shiftEntryN' preserves 'ESizeOrd'.
shiftEntryNSizeOrd :: foreach (n :: Nat) (p :: Ty) -> shiftEntryN n (ESizeOrd p) :~: ESizeOrd (shiftTyN n p)
shiftEntryNSizeOrd Zero _ = Refl
shiftEntryNSizeOrd (Succ n) p = case shiftEntryNSizeOrd n p of
    Refl -> Refl

-- | 'shiftEntryN' preserves 'ESizeSub'.
shiftEntryNSizeSub ::
    foreach (n :: Nat) (a :: Ty) (b :: Ty) ->
    shiftEntryN n (ESizeSub a b) :~: ESizeSub (shiftTyN n a) (shiftTyN n b)
shiftEntryNSizeSub Zero _ _ = Refl
shiftEntryNSizeSub (Succ n) a b = case shiftEntryNSizeSub n a b of
    Refl -> Refl

-- | 'shiftTyN' fixes a primitive type @TPrim p@.
shiftTyNPrim :: foreach (n :: Nat) (p :: PrimTy) -> shiftTyN n (TPrim p) :~: TPrim p
shiftTyNPrim Zero _ = Refl
shiftTyNPrim (Succ n) p = case shiftTyNPrim n p of
    Refl -> Refl

-- | Unweakened entry evidence recovered in the strict suffix preceding index @x@.
type SubctxEntry :: Sig -> List Entry -> Nat -> Entry -> Type
data SubctxEntry sig g x en where
    SubctxEntry ::
        Is g0 ->
        Is en0 ->
        Suffix (Succ x) g0 g ->
        Suffix (Succ x) (relCtx g0) (relCtx g) ->
        en :~: shiftEntryN (Succ x) en0 ->
        WfEntry sig g0 en0 ->
        WfEntry sig (relCtx g0) en0 ->
        WfCtx sig g0 ->
        LTNat (lenCtx g0) (lenCtx g) ->
        SubctxEntry sig g x en

-- | Extract an entry's unweakened 'WfEntry' in its strict prefix subcontext.
lookupSubctxEntry ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) ->
    WfCtx sig g ->
    LookupEntry g x en ->
    SubctxEntry sig g x en
lookupSubctxEntry _ [] _ EmptyCtx l = case l of {}
lookupSubctxEntry _ (b : g) Zero (ExtendCtx wb wg) EHere =
    SubctxEntry
        (Is g)
        (Is b)
        (SufCons SufRefl)
        (SufCons SufRefl)
        Refl
        wb
        (rxWfEntry (relaxAll g) wb)
        wg
        (LESucc (leRefl (lenCtx g)))
lookupSubctxEntry sig (_ : g) (Succ x) (ExtendCtx _ wg) (EThere l) =
    case lookupSubctxEntry sig g x wg l of
        SubctxEntry (Is g0) (Is en0) suf sufRel Refl we0 weRel0 wg0 lt ->
            SubctxEntry
                (Is g0)
                (Is en0)
                (SufCons suf)
                (SufCons sufRel)
                Refl
                we0
                weRel0
                wg0
                (leSuccR lt)

-- | Weaken an entry's evidence along any 'Suffix' proof into the enclosing context.
weakenFromSuffix ::
    foreach (sig :: Sig) (n :: Nat) (g0 :: List Entry) (g :: List Entry) (en0 :: Entry) ->
    Suffix n g0 g ->
    WfEntry sig g0 en0 ->
    WfEntry sig g (shiftEntryN n en0)
weakenFromSuffix _ Zero _ _ _ SufRefl we = we
weakenFromSuffix sig (Succ n) g0 (_ : g) en0 (SufCons s) we =
    weakenWfEntry sig g (shiftEntryN n en0) (weakenFromSuffix sig n g0 g en0 s we)

-- | Result of Lemma C.7 for an irrelevant type variable @EType k@.
type SubctxTypeVar :: Sig -> List Entry -> Nat -> Kind -> Type
data SubctxTypeVar sig g x k where
    SubctxTypeVar ::
        Is g0 ->
        Is k0 ->
        Suffix (Succ x) g0 g ->
        Suffix (Succ x) (relCtx g0) (relCtx g) ->
        k :~: shiftKindN (Succ x) k0 ->
        WfKind sig g0 k0 ->
        WfKind sig (relCtx g0) k0 ->
        WfCtx sig g0 ->
        LTNat (lenCtx g0) (lenCtx g) ->
        SubctxTypeVar sig g x k

-- | Result of Lemma C.7 for a term, retained, or relevant-type variable.
type SubctxTermVar :: Sig -> List Entry -> Nat -> Ty -> Type
data SubctxTermVar sig g x a where
    SubctxTermVar ::
        Is g0 ->
        Is a0 ->
        Suffix (Succ x) g0 g ->
        Suffix (Succ x) (relCtx g0) (relCtx g) ->
        a :~: shiftTyN (Succ x) a0 ->
        RuntimeType sig g0 a0 ->
        RuntimeType sig (relCtx g0) a0 ->
        WfCtx sig g0 ->
        LTNat (lenCtx g0) (lenCtx g) ->
        SubctxTermVar sig g x a

-- | Lemma C.7 for an irrelevant type variable (@EType k@).
lookupTypeVarSubctx ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) ->
    WfCtx sig g ->
    LookupEntry g x (EType k) ->
    SubctxTypeVar sig g x k
lookupTypeVarSubctx sig g x wg l = case lookupSubctxEntry sig g x wg l of
    SubctxEntry (Is g0) (Is en0) suf sufRel eq we0 _ wg0 lt -> case en0 of
        EType k0 -> case shiftEntryNType (Succ x) k0 of
            Refl -> case eq of
                Refl -> case we0 of
                    TypeEntry wk0 ->
                        SubctxTypeVar (Is g0) (Is k0) suf sufRel Refl wk0 (rxWfKind (relaxAll g0) wk0) wg0 lt
        ETerm a0 -> case shiftEntryNTerm (Succ x) a0 of Refl -> case eq of {}
        ERet a0 -> case shiftEntryNRet (Succ x) a0 of Refl -> case eq of {}
        ETypeR a0 -> case shiftEntryNTypeR (Succ x) a0 of Refl -> case eq of {}
        ECoer a0 b0 -> case shiftEntryNCoer (Succ x) a0 b0 of Refl -> case eq of {}
        ECoerR a0 b0 -> case shiftEntryNCoerR (Succ x) a0 b0 of Refl -> case eq of {}
        ESizeOrd p0 -> case shiftEntryNSizeOrd (Succ x) p0 of Refl -> case eq of {}
        ESizeSub a0 b0 -> case shiftEntryNSizeSub (Succ x) a0 b0 of Refl -> case eq of {}

-- | Lemma C.7 for an ordinary term variable (@ETerm a@).
lookupTermVarSubctx ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) ->
    WfCtx sig g ->
    LookupEntry g x (ETerm a) ->
    SubctxTermVar sig g x a
lookupTermVarSubctx sig g x wg l = case lookupSubctxEntry sig g x wg l of
    SubctxEntry (Is g0) (Is en0) suf sufRel eq we0 _ wg0 lt -> case en0 of
        ETerm a0 -> case shiftEntryNTerm (Succ x) a0 of
            Refl -> case eq of
                Refl -> case we0 of
                    TermEntry r0 ->
                        SubctxTermVar (Is g0) (Is a0) suf sufRel Refl r0 (rxRuntime (relaxAll g0) r0) wg0 lt
        EType k0 -> case shiftEntryNType (Succ x) k0 of Refl -> case eq of {}
        ERet a0 -> case shiftEntryNRet (Succ x) a0 of Refl -> case eq of {}
        ETypeR a0 -> case shiftEntryNTypeR (Succ x) a0 of Refl -> case eq of {}
        ECoer a0 b0 -> case shiftEntryNCoer (Succ x) a0 b0 of Refl -> case eq of {}
        ECoerR a0 b0 -> case shiftEntryNCoerR (Succ x) a0 b0 of Refl -> case eq of {}
        ESizeOrd p0 -> case shiftEntryNSizeOrd (Succ x) p0 of Refl -> case eq of {}
        ESizeSub a0 b0 -> case shiftEntryNSizeSub (Succ x) a0 b0 of Refl -> case eq of {}

-- | Lemma C.7 for a retained term variable (@ERet a@).
lookupRetVarSubctx ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) ->
    WfCtx sig g ->
    LookupEntry g x (ERet a) ->
    SubctxTermVar sig g x a
lookupRetVarSubctx sig g x wg l = case lookupSubctxEntry sig g x wg l of
    SubctxEntry (Is g0) (Is en0) suf sufRel eq we0 _ wg0 lt -> case en0 of
        ERet a0 -> case shiftEntryNRet (Succ x) a0 of
            Refl -> case eq of
                Refl -> case we0 of
                    RetEntry r0 ->
                        SubctxTermVar (Is g0) (Is a0) suf sufRel Refl r0 (rxRuntime (relaxAll g0) r0) wg0 lt
        EType k0 -> case shiftEntryNType (Succ x) k0 of Refl -> case eq of {}
        ETerm a0 -> case shiftEntryNTerm (Succ x) a0 of Refl -> case eq of {}
        ETypeR a0 -> case shiftEntryNTypeR (Succ x) a0 of Refl -> case eq of {}
        ECoer a0 b0 -> case shiftEntryNCoer (Succ x) a0 b0 of Refl -> case eq of {}
        ECoerR a0 b0 -> case shiftEntryNCoerR (Succ x) a0 b0 of Refl -> case eq of {}
        ESizeOrd p0 -> case shiftEntryNSizeOrd (Succ x) p0 of Refl -> case eq of {}
        ESizeSub a0 b0 -> case shiftEntryNSizeSub (Succ x) a0 b0 of Refl -> case eq of {}

-- | Lemma C.7 for a relevant type variable (@ETypeR a@).
lookupRelVarSubctx ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) ->
    WfCtx sig g ->
    LookupEntry g x (ETypeR a) ->
    SubctxTermVar sig g x a
lookupRelVarSubctx sig g x wg l = case lookupSubctxEntry sig g x wg l of
    SubctxEntry (Is g0) (Is en0) suf sufRel eq we0 _ wg0 lt -> case en0 of
        ETypeR a0 -> case shiftEntryNTypeR (Succ x) a0 of
            Refl -> case eq of
                Refl -> case we0 of
                    RelevantEntry r0 ->
                        SubctxTermVar (Is g0) (Is a0) suf sufRel Refl r0 (rxRuntime (relaxAll g0) r0) wg0 lt
        EType k0 -> case shiftEntryNType (Succ x) k0 of Refl -> case eq of {}
        ETerm a0 -> case shiftEntryNTerm (Succ x) a0 of Refl -> case eq of {}
        ERet a0 -> case shiftEntryNRet (Succ x) a0 of Refl -> case eq of {}
        ECoer a0 b0 -> case shiftEntryNCoer (Succ x) a0 b0 of Refl -> case eq of {}
        ECoerR a0 b0 -> case shiftEntryNCoerR (Succ x) a0 b0 of Refl -> case eq of {}
        ESizeOrd p0 -> case shiftEntryNSizeOrd (Succ x) p0 of Refl -> case eq of {}
        ESizeSub a0 b0 -> case shiftEntryNSizeSub (Succ x) a0 b0 of Refl -> case eq of {}

-- | Result of Lemma C.8 for a nominal coercion variable (@ECoer a b@).
type SubctxCoerVar :: Sig -> List Entry -> Nat -> Ty -> Ty -> Type
data SubctxCoerVar sig g x a b where
    SubctxCoerVar ::
        Is g0 ->
        Is a0 ->
        Is b0 ->
        Suffix (Succ x) g0 g ->
        Suffix (Succ x) (relCtx g0) (relCtx g) ->
        a :~: shiftTyN (Succ x) a0 ->
        b :~: shiftTyN (Succ x) b0 ->
        HasKind sig g0 a0 k1 ->
        HasKind sig g0 b0 k2 ->
        HasKind sig (relCtx g0) a0 k1 ->
        HasKind sig (relCtx g0) b0 k2 ->
        WfCtx sig g0 ->
        LTNat (lenCtx g0) (lenCtx g) ->
        SubctxCoerVar sig g x a b

-- | Result of Lemma C.8 for a representational coercion variable (@ECoerR a b@).
type SubctxRepVar :: Sig -> List Entry -> Nat -> Ty -> Ty -> Type
data SubctxRepVar sig g x a b where
    SubctxRepLifted ::
        Is g0 ->
        Is a0 ->
        Is b0 ->
        Suffix (Succ x) g0 g ->
        Suffix (Succ x) (relCtx g0) (relCtx g) ->
        a :~: shiftTyN (Succ x) a0 ->
        b :~: shiftTyN (Succ x) b0 ->
        HasKind sig g0 a0 KType ->
        HasKind sig g0 b0 KType ->
        HasKind sig (relCtx g0) a0 KType ->
        HasKind sig (relCtx g0) b0 KType ->
        WfCtx sig g0 ->
        LTNat (lenCtx g0) (lenCtx g) ->
        SubctxRepVar sig g x a b
    SubctxRepPrim ::
        Is g0 ->
        Suffix (Succ x) g0 g ->
        Suffix (Succ x) (relCtx g0) (relCtx g) ->
        a :~: TPrim p ->
        b :~: TPrim q ->
        primRep p :~: primRep q ->
        WfCtx sig g0 ->
        LTNat (lenCtx g0) (lenCtx g) ->
        SubctxRepVar sig g x a b

-- | Lemma C.8 for a nominal coercion variable (@ECoer a b@).
lookupCoerVarSubctx ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) ->
    WfCtx sig g ->
    LookupEntry g x (ECoer a b) ->
    SubctxCoerVar sig g x a b
lookupCoerVarSubctx sig g x wg l = case lookupSubctxEntry sig g x wg l of
    SubctxEntry (Is g0) (Is en0) suf sufRel eq we0 _ wg0 lt -> case en0 of
        ECoer a0 b0 -> case shiftEntryNCoer (Succ x) a0 b0 of
            Refl -> case eq of
                Refl -> case we0 of
                    NomEntry ka0 kb0 ->
                        SubctxCoerVar
                            (Is g0)
                            (Is a0)
                            (Is b0)
                            suf
                            sufRel
                            Refl
                            Refl
                            ka0
                            kb0
                            (rxKind (relaxAll g0) ka0)
                            (rxKind (relaxAll g0) kb0)
                            wg0
                            lt
        EType k0 -> case shiftEntryNType (Succ x) k0 of Refl -> case eq of {}
        ETerm a0 -> case shiftEntryNTerm (Succ x) a0 of Refl -> case eq of {}
        ERet a0 -> case shiftEntryNRet (Succ x) a0 of Refl -> case eq of {}
        ETypeR a0 -> case shiftEntryNTypeR (Succ x) a0 of Refl -> case eq of {}
        ECoerR a0 b0 -> case shiftEntryNCoerR (Succ x) a0 b0 of Refl -> case eq of {}
        ESizeOrd p0 -> case shiftEntryNSizeOrd (Succ x) p0 of Refl -> case eq of {}
        ESizeSub a0 b0 -> case shiftEntryNSizeSub (Succ x) a0 b0 of Refl -> case eq of {}

-- | Lemma C.8 for a representational coercion variable (@ECoerR a b@).
lookupRepVarSubctx ::
    foreach (sig :: Sig) (g :: List Entry) (x :: Nat) ->
    WfCtx sig g ->
    LookupEntry g x (ECoerR a b) ->
    SubctxRepVar sig g x a b
lookupRepVarSubctx sig g x wg l = case lookupSubctxEntry sig g x wg l of
    SubctxEntry (Is g0) (Is en0) suf sufRel eq we0 _ wg0 lt -> case en0 of
        ECoerR a0 b0 -> case shiftEntryNCoerR (Succ x) a0 b0 of
            Refl -> case eq of
                Refl -> case we0 of
                    RepEntry ka0 kb0 ->
                        SubctxRepLifted
                            (Is g0)
                            (Is a0)
                            (Is b0)
                            suf
                            sufRel
                            Refl
                            Refl
                            ka0
                            kb0
                            (rxKind (relaxAll g0) ka0)
                            (rxKind (relaxAll g0) kb0)
                            wg0
                            lt
                    RepPrimEntry repEq -> case a0 of
                        TPrim p -> case b0 of
                            TPrim q -> case shiftTyNPrim (Succ x) p of
                                Refl -> case shiftTyNPrim (Succ x) q of
                                    Refl -> SubctxRepPrim (Is g0) suf sufRel Refl Refl repEq wg0 lt
        EType k0 -> case shiftEntryNType (Succ x) k0 of Refl -> case eq of {}
        ETerm a0 -> case shiftEntryNTerm (Succ x) a0 of Refl -> case eq of {}
        ERet a0 -> case shiftEntryNRet (Succ x) a0 of Refl -> case eq of {}
        ETypeR a0 -> case shiftEntryNTypeR (Succ x) a0 of Refl -> case eq of {}
        ECoer a0 b0 -> case shiftEntryNCoer (Succ x) a0 b0 of Refl -> case eq of {}
        ESizeOrd p0 -> case shiftEntryNSizeOrd (Succ x) p0 of Refl -> case eq of {}
        ESizeSub a0 b0 -> case shiftEntryNSizeSub (Succ x) a0 b0 of Refl -> case eq of {}
