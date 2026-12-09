{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Sortedness and the shift of one variable]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A shift at @Zero@ makes a gap for a new variable 0. The new variable does
not occur in the shifted term. So a term that is sorted for the classes @cs@
is sorted for @cls : cs@, whatever the class @cls@ is ('sortedShift0').
The inverse holds too: if @shift0 t@ is sorted from cutoff @Succ c@, then
@t@ is sorted from cutoff @c@ ('sortedUnshift'). A result type that a typing
rule mentions only through its shifted copy, for example the body type of
'TyUnpack', is sorted by 'sortedUnshift'.

'lookupSorted' uses 'sortedShift0': an entry of a sorted context is shifted
past each entry above it.
-}
module DHCore.Dep.Logical.SortedShift (
    sConInv (..),
    argsHead (..),
    argsTail (..),
    argOneInv (..),
    argUnderOneInv (..),
    tmsHead (..),
    tmsTl (..),
    occShiftSelf (..),
    sortedShift0 (..),
    sortedUnshift (..),
    shiftEntrySorted (..),
    lookupSorted (..),
    clsRelEntry (..),
    clsRel (..),
    relS (..),
    relSC (..),
) where

import DHCore.Arith (Dich (..), LE (..), dich, invLESucc, leRefl, leSuccR, leTrans, shiftVarGe, shiftVarLt)
import DHCore.Dep.Context (Is (..), entryAt (..))
import DHCore.Dep.Desc (Arg4 (..), Tm4 (..), shiftArg4 (..), shiftArgs4 (..), shiftTm4 (..), shiftTms4 (..))
import DHCore.Dep.Logical.SortedComb
import DHCore.Dep.Logical.SortedId
import DHCore.Dep.Logical.SortedIdEntry (SortedCtx (..), SortedEntry (..))
import DHCore.Dep.Logical.SortedIdKernel (clsList (..), clsOf (..))
import DHCore.Dep.Logical.SortedSubst (occShiftArgs (..), occShiftTm (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Syntax.Desc (toDescK (..), toDescTy (..))
import DHCore.Dep.Syntax.DescLaws (toShiftK (..), toShiftTy (..))
import DHCore.Dep.Typing (Entry (..), LookupEntry (..), relCtx (..), relEntry (..), shiftEntry (..))
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (Neq (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The arguments of a sorted constructor are sorted.
sConInv :: forall {tag} c cs (tg :: tag) (as :: List (Arg4 tag)). SortedL c cs (DCon tg as) -> SortedArgs c cs as
sConInv SortNil = SArgsNil
sConInv (SortCons (OccCon4 o) r) = SArgsCons o (sConInv r)

-- | The first field of sorted fields.
argsHead :: forall {tag} c cs (a :: Arg4 tag) as. SortedArgs c cs (a : as) -> SortedArg c cs a
argsHead SArgsNil = SArgNil
argsHead (SArgsCons (OccArgsCons4 o _) r) = SArgCons o (argsHead r)

-- | The other fields of sorted fields.
argsTail :: forall {tag} c cs (a :: Arg4 tag) as. SortedArgs c cs (a : as) -> SortedArgs c cs as
argsTail SArgsNil = SArgsNil
argsTail (SArgsCons (OccArgsCons4 _ os) r) = SArgsCons os (argsTail r)

-- | The term of a sorted field with one term.
argOneInv :: forall {tag} c cs (t :: Tm4 tag). SortedArg c cs (AOne t) -> SortedL c cs t
argOneInv SArgNil = SortNil
argOneInv (SArgCons (OccOne4 o) r) = SortCons o (argOneInv r)

-- | The term of a sorted field with one term under a binder.
argUnderOneInv :: forall {tag} c cs (t :: Tm4 tag). SortedArg c cs (AUnder (AOne t)) -> SortedL (Succ c) cs t
argUnderOneInv SArgNil = SortNil
argUnderOneInv (SArgCons (OccUnder4 (OccOne4 o)) r) = SortCons o (argUnderOneInv r)

-- | The first term of sorted terms.
tmsHead :: forall {tag} c cs (t :: Tm4 tag) ts. SortedTms c cs (t : ts) -> SortedL c cs t
tmsHead STmsNil = SortNil
tmsHead (STmsCons (OccTmsCons4 o _) r) = SortCons o (tmsHead r)

-- | The other terms of sorted terms.
tmsTl :: forall {tag} c cs (t :: Tm4 tag) ts. SortedTms c cs (t : ts) -> SortedTms c cs ts
tmsTl STmsNil = STmsNil
tmsTl (STmsCons (OccTmsCons4 _ os) r) = STmsCons os (tmsTl r)

-- | The shifted variable does not occur at the cutoff of the shift.
occShiftSelf :: forall {tag} cls. foreach (d :: Nat) (t :: Tm4 tag) -> OccTm4 d cls (shiftTm4 d t)
occShiftSelf d (DVar _ x) = case dich d x of
    DichLe dx -> case shiftVarGe d x dx of
        Refl -> OccNeq4 (NeqLt (LESucc dx))
    DichGt xd -> case shiftVarLt d x xd of
        Refl -> OccNeq4 (NeqGt xd)
occShiftSelf d (DCon _ as) = OccCon4 (occShiftSelfArgs d as)

-- | 'occShiftSelf' on a list of terms.
occShiftSelfTms :: forall {tag} cls. foreach (d :: Nat) (ts :: List (Tm4 tag)) -> OccTms4 d cls (shiftTms4 d ts)
occShiftSelfTms _ [] = OccTmsNil4
occShiftSelfTms d (t : ts) = OccTmsCons4 (occShiftSelf d t) (occShiftSelfTms d ts)

-- | 'occShiftSelf' on one constructor field.
occShiftSelfArg :: forall {tag} cls. foreach (d :: Nat) (a :: Arg4 tag) -> OccArg4 d cls (shiftArg4 d a)
occShiftSelfArg d (AOne t) = OccOne4 (occShiftSelf d t)
occShiftSelfArg d (AMany ts) = OccMany4 (occShiftSelfTms d ts)
occShiftSelfArg d (AUnder a) = OccUnder4 (occShiftSelfArg (Succ d) a)

-- | 'occShiftSelf' on a list of constructor fields.
occShiftSelfArgs :: forall {tag} cls. foreach (d :: Nat) (as :: List (Arg4 tag)) -> OccArgs4 d cls (shiftArgs4 d as)
occShiftSelfArgs _ [] = OccArgsNil4
occShiftSelfArgs d (a : as) = OccArgsCons4 (occShiftSelfArg d a) (occShiftSelfArgs d as)

-- | The unshift of an occurrence at @Succ e@ is an occurrence at @e@.
occUnshift :: forall {tag} cls. foreach (d :: Nat) (e :: Nat) (t :: Tm4 tag) -> LE d e -> OccTm4 (Succ e) cls (shiftTm4 d t) -> OccTm4 e cls t
occUnshift d e (DVar _ x) le o = case dich d x of
    DichLe dx -> case shiftVarGe d x dx of
        Refl -> case o of
            OccHit4 acc -> OccHit4 acc
            OccNeq4 (NeqLt lt) -> OccNeq4 (NeqLt (invLESucc lt))
            OccNeq4 (NeqGt lt) -> OccNeq4 (NeqGt (invLESucc lt))
    DichGt xd -> OccNeq4 (NeqGt (leTrans xd le))
occUnshift d e (DCon _ as) le (OccCon4 o) = OccCon4 (occUnshiftArgs d e as le o)

-- | 'occUnshift' on a list of terms.
occUnshiftTms :: forall {tag} cls. foreach (d :: Nat) (e :: Nat) (ts :: List (Tm4 tag)) -> LE d e -> OccTms4 (Succ e) cls (shiftTms4 d ts) -> OccTms4 e cls ts
occUnshiftTms _ _ [] _ OccTmsNil4 = OccTmsNil4
occUnshiftTms d e (t : ts) le (OccTmsCons4 o os) = OccTmsCons4 (occUnshift d e t le o) (occUnshiftTms d e ts le os)

-- | 'occUnshift' on one constructor field.
occUnshiftArg :: forall {tag} cls. foreach (d :: Nat) (e :: Nat) (a :: Arg4 tag) -> LE d e -> OccArg4 (Succ e) cls (shiftArg4 d a) -> OccArg4 e cls a
occUnshiftArg d e (AOne t) le (OccOne4 o) = OccOne4 (occUnshift d e t le o)
occUnshiftArg d e (AMany ts) le (OccMany4 o) = OccMany4 (occUnshiftTms d e ts le o)
occUnshiftArg d e (AUnder a) le (OccUnder4 o) = OccUnder4 (occUnshiftArg (Succ d) (Succ e) a (LESucc le) o)

-- | 'occUnshift' on a list of constructor fields.
occUnshiftArgs :: forall {tag} cls. foreach (d :: Nat) (e :: Nat) (as :: List (Arg4 tag)) -> LE d e -> OccArgs4 (Succ e) cls (shiftArgs4 d as) -> OccArgs4 e cls as
occUnshiftArgs _ _ [] _ OccArgsNil4 = OccArgsNil4
occUnshiftArgs d e (a : as) le (OccArgsCons4 o os) = OccArgsCons4 (occUnshiftArg d e a le o) (occUnshiftArgs d e as le os)

-- | A shift at @Zero@ moves the cutoff of a sorted term up by one.
sortedShiftL :: forall {tag} cs. foreach (c :: Nat) (t :: Tm4 tag) -> SortedL c cs t -> SortedL (Succ c) cs (shiftTm4 Zero t)
sortedShiftL _ _ SortNil = SortNil
sortedShiftL c t (SortCons o r) = SortCons (occShiftTm Zero c t LEZero o) (sortedShiftL (Succ c) t r)

-- | A shifted sorted term is sorted for one more class.
sortedShift0 :: forall {tag} cls cs. foreach (t :: Tm4 tag) -> SortedL Zero cs t -> SortedL Zero (cls : cs) (shiftTm4 Zero t)
sortedShift0 t s = SortCons (occShiftSelf Zero t) (sortedShiftL Zero t s)

-- | The inverse of a shift at @Zero@ is sorted one cutoff lower.
sortedUnshift :: forall {tag} cs. foreach (c :: Nat) (t :: Tm4 tag) -> SortedL (Succ c) cs (shiftTm4 Zero t) -> SortedL c cs t
sortedUnshift _ _ SortNil = SortNil
sortedUnshift c t (SortCons o r) = SortCons (occUnshift Zero c t LEZero o) (sortedUnshift (Succ c) t r)

-- | Shifting a sorted entry past a new entry keeps it sorted.
shiftEntrySorted :: forall g. foreach (b :: Entry) (en :: Entry) -> SortedEntry g en -> SortedEntry (b : g) (shiftEntry Zero en)
shiftEntrySorted _ (EType k) (SEType s) = case toShiftK Zero k of
    Refl -> SEType (sortedShift0 (toDescK k) s)
shiftEntrySorted _ (ETerm a) (SETerm s) = case toShiftTy Zero a of
    Refl -> SETerm (sortedShift0 (toDescTy a) s)
shiftEntrySorted _ (ERet a) (SERet s) = case toShiftTy Zero a of
    Refl -> SERet (sortedShift0 (toDescTy a) s)
shiftEntrySorted _ (ETypeR a) (SETypeR s) = case toShiftTy Zero a of
    Refl -> SETypeR (sortedShift0 (toDescTy a) s)
shiftEntrySorted _ (ECoer t1 t2) (SECoer s1 s2) = case toShiftTy Zero t1 of
    Refl -> case toShiftTy Zero t2 of
        Refl -> SECoer (sortedShift0 (toDescTy t1) s1) (sortedShift0 (toDescTy t2) s2)
shiftEntrySorted _ (ECoerR t1 t2) (SECoerR s1 s2) = case toShiftTy Zero t1 of
    Refl -> case toShiftTy Zero t2 of
        Refl -> SECoerR (sortedShift0 (toDescTy t1) s1) (sortedShift0 (toDescTy t2) s2)
shiftEntrySorted _ (ESizeOrd p) (SESizeOrd s) = case toShiftTy Zero p of
    Refl -> SESizeOrd (sortedShift0 (toDescTy p) s)
shiftEntrySorted _ (ESizeSub a b) (SESizeSub s1 s2) = case toShiftTy Zero a of
    Refl -> case toShiftTy Zero b of
        Refl -> SESizeSub (sortedShift0 (toDescTy a) s1) (sortedShift0 (toDescTy b) s2)

-- | The entry that a lookup finds is sorted in a sorted context.
lookupSorted :: forall x en. foreach (g :: List Entry) -> LookupEntry g x en -> SortedCtx g -> SortedEntry g en
lookupSorted (b : _) EHere (SCCons s _) = shiftEntrySorted b b s
lookupSorted (b : g) (EThere l) (SCCons _ sc) = case entryAt g l of
    Is en0 -> shiftEntrySorted b en0 (lookupSorted g l sc)
lookupSorted [] l _ = case l of {}

-- | 'relEntry' keeps the class of an entry.
clsRelEntry :: foreach (en :: Entry) -> clsOf (relEntry en) :~: clsOf en
clsRelEntry (EType KType) = Refl
clsRelEntry (EType (KUnboxed _)) = Refl
clsRelEntry (EType (KTy _)) = Refl
clsRelEntry (EType (KFun _ _ _)) = Refl
clsRelEntry (EType (KCoFun _ _ _)) = Refl
clsRelEntry (ETerm _) = Refl
clsRelEntry (ERet _) = Refl
clsRelEntry (ETypeR _) = Refl
clsRelEntry (ECoer _ _) = Refl
clsRelEntry (ECoerR _ _) = Refl
clsRelEntry (ESizeOrd _) = Refl
clsRelEntry (ESizeSub _ _) = Refl

-- | 'relCtx' keeps the classes of a context.
clsRel :: foreach (g :: List Entry) -> clsList (relCtx g) :~: clsList g
clsRel [] = Refl
clsRel (en : g) = case clsRelEntry en of
    Refl -> case clsRel g of
        Refl -> Refl

-- | Sortedness in 'relCtx' @g@ is sortedness in @g@.
relS :: forall {tag} (t :: Tm4 tag). foreach (g :: List Entry) -> SortedIn (relCtx g) t -> SortedIn g t
relS g s = case clsRel g of
    Refl -> s

-- | The 'relEntry' of a sorted entry is sorted in 'relCtx' @g@.
relEntrySorted :: foreach (g :: List Entry) (en :: Entry) -> SortedEntry g en -> SortedEntry (relCtx g) (relEntry en)
relEntrySorted g (EType KType) (SEType s) = case clsRel g of Refl -> SEType s
relEntrySorted g (EType (KUnboxed _)) (SEType s) = case clsRel g of Refl -> SEType s
relEntrySorted g (EType (KTy _)) (SEType s) = case clsRel g of Refl -> SETypeR (argOneInv (argsHead (sConInv s)))
relEntrySorted g (EType (KFun _ _ _)) (SEType s) = case clsRel g of Refl -> SEType s
relEntrySorted g (EType (KCoFun _ _ _)) (SEType s) = case clsRel g of Refl -> SEType s
relEntrySorted g (ETerm _) (SETerm s) = case clsRel g of Refl -> SETerm s
relEntrySorted g (ERet _) (SERet s) = case clsRel g of Refl -> SERet s
relEntrySorted g (ETypeR _) (SETypeR s) = case clsRel g of Refl -> SETypeR s
relEntrySorted g (ECoer _ _) (SECoer s1 s2) = case clsRel g of Refl -> SECoer s1 s2
relEntrySorted g (ECoerR _ _) (SECoerR s1 s2) = case clsRel g of Refl -> SECoerR s1 s2
relEntrySorted g (ESizeOrd _) (SESizeOrd s) = case clsRel g of Refl -> SESizeOrd s
relEntrySorted g (ESizeSub _ _) (SESizeSub s1 s2) = case clsRel g of Refl -> SESizeSub s1 s2

-- | A sorted context gives a sorted 'relCtx'.
relSC :: foreach (g :: List Entry) -> SortedCtx g -> SortedCtx (relCtx g)
relSC [] SCNil = SCNil
relSC (b : g) (SCCons s sc) = SCCons (relEntrySorted g b s) (relSC g sc)
