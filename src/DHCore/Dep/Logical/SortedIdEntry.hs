{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- Note [Sorted contexts]
~~~~~~~~~~~~~~~~~~~~~~~~~
'IdFixes' (see Note [The identity typed list] in "DHCore.Dep.Logical.SubstId")
asks that the identity list fixes each entry of a context. This module
proves 'IdFixes' from sortedness. An entry @en@ of @en : g@ lives in @g@. So
its contents must be sorted for the classes of @g@ ('SortedEntry'). The four
sort laws of "DHCore.Dep.Logical.SortedIdKernel" then give the equation of
each entry.

A typed context is sorted. The proof of this is the fold of 13b-4b, slice 3.
Until it exists, 'SortedCtx' is a hypothesis in the same way as 'IdFixes'.
Size entries have no constructor, as for 'IdWf'.

'idFixes' reads the context only through 'LogicalWfCtx', for the class of each
entry. It needs no 'IdWf'. 'idSubSorted' still needs 'IdWf' for 'idSub', which
uses the runtime types of 'IdWf'.
-}
module DHCore.Dep.Logical.SortedIdEntry (
    SortedEntry (..),
    SortedCtx (..),
    idFixes (..),
    idSubSorted (..),
    idSubLogTermsSorted (..),
) where

import DHCore.Dep.Logical.NbE (lenEntries (..))
import DHCore.Dep.Logical.SortedId (SortedL (..))
import DHCore.Dep.Logical.SortedIdKernel
import DHCore.Dep.Logical.Subst (SubLogTerms (..), SubOk (..))
import DHCore.Dep.Logical.SubstId
import DHCore.Dep.Logical.SubstIdList
import DHCore.Dep.Logical.Typing (LogicalWfCtx (..))
import DHCore.Dep.Sig (Sig)
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Syntax.Desc (toDescK, toDescTy)
import DHCore.Dep.Typing (Entry (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The contents of an entry are sorted for the context that the entry lives in.
type SortedEntry :: List Entry -> Entry -> Type
data SortedEntry g en where
    SEType :: SortedL Zero (clsList g) (toDescK k) -> SortedEntry g (EType k)
    SETerm :: SortedL Zero (clsList g) (toDescTy a) -> SortedEntry g (ETerm a)
    SERet :: SortedL Zero (clsList g) (toDescTy a) -> SortedEntry g (ERet a)
    SETypeR :: SortedL Zero (clsList g) (toDescTy a) -> SortedEntry g (ETypeR a)
    SECoer :: SortedL Zero (clsList g) (toDescTy t1) -> SortedL Zero (clsList g) (toDescTy t2) -> SortedEntry g (ECoer t1 t2)
    SECoerR :: SortedL Zero (clsList g) (toDescTy t1) -> SortedL Zero (clsList g) (toDescTy t2) -> SortedEntry g (ECoerR t1 t2)
    SESizeOrd :: SortedL Zero (clsList g) (toDescTy p) -> SortedEntry g (ESizeOrd p)
    SESizeSub :: SortedL Zero (clsList g) (toDescTy a) -> SortedL Zero (clsList g) (toDescTy b) -> SortedEntry g (ESizeSub a b)

-- | Every entry of a context is sorted.
type SortedCtx :: List Entry -> Type
data SortedCtx g where
    SCNil :: SortedCtx []
    SCCons :: SortedEntry g en -> SortedCtx g -> SortedCtx (en : g)

-- | A sorted 'LogicalWfCtx' satisfies 'IdFixes'.
idFixes :: forall sig. foreach (g :: List Entry) -> LogicalWfCtx sig g -> SortedCtx g -> IdFixes g
idFixes [] LWCNil SCNil = IFNil
idFixes (EType k : g) wf (SCCons (SEType s) sc) =
    IFCons (case idLawK g k (lwcTail wf) s of Refl -> Refl) (idFixes g (lwcTail wf) sc)
idFixes (ETerm a : g) wf (SCCons (SETerm s) sc) =
    IFCons (case idLawTy g a (lwcTail wf) s of Refl -> Refl) (idFixes g (lwcTail wf) sc)
idFixes (ERet a : g) wf (SCCons (SERet s) sc) =
    IFCons (case idLawTy g a (lwcTail wf) s of Refl -> Refl) (idFixes g (lwcTail wf) sc)
idFixes (ETypeR a : g) wf (SCCons (SETypeR s) sc) =
    IFCons (case idLawTy g a (lwcTail wf) s of Refl -> Refl) (idFixes g (lwcTail wf) sc)
idFixes (ECoer t1 t2 : g) wf (SCCons (SECoer s1 s2) sc) =
    IFCons (case idLawTy g t1 (lwcTail wf) s1 of Refl -> case idLawTy g t2 (lwcTail wf) s2 of Refl -> Refl) (idFixes g (lwcTail wf) sc)
idFixes (ECoerR t1 t2 : g) wf (SCCons (SECoerR s1 s2) sc) =
    IFCons (case idLawTy g t1 (lwcTail wf) s1 of Refl -> case idLawTy g t2 (lwcTail wf) s2 of Refl -> Refl) (idFixes g (lwcTail wf) sc)

-- | The identity typed list of a sorted context.
idSubSorted :: foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> LogicalWfCtx sig g -> IdWf sig g -> SubOk sig g (idSL g) g
idSubSorted sig g sc lw wf = idSub sig g (idFixes g lw sc) wf

-- | The identity term hits of a sorted context.
idSubLogTermsSorted :: foreach (sig :: Sig) (g :: List Entry) -> SortedCtx g -> LogicalWfCtx sig g -> IdWf sig g -> SubLogTerms sig g (idSL g) g
idSubLogTermsSorted sig g sc lw wf = idSubLogTerms sig g (idFixes g lw sc) wf
