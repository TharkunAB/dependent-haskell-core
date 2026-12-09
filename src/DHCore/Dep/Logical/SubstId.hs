{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Wno-unused-matches #-}

{- Note [The identity typed list]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'idSL' @g@ is the identity list of the context @g@. For the entry at depth @j@
it holds the variable @j@ in the form of the sort of the entry ('idK' and
'idE'). The tail is the identity list of the rest of the context, shifted
by one at cutoff 'Zero' ('shiftSL'). So the replacement of the entry at
depth @j@ is shifted @j@ times.

'idSub' proves @SubOk sig g (idSL g) g@ and 'idSubLogTerms' proves
@SubLogTerms sig g (idSL g) g@, by induction on @g@. The tail of a step is the
identity of the rest of the context, weakened by one entry ('wkSub',
'wkSubLogTerms'). The weakening of a typed list needs the commutation of the
action with the weakening of the target ('actEntryShift' in
"DHCore.Dep.Logical.SubActionWk"), because the entry of each 'Hit' in the
weakened list is the shifted entry of the old one. The head is the variable
at depth 0. Its 'Hit' is the variable typing of its sort ('TyVar', 'TyVarR',
'TyVarTR', 'KVarT', 'KVarTR', 'CVar', 'RCVar' with 'EHere').

Two hypotheses are retained, and both are obligations, not laws.

  * 'IdFixes' @g@ is the identity law on the entries of @g@: the identity list
    of the tail leaves the entry of each head unchanged. The law holds for
    well-sorted syntax. The kernel has no sortedness predicate (Note [The list
    action] in "DHCore.Dep.Logical.SubAction"). To discharge 'IdFixes' for
    every well-formed logical context is follow-up 13b-4b.
  * 'IdWf' @sig g@ holds the data that the logical half needs. 'idSub' and
    'idSubLogTerms' keep it. The identity law ('IdFixes') does not need it: it
    reads only the class of each entry, from 'LogicalWfCtx' (see
    "DHCore.Dep.Logical.SortedIdEntry"). It is
    'LogicalWfCtx' with the level fixed to 'L0' for term entries. A
    'LogicalWfCtx' entry for a term has a kinding at an arbitrary level, but
    a variable of 'LogicalTermHit' needs a runtime type at 'L0'. 'IdWf' has no
    size entry. A size entry has a kernel 'Hit', but no 'LogicalTypeHit', and
    so it has no place in a 'SubOk'.
-}
module DHCore.Dep.Logical.SubstId (
    IdWf (..),
    idWfTail (..),
    hitWk (..),
    lrtWk (..),
    wkSub (..),
    wkSubLogTerms (..),
    idHit (..),
    idLth (..),
    idLtm (..),
    idSub (..),
    idSubLogTerms (..),
) where

import DHCore.Dep.Context (Insert (..))
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), SubList (..), lenEntries (..), logicalKindWk (..), lthWk (..))
import DHCore.Dep.Logical.SubAction
import DHCore.Dep.Logical.SubActionWk
import DHCore.Dep.Logical.Subst
import DHCore.Dep.Logical.SubstCompose (shiftTyAtNUnit (..))
import DHCore.Dep.Logical.SubstIdList
import DHCore.Dep.Logical.SubstTyping (LogicalSubHit (..), LogicalTermHit (..), lshWk (..))
import DHCore.Dep.Logical.Typing
import DHCore.Dep.Params (shiftUnreflect (..))
import DHCore.Dep.Retained
import DHCore.Dep.Subst (Hit (..))
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import DHCore.Dep.Weaken (coWk (..), kindWk (..), rcoWk (..), tyWk (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | The data that the identity typed list needs from a context.
type IdWf :: Sig -> List Entry -> Type
data IdWf sig g where
    IWNil :: IdWf sig []
    IWType :: IdWf sig g -> IdWf sig (EType KType : g)
    IWTypeIdx :: IdWf sig g -> IdWf sig (EType (KTy a) : g)
    IWTerm :: LogicalRuntimeType sig g L0 a -> IdWf sig g -> IdWf sig (ETerm a : g)
    IWRet :: LogicalKind sig g L0 a KType -> IdWf sig g -> IdWf sig (ERet a : g)
    IWTypeR :: LogicalKind sig g L0 a KType -> IdWf sig g -> IdWf sig (ETypeR a : g)
    IWCoer :: IdWf sig g -> IdWf sig (ECoer t1 t2 : g)
    IWCoerR :: IdWf sig g -> IdWf sig (ECoerR t1 t2 : g)

-- | The tail of an 'IdWf'.
idWfTail :: IdWf sig (en : g) -> IdWf sig g
idWfTail (IWType w) = w
idWfTail (IWTypeIdx w) = w
idWfTail (IWTerm _ w) = w
idWfTail (IWRet _ w) = w
idWfTail (IWTypeR _ w) = w
idWfTail (IWCoer w) = w
idWfTail (IWCoerR w) = w

-- | Weaken a 'Hit' by one entry at the head of the context.
hitWk ::
    foreach (sig :: Sig) (g :: List Entry) (b :: Entry) ->
    Hit sig g k0 e0 en ->
    LogicalTypeHit sig g e0 en ->
    Hit sig (b : g) (shiftRArg Zero k0) (shiftE Zero e0) (shiftEntry Zero en)
hitWk sig g _ (HitType (Is t) kd) _ =
    case shiftUnreflect Zero t of
        Refl -> case shiftTyAtNUnit (Succ Zero) Zero of
            Refl -> HitType (Is (shiftTy Zero t)) (kindWk sig Zero g t InsZ kd)
hitWk sig g _ (HitTerm (Is e) d) _ =
    case shiftTyAtNUnit (Succ Zero) Zero of
        Refl -> HitTerm (Is (shiftE Zero e)) (tyWk sig Zero g e InsZ d)
hitWk sig g _ (HitRet (Is e) d) _ =
    case shiftTyAtNUnit (Succ Zero) Zero of
        Refl -> HitRet (Is (shiftE Zero e)) (tyWk sig Zero g e InsZ d)
hitWk sig g _ (HitRep (Is k) d) _ =
    case shiftTyAtNUnit (Succ Zero) Zero of
        Refl -> HitRep (Is (shiftRCo Zero k)) (rcoWk sig Zero g k InsZ d)
hitWk sig g _ (HitCoer (Is k) d) _ =
    case shiftTyAtNUnit (Succ Zero) Zero of
        Refl -> HitCoer (Is (shiftCo Zero k)) (coWk sig Zero g k InsZ d)
hitWk _ _ _ (HitSizeOrd _ _) lth = case lth of {}
hitWk _ _ _ (HitSizeSub _ _) lth = case lth of {}
hitWk sig g _ (HitTypeR (Is t) kd d) _ =
    case shiftUnreflect Zero t of
        Refl -> case shiftTyAtNUnit (Succ Zero) Zero of
            Refl -> HitTypeR (Is (shiftTy Zero t)) (kindWk sig Zero g t InsZ kd) (tyWk sig Zero g (unreflect t) InsZ d)

-- | Weaken a runtime-type witness by one entry at the head of the context.
lrtWk ::
    foreach (sig :: Sig) (g :: List Entry) (t :: Ty) ->
    LogicalRuntimeType sig g L0 t ->
    LogicalRuntimeType sig (b : g) L0 (shiftTy Zero t)
lrtWk sig g t (LLiftedResult k) = LLiftedResult (logicalKindWk sig Zero g t InsZ k)
lrtWk _ _ _ LPrimitiveResult = LPrimitiveResult

-- | Weaken a typed list by one entry at the head of the target. See Note [The identity typed list].
wkSub ::
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (b :: Entry) ->
    SubOk sig gt sl g ->
    SubOk sig (b : gt) (shiftSL sl) g
wkSub _ _ [] SLNil _ SONil = SONil
wkSub sig gt (en : g) (SLCons _ e0 rest) b (SOCons so hit lth) =
    case actEntryShift Zero (lenEntries gt) rest en of
        Refl -> SOCons (wkSub sig gt g rest b so) (hitWk sig gt b hit lth) (lthWk sig gt e0 lth)

-- | Weaken the logical term data of a typed list by one entry at the head of the target.
wkSubLogTerms ::
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (b :: Entry) ->
    SubOk sig gt sl g ->
    SubLogTerms sig gt sl g ->
    SubLogTerms sig (b : gt) (shiftSL sl) g
wkSubLogTerms _ _ [] SLNil _ SONil SLTNil = SLTNil
wkSubLogTerms sig gt (en : g) (SLCons _ e0 rest) b (SOCons so _ lth) (SLTCons slt ltm) =
    case actEntryShift Zero (lenEntries gt) rest en of
        Refl -> SLTCons (wkSubLogTerms sig gt g rest b so slt) (case lshWk sig gt e0 (LSH lth ltm) of LSH _ ltm' -> ltm')

-- | The 'Hit' of the identity replacement of the head entry.
idHit ::
    foreach (sig :: Sig) (g :: List Entry) (en :: Entry) ->
    IdWf sig (en : g) ->
    Hit sig (en : g) (idK en) (idE en) (shiftEntry Zero en)
idHit _ _ (EType KType) (IWType _) = HitType (Is (TVar Zero)) (KVarT EHere)
idHit _ _ (EType (KTy _)) (IWTypeIdx _) = HitType (Is (TVar Zero)) (KVarT EHere)
idHit _ _ (ETerm _) (IWTerm _ _) = HitTerm (Is (EVar Zero)) (TyVar EHere)
idHit _ _ (ERet _) (IWRet _ _) = HitRet (Is (EVar Zero)) (TyVarR EHere)
idHit _ _ (ETypeR _) (IWTypeR _ _) = HitTypeR (Is (TVar Zero)) (KVarTR EHere) (TyVarTR EHere)
idHit _ _ (ECoer _ _) (IWCoer _) = HitCoer (Is (CoVar Zero)) (CVar EHere)
idHit _ _ (ECoerR _ _) (IWCoerR _) = HitRep (Is (RCoVar Zero)) (RCVar EHere)

-- | The logical kind data of the identity replacement of the head entry.
idLth ::
    foreach (sig :: Sig) (g :: List Entry) (en :: Entry) ->
    IdWf sig (en : g) ->
    LogicalTypeHit sig (en : g) (idE en) (shiftEntry Zero en)
idLth _ _ (EType KType) (IWType _) = LTHType (Is (TVar Zero)) Refl (LKVarT EHere)
idLth _ _ (EType (KTy _)) (IWTypeIdx _) = LTHIdx
idLth _ _ (ETerm _) (IWTerm _ _) = LTHTerm
idLth _ _ (ERet _) (IWRet _ _) = LTHRet
idLth _ _ (ETypeR _) (IWTypeR _ _) = LTHTypeR
idLth _ _ (ECoer _ _) (IWCoer _) = LTHCoer
idLth _ _ (ECoerR _ _) (IWCoerR _) = LTHCoerR

-- | The logical term data of the identity replacement of the head entry.
idLtm ::
    foreach (sig :: Sig) (g :: List Entry) (en :: Entry) ->
    IdWf sig (en : g) ->
    LogicalTermHit sig (en : g) (idE en) (shiftEntry Zero en)
idLtm _ _ (EType KType) (IWType _) = LTMType
idLtm _ _ (EType (KTy _)) (IWTypeIdx _) = LTMType
idLtm sig g (ETerm a) (IWTerm rt _) = LTMTerm (LTyVar EHere (lrtWk sig g a rt))
idLtm sig g (ERet a) (IWRet k _) = LTMRet (LTyVarR EHere (logicalKindWk sig Zero g a InsZ k))
idLtm sig g (ETypeR a) (IWTypeR k _) = LTMTypeR (LTyVarTR EHere (logicalKindWk sig Zero g a InsZ k))
idLtm _ _ (ECoer _ _) (IWCoer _) = LTMCoer
idLtm _ _ (ECoerR _ _) (IWCoerR _) = LTMCoerR

-- | The identity typed list: the kernel and kind-level half. See Note [The identity typed list].
idSub ::
    foreach (sig :: Sig) (g :: List Entry) ->
    IdFixes g ->
    IdWf sig g ->
    SubOk sig g (idSL g) g
idSub _ [] IFNil IWNil = SONil
idSub sig (en : g) (IFCons fx ifs) wf =
    case actEntryShift Zero (lenEntries g) (idSL g) en of
        Refl -> case fx of
            Refl -> SOCons (wkSub sig g g (idSL g) en (idSub sig g ifs (idWfTail wf))) (idHit sig g en wf) (idLth sig g en wf)

-- | The identity typed list: the logical term half.
idSubLogTerms ::
    foreach (sig :: Sig) (g :: List Entry) ->
    IdFixes g ->
    IdWf sig g ->
    SubLogTerms sig g (idSL g) g
idSubLogTerms _ [] IFNil IWNil = SLTNil
idSubLogTerms sig (en : g) (IFCons fx ifs) wf =
    case actEntryShift Zero (lenEntries g) (idSL g) en of
        Refl -> case fx of
            Refl -> SLTCons (wkSubLogTerms sig g g (idSL g) en (idSub sig g ifs (idWfTail wf)) (idSubLogTerms sig g ifs (idWfTail wf))) (idLtm sig g en wf)
