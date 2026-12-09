{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The common parts of the open fundamental theorem of Slice 13b-3 (step
13b-3e). See Note [The open fundamental theorem].
-}
module DHCore.Dep.Logical.Open.FundBase (
    FundRes,
    FundIH,
    AltsIH (..),
    AltsRIH (..),
    SlotsIH (..),
    LitIH (..),
    worldHere,
    SemVarRes (..),
    semSubVar,
    semSubExt,
    logicalRuntimeSubstList,
) where

import DHCore.Dep.Context
import DHCore.Dep.Lemmas (substShiftE (..))
import DHCore.Dep.Logical.NbE (SubList (..), lenEntries (..))
import DHCore.Dep.Logical.Open.Relation (RedAtO, World (..))
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemSub (..), semSubWk, wkActEntry, wkSL (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actEntryAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionCon (actEAtShift, actEAtVarZero, actEntryAtShift, actTyAtPrim)
import DHCore.Dep.Logical.Subst (SubOk (..), actEntryAtCons (..), actPreOff (..), ctxAppend (..))
import DHCore.Dep.Logical.SubstCompose (actKindType, logicalKindSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalRuntimeType (..))
import DHCore.Dep.Logical.Wk (Wk (..), WkExt (..), wkEntryAt (..))
import DHCore.Dep.Retained
import DHCore.Dep.Sig
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [The open fundamental theorem]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The open fundamental theorem 'fundamentalO' (part 4 of Note [Slice 13b-3
design] in "DHCore.Dep.Logical.KripkeProbe") is the open form of
'fundamental' in "DHCore.Dep.Logical.NbE". A 'SemSub' at a target @gt@
takes the place of 'CloseSub', and the list action at the length of @gt@
takes the place of @closeEAt@ and the related functions.

Each typing rule has its own lemma. The lemma is not recursive. It takes
the result for each premise of the rule. For a premise under a binder,
it takes the induction hypothesis 'FundIH' of the premise: the result at
each target and each 'SemSub' of the extended context. The recursive
function 'fundamentalO' gives each lemma these results. Its recursive
calls are on the premises of the derivation, so it is structural.

A rule with a list judgment as a premise ('LogicalAltsOk',
'LogicalAltsROk', 'LogicalSlotsOk' or 'LogicalLitBranches') takes the
list judgment with the result of each term premise added ('AltsIH',
'AltsRIH', 'SlotsIH' or 'LitIH'). A function that is mutually recursive
with 'fundamentalO' makes this list, so the recursion stays structural.
The results are lazy, so a lemma evaluates only the results that it
uses.

The lemmas share these parts:

  * 'worldHere' is the identity world at the target of a world. A Kripke
    field gives a world @w@ from @gt@ to @g'@. The premise under the
    binder is then used at @g'@ with the identity world.
  * 'semSubVar' is the open form of 'closeVar'.
  * 'semSubExt' extends a 'SemSub' along a world by the replacement of a
    binder. It uses list D for 'Entry' ('wkActEntry').
  * 'logicalRuntimeSubstList' is the open form of 'closeLogicalRuntime'.
-}

-- | The result of the open fundamental theorem for @e : a@ at the target @gt@ and the list @sl@.
type FundRes :: Sig -> RoleTable -> List Entry -> SubList -> Level -> Expr -> Ty -> Type
type FundRes sig rt gt sl lvl e a = RedAtO sig rt lvl (actTyAt (lenEntries gt) Zero sl a) gt (actEAt (lenEntries gt) Zero sl e)

{- | The induction hypothesis of a premise @LogicalHasType sig g lvl e a@:
the result at each target @gt@ and each 'SemSub' of @g@. See Note [The
open fundamental theorem].
-}
type FundIH :: Sig -> RoleTable -> List Entry -> Level -> Expr -> Ty -> Type
type FundIH sig rt g lvl e a =
    foreach (gt :: List Entry) (sl :: SubList) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    FundRes sig rt gt sl lvl e a

-- | 'LogicalAltsOk' with the result of each alternative. See Note [The open fundamental theorem].
type AltsIH :: Sig -> RoleTable -> List Entry -> SubList -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Type
data AltsIH sig rt gt sl g q alts cs ts r where
    AIHNil :: AltsIH sig rt gt sl g q [] [] ts r
    AIHCons ::
        SlotMultsOk q slots (tyArgs (revTys ts)) pis ->
        LogicalHasType sig g L0 alt (galtTy slots pis (tyArgs (revTys ts)) r) ->
        FundRes sig rt gt sl L0 alt (galtTy slots pis (tyArgs (revTys ts)) r) ->
        AltsIH sig rt gt sl g q alts cs ts r ->
        AltsIH sig rt gt sl g q (alt : alts) (MkCon slots : cs) ts r

-- | 'LogicalAltsROk' with the result of each alternative. See Note [The open fundamental theorem].
type AltsRIH :: Sig -> RoleTable -> List Entry -> SubList -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Nat -> Nat -> Ty -> Type
data AltsRIH sig rt gt sl g q alts cs ts i d j r where
    ARIHNil :: AltsRIH sig rt gt sl g q [] [] ts i d j r
    ARIHCons ::
        FieldsOf slots mpis fs ->
        FieldMultsOk q mpis (tyArgs (revTys ts)) pis ->
        LogicalHasType sig g L0 alt (altTy pis fs (tyArgs (revTys ts)) i d j ts r []) ->
        FundRes sig rt gt sl L0 alt (altTy pis fs (tyArgs (revTys ts)) i d j ts r []) ->
        AltsRIH sig rt gt sl g q alts cs ts i d (Succ j) r ->
        AltsRIH sig rt gt sl g q (alt : alts) (MkCon slots : cs) ts i d j r

-- | 'LogicalSlotsOk' with the result of each field. See Note [The open fundamental theorem].
type SlotsIH :: Sig -> RoleTable -> List Entry -> SubList -> List Entry -> List Slot -> List Ty -> List RArg -> List Expr -> List Arg -> Type
data SlotsIH sig rt gt sl g slots xs kos es env where
    SIHNil :: SlotsIH sig rt gt sl g [] [] [] [] env
    SIHExIdx ::
        HasKind sig g x (substParamsKindD Zero env (KTy a)) ->
        SlotsIH sig rt gt sl g slots xs kos es (ArgTy x : env) ->
        SlotsIH sig rt gt sl g (SEx (KTy a) : slots) (x : xs) kos es env
    SIHEq ::
        CoHas sig g ko (substParamsD Zero env l) (substParamsD Zero env r) ->
        SlotsIH sig rt gt sl g slots xs kos es (ArgCo ko : env) ->
        SlotsIH sig rt gt sl g (SEq (MkEqn l r) : slots) xs (RANom ko : kos) es env
    SIHEqR ::
        RCoHas sig g ko (substParamsD Zero env l) (substParamsD Zero env r) ->
        SlotsIH sig rt gt sl g slots xs kos es env ->
        SlotsIH sig rt gt sl g (SEqR (MkEqn l r) : slots) xs (RARep ko : kos) es env
    SIHPrim ::
        LogicalHasType sig g L0 e (TPrim p) ->
        FundRes sig rt gt sl L0 e (TPrim p) ->
        SlotsIH sig rt gt sl g slots xs kos es env ->
        SlotsIH sig rt gt sl g (SPrimField p : slots) xs kos (e : es) env
    SIHField ::
        LogicalHasType sig g L0 e (substParamsD Zero env f) ->
        FundRes sig rt gt sl L0 e (substParamsD Zero env f) ->
        SlotsIH sig rt gt sl g slots xs kos es (ArgTy (reflect e) : env) ->
        SlotsIH sig rt gt sl g (SField mp f : slots) xs kos (e : es) env

-- | 'LogicalLitBranches' with the result of each branch. See Note [The open fundamental theorem].
type LitIH :: Sig -> RoleTable -> List Entry -> SubList -> List Entry -> Level -> List PrimLit -> List Expr -> Ty -> Type
data LitIH sig rt gt sl g lvl ks es t where
    LIHNil :: LitIH sig rt gt sl g lvl [] [] t
    LIHCons ::
        LogicalHasType sig g lvl e t ->
        FundRes sig rt gt sl lvl e t ->
        LitIH sig rt gt sl g lvl ks es t ->
        LitIH sig rt gt sl g lvl (l : ks) (e : es) t

-- | The identity world at the target of a world.
worldHere :: World sig w g' g -> World sig WkId g' g'
worldHere (World _ wf ntv nc) = World ExtId wf ntv nc

-- | The result of 'semSubVar'.
data SemVarRes (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (e :: Expr) (en :: Entry) where
    SemVarRes :: foreach (k0 :: RArg) -> SemHitO sig rt gt k0 e en -> SemVarRes sig rt gt e en

-- | Look up a variable in a 'SemSub': the open form of 'closeVar'.
semSubVar ::
    foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (x :: Nat) ->
    SemSub sig rt gt sl g ->
    LookupEntry g x en ->
    SemVarRes sig rt gt (actEAt (lenEntries gt) Zero sl (EVar x)) (actEntryAt (lenEntries gt) Zero sl en)
semSubVar _ _ gt (en0 : _) (SLCons k0 e0 rest) Zero (SSCons _ hit) EHere =
    case actEAtVarZero (lenEntries gt) Zero rest of
        Refl -> case actEntryAtCons (lenEntries gt) Zero k0 e0 rest (shiftEntry Zero en0) of
            Refl -> case actEntryAtShift (lenEntries gt) Zero rest en0 of
                Refl -> case substShiftEntry Zero (cohEvidence k0 e0) (actEntryAt (lenEntries gt) Zero rest en0) of
                    Refl -> SemVarRes k0 hit
semSubVar sig rt gt (_ : g) (SLCons k0 e0 rest) (Succ x) (SSCons ss _) (EThere l) =
    case entryAt g l of
        Is en' -> case actEAtShift (lenEntries gt) Zero rest (EVar x) of
            Refl -> case actEntryAtCons (lenEntries gt) Zero k0 e0 rest (shiftEntry Zero en') of
                Refl -> case substShiftE Zero (cohEvidence k0 e0) (actEAt (lenEntries gt) Zero rest (EVar x)) of
                    Refl -> case actEntryAtShift (lenEntries gt) Zero rest en' of
                        Refl -> case substShiftEntry Zero (cohEvidence k0 e0) (actEntryAt (lenEntries gt) Zero rest en') of
                            Refl -> semSubVar sig rt gt g rest x ss l

{- | Extend a 'SemSub' along a world by the replacement of one binder. See
Note [The open fundamental theorem].
-}
semSubExt ::
    forall w g' k0 e0.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (en :: Entry) ->
    World sig w g' gt ->
    SemSub sig rt gt sl g ->
    SemHitO sig rt g' k0 e0 (wkEntryAt w Zero (actEntryAt (lenEntries gt) Zero sl en)) ->
    SemSub sig rt g' (SLCons k0 e0 (wkSL w sl)) (en : g)
semSubExt sig rt rsig gt g sl en wd@(World we _ _ _) ss hit =
    case wkActEntry gt Zero sl en we of
        Refl -> SSCons (semSubWk sig rt rsig gt g sl wd ss) hit

-- | The list action on a runtime type: the open form of 'closeLogicalRuntime'.
logicalRuntimeSubstList ::
    forall lvl.
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (pre :: List Entry) (t :: Ty) ->
    SubOk sig gt sl g ->
    LogicalRuntimeType sig (ctxAppend pre g) lvl t ->
    LogicalRuntimeType sig (ctxAppend (actPreOff (lenEntries gt) Zero sl pre) gt) lvl (actTyAt (lenEntries gt) (lenEntries pre) sl t)
logicalRuntimeSubstList sig gt g sl pre t so (LLiftedResult kt) =
    case actKindType (lenEntries gt) (lenEntries pre) sl of
        Refl -> LLiftedResult (logicalKindSubstList sig gt g sl pre t so kt)
logicalRuntimeSubstList _ gt _ sl pre (TPrim p) _ LPrimitiveResult =
    case actTyAtPrim (lenEntries gt) (lenEntries pre) sl p of
        Refl -> LPrimitiveResult
