{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The constructor case of the binary fundamental lemma for erasure
(step 13b-5b). See Note [The binary fundamental lemma] in
"DHCore.Dep.Logical.Open.FundEraseBase" and Note [Open constructors] in
"DHCore.Dep.Logical.Open.FundData".
-}
module DHCore.Dep.Logical.Open.FundEraseData (
    -- * Runtime field steps
    RFieldSteps,
    rFieldStepsToCon,

    -- * Constructors
    SlotsE (..),
    EvalSlotsE (..),
    evalSlotsE,
    fundConE,
) where

import DHCore.Dep.Context
import DHCore.Dep.Erase (eraseTys (..))
import DHCore.Dep.EraseThm (RStep (..), RStepsTo, RTerm (..))
import DHCore.Dep.EraseThm.RuntimePSubst (psubstR (..), psubstRs (..))
import DHCore.Dep.Logical.NbE (SubList (..), skel0ConAppEq)
import DHCore.Dep.Logical.Open.EraseRel (InterpFieldsE (..), MuDataE (..), RelE0, RelE0List, RelPrim (..), SrcVal (..), toInterpPosE)
import DHCore.Dep.Logical.Open.FundData (castLitSteps, conSlotsOkAt, logicalKArgsSubstList)
import DHCore.Dep.Logical.Open.FundEraseBase
import DHCore.Dep.Logical.Open.Relation (ConValO (..))
import DHCore.Dep.Logical.Open.Steps (FieldSteps (..), fieldStepsErased, fieldStepsHere, fieldStepsLazy, fieldStepsPrim, fieldStepsToCon, fieldStepsTrans)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (
    CompiledSlotsRes (..),
    NoTypeVarCtx (..),
    PosCode (..),
    SkelTy (..),
    SlotsCodeMatch (..),
    declBases (..),
    evalCompiledSlotsOpen,
    instOpenSkels (..),
    keepParamList (..),
    lenSig (..),
    primFromTagTag (..),
    skel0 (..),
    skelUsWith (..),
 )
import DHCore.Dep.Logical.SubAction (actArgsAt (..), actEAt (..), actEsAt (..), actRArgsAt (..), actTyAt (..), actTysAt (..))
import DHCore.Dep.Logical.SubActionAlt (actArgsAtConsCo, actArgsAtConsTy, actArgsAtTyArgs, actTyAtSubstParamsD, actTysAtRevTys)
import DHCore.Dep.Logical.SubActionCon (actEAtCon, actEsAtCons, actEsAtNil, actRArgsAtConsNom, actRArgsAtConsRep, actTyAtPrim, actTysAtCons, actTysAtNil)
import DHCore.Dep.Logical.SubActionHelp (actTyAtConApp)
import DHCore.Dep.Logical.SubstCompose (actTyReflect, hasTypeSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalKArgs (..), logicalToHasType)
import DHCore.Dep.Prim (PrimLit, litType (..))
import DHCore.Dep.Sig
import DHCore.Dep.StrictFields (ErasedSlot (..), FieldStep (..), FieldsReady (..), LazySlot (..))
import DHCore.Dep.Syntax hiding (RCoApp, shiftEN)
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

--------------------------------------------------------------------------------
-- Runtime field steps
--------------------------------------------------------------------------------

-- | Steps of the strict fields of a runtime constructor.
type RFieldSteps :: List SlotTag -> List RTerm -> List RTerm -> Type
type RFieldSteps ord rs rs' = Star (FieldStep RLit RStep ord) rs rs'

-- | Convert 'RFieldSteps' into steps of the runtime constructor.
rFieldStepsToCon :: RFieldSteps ord rs rs' -> RStepsTo (RCon d i ord rs) (RCon d i ord rs')
rFieldStepsToCon StarRefl = StarRefl
rFieldStepsToCon (StarStep fs rest) = StarStep (RSConField fs) (rFieldStepsToCon rest)

-- | Lift 'RFieldSteps' past an erased slot tag.
rFieldStepsErased :: ErasedSlot t -> RFieldSteps ord rs rs' -> RFieldSteps (t : ord) rs rs'
rFieldStepsErased _ StarRefl = StarRefl
rFieldStepsErased er (StarStep s rest) = StarStep (FieldPastErased er s) (rFieldStepsErased er rest)

-- | Lift 'RFieldSteps' past a lazy slot tag.
rFieldStepsLazy :: LazySlot t -> RFieldSteps ord rs rs' -> RFieldSteps (t : ord) (r : rs) (r : rs')
rFieldStepsLazy _ StarRefl = StarRefl
rFieldStepsLazy lz (StarStep s rest) = StarStep (FieldPastLazy lz s) (rFieldStepsLazy lz rest)

-- | Lift 'RFieldSteps' past a primitive field that is a literal.
rFieldStepsPrim :: RFieldSteps ord rs rs' -> RFieldSteps (TagPrim : ord) (RLit l : rs) (RLit l : rs')
rFieldStepsPrim StarRefl = StarRefl
rFieldStepsPrim (StarStep s rest) = StarStep (FieldPastPrim s) (rFieldStepsPrim rest)

-- | Lift steps of the head primitive field into 'RFieldSteps'.
rFieldStepsHere :: RStepsTo x y -> RFieldSteps (TagPrim : ord) (x : rs) (y : rs)
rFieldStepsHere StarRefl = StarRefl
rFieldStepsHere (StarStep s rest) = StarStep (FieldHere s) (rFieldStepsHere rest)

--------------------------------------------------------------------------------
-- Constructors
--------------------------------------------------------------------------------

{- | 'LogicalSlotsOk' with the result of each field, before any
substitution. The runtime index @rs@ holds the erasures of the runtime
fields.
-}
type SlotsE :: Sig -> RoleTable -> List Entry -> List Slot -> List Ty -> List RArg -> List Expr -> List Arg -> List RTerm -> Type
data SlotsE sig rt g slots xs kos es env rs where
    SENil :: SlotsE sig rt g [] [] [] [] env []
    SEExIdx ::
        HasKind sig g x (substParamsKindD Zero env (KTy a)) ->
        SlotsE sig rt g slots xs kos es (ArgTy x : env) rs ->
        SlotsE sig rt g (SEx (KTy a) : slots) (x : xs) kos es env rs
    SEEq ::
        CoHas sig g ko (substParamsD Zero env lhs) (substParamsD Zero env rhs) ->
        SlotsE sig rt g slots xs kos es (ArgCo ko : env) rs ->
        SlotsE sig rt g (SEq (MkEqn lhs rhs) : slots) xs (RANom ko : kos) es env rs
    SEEqR ::
        RCoHas sig g ko (substParamsD Zero env lhs) (substParamsD Zero env rhs) ->
        SlotsE sig rt g slots xs kos es env rs ->
        SlotsE sig rt g (SEqR (MkEqn lhs rhs) : slots) xs (RARep ko : kos) es env rs
    SEPrim ::
        LogicalHasType sig g L0 e (TPrim p) ->
        FundE sig rt g e (TPrim p) re ->
        SlotsE sig rt g slots xs kos es env rs ->
        SlotsE sig rt g (SPrimField p : slots) xs kos (e : es) env (re : rs)
    SEField ::
        LogicalHasType sig g L0 e (substParamsD Zero env f) ->
        FundE sig rt g e (substParamsD Zero env f) re ->
        SlotsE sig rt g slots xs kos es (ArgTy (reflect e) : env) rs ->
        SlotsE sig rt g (SField mp f : slots) xs kos (e : es) env (re : rs)

-- | The fields of a constructor after evaluation, on both sides. See Note [Open constructors] in "DHCore.Dep.Logical.Open.FundData".
type EvalSlotsE :: Sig -> RoleTable -> Nat -> List SkelTy -> List Slot -> List Expr -> List RTerm -> List PosCode -> Type
data EvalSlotsE sig rt d keptArgs slots es rs conCodes where
    EvalSlotsE ::
        foreach (esFinal :: List Expr) (rsFinal :: List RTerm) ->
        FieldSteps sig [] (slotOrder slots) es esFinal ->
        FieldsReady ELit (slotOrder slots) esFinal ->
        RFieldSteps (slotOrder slots) rs rsFinal ->
        FieldsReady RLit (slotOrder slots) rsFinal ->
        InterpFieldsE sig (RelE0List sig rt (instOpenSkels keptArgs (declBases sig rt d))) (RelE0 sig rt (SKCon d keptArgs)) conCodes esFinal rsFinal ->
        EvalSlotsE sig rt d keptArgs slots es rs conCodes

-- | The source steps of a primitive field that reaches a literal.
srcLitFieldSteps ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (e :: Expr) (l :: PrimLit) ->
    HasType sig [] e (TPrim (litType l)) ->
    SrcVal sig e (ELit l) ->
    FieldSteps sig [] (TagPrim : ord) (e : es) (ELit l : es)
srcLitFieldSteps _ _ _ _ _ (SVBare st) = fieldStepsHere st
srcLitFieldSteps sig ws e l de (SVCast (Is r0) st) = castLitSteps sig [] ws e l r0 de st

-- | Evaluate the fields of 'LTyCon' on both sides, as 'evalSlotsO'.
evalSlotsE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (d :: Nat) (keptArgs :: List SkelTy) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rs :: List RTerm) (env :: List Arg) (conCodes :: List PosCode) ->
    RelSub sig rt g sl rl ->
    SlotsE sig rt g slots xs kos es env rs ->
    SlotsCodeMatch sig rt d keptArgs slots (actTysAt Zero Zero sl xs) (actRArgsAt Zero Zero sl kos) (actEsAt Zero Zero sl es) (actArgsAt Zero Zero sl env) conCodes ->
    EvalSlotsE sig rt d keptArgs slots (actEsAt Zero Zero sl es) (psubstRs Zero rl rs) conCodes
evalSlotsE _ _ _ _ sl _ _ _ [] [] [] [] [] _ _ _ SENil scm =
    case actEsAtNil Zero Zero sl of
        Refl -> case scm of
            SCMNil -> EvalSlotsE [] [] FSRefl ReadyEnd StarRefl ReadyEnd IFNilE
evalSlotsE sig rt ws g sl rl d keptArgs (SEx (KTy _) : slots) (x : xs) kos es rs env conCodes rsub (SEExIdx _ rest) scm =
    case actTysAtCons Zero Zero sl x xs of
        Refl -> case scm of
            SCMEx screst -> case actArgsAtConsTy Zero Zero sl x env of
                Refl -> case evalSlotsE sig rt ws g sl rl d keptArgs slots xs kos es rs (ArgTy x : env) conCodes rsub rest screst of
                    EvalSlotsE esF rsF fs rdy rfs rrdy ifields ->
                        EvalSlotsE esF rsF (fieldStepsErased EraseTyK fs) (ReadyErased EraseTyK rdy) (rFieldStepsErased EraseTyK rfs) (ReadyErased EraseTyK rrdy) ifields
evalSlotsE sig rt ws g sl rl d keptArgs (SEq _ : slots) xs (RANom co : kos) es rs env conCodes rsub (SEEq _ rest) scm =
    case actRArgsAtConsNom Zero Zero sl co kos of
        Refl -> case scm of
            SCMEq screst -> case actArgsAtConsCo Zero Zero sl co env of
                Refl -> case evalSlotsE sig rt ws g sl rl d keptArgs slots xs kos es rs (ArgCo co : env) conCodes rsub rest screst of
                    EvalSlotsE esF rsF fs rdy rfs rrdy ifields ->
                        EvalSlotsE esF rsF (fieldStepsErased EraseCo fs) (ReadyErased EraseCo rdy) (rFieldStepsErased EraseCo rfs) (ReadyErased EraseCo rrdy) ifields
evalSlotsE sig rt ws g sl rl d keptArgs (SEqR _ : slots) xs (RARep rco : kos) es rs env conCodes rsub (SEEqR _ rest) scm =
    case actRArgsAtConsRep Zero Zero sl rco kos of
        Refl -> case scm of
            SCMEqR screst -> case evalSlotsE sig rt ws g sl rl d keptArgs slots xs kos es rs env conCodes rsub rest screst of
                EvalSlotsE esF rsF fs rdy rfs rrdy ifields ->
                    EvalSlotsE esF rsF (fieldStepsErased EraseCo fs) (ReadyErased EraseCo rdy) (rFieldStepsErased EraseCo rfs) (ReadyErased EraseCo rrdy) ifields
evalSlotsE sig rt ws g sl rl d keptArgs (SPrimField p : slots) xs kos (e : es) (_ : rs) env conCodes rsub (SEPrim de (FundE fe) rest) scm =
    case actEsAtCons Zero Zero sl e es of
        Refl -> case conCodes of
            [] -> case scm of {}
            _ : conCodes' -> case scm of
                SCMPrim dbpc eqCode screst -> case actTyAtPrim Zero Zero sl p of
                    Refl -> case primFromTagTag p of
                        Refl -> case fe sl rl rsub of
                            RelPrim (Is l) eqL sv rst -> case eqL of
                                Refl -> case evalSlotsE sig rt ws g sl rl d keptArgs slots xs kos es rs env conCodes' rsub rest screst of
                                    EvalSlotsE esF rsF fs rdy rfs rrdy ifields ->
                                        EvalSlotsE
                                            (ELit l : esF)
                                            (RLit l : rsF)
                                            ( fieldStepsTrans
                                                (srcLitFieldSteps sig ws (actEAt Zero Zero sl e) l (hasTypeSubstList sig [] g sl [] e (relSubToSubOk rsub) (logicalToHasType sig de)) sv)
                                                (fieldStepsPrim fs)
                                            )
                                            (ReadyPrim rdy)
                                            (starTrans (rFieldStepsHere rst) (rFieldStepsPrim rfs))
                                            (ReadyPrim rrdy)
                                            (IFConsE (toInterpPosE sig rt d keptArgs dbpc (case eqCode of Refl -> RelPrim (Is l) Refl (SVBare StarRefl) StarRefl)) ifields)
evalSlotsE sig rt ws g sl rl d keptArgs (SField _ f : slots) xs kos (e : es) (re : rs) env conCodes rsub (SEField _ (FundE fe) rest) scm =
    case actEsAtCons Zero Zero sl e es of
        Refl -> case conCodes of
            [] -> case scm of {}
            _ : conCodes' -> case scm of
                SCMField dbpc eqCode screst -> case actTyAtSubstParamsD sig [] g Zero sl env f (relSubToSubOk rsub) of
                    Refl -> case actArgsAtConsTy Zero Zero sl (reflect e) env of
                        Refl -> case actTyReflect Zero Zero sl e of
                            Refl -> case evalSlotsE sig rt ws g sl rl d keptArgs slots xs kos es rs (ArgTy (reflect e) : env) conCodes' rsub rest screst of
                                EvalSlotsE esF rsF fs rdy rfs rrdy ifields ->
                                    EvalSlotsE
                                        (actEAt Zero Zero sl e : esF)
                                        (psubstR Zero rl re : rsF)
                                        (fieldStepsLazy LazyTm fs)
                                        (ReadyLazy LazyTm rdy)
                                        (rFieldStepsLazy LazyTm rfs)
                                        (ReadyLazy LazyTm rrdy)
                                        (IFConsE (toInterpPosE sig rt d keptArgs dbpc (case eqCode of Refl -> fe sl rl rsub)) ifields)

-- | 'LTyCon' at Level 0, as 'fundConO'. Both sides evaluate the primitive fields to literals.
fundConE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    RolesSig sig rt ->
    foreach (g :: List Entry) (sl :: SubList) (rl :: List RTerm) (d :: Nat) (j :: Nat) (ts :: List Ty) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (rs :: List RTerm) ->
    RelSub sig rt g sl rl ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    LogicalKArgs sig g ts ks [] ->
    LogicalHasType sig g L0 (ECon d j ts (slotOrder slots) xs kos es) (tConApp d ts) ->
    SlotsE sig rt g slots xs kos es (tyArgs (revTys ts)) rs ->
    RelRes sig rt sl rl (ECon d j ts (slotOrder slots) xs kos es) (tConApp d ts) (RCon (Succ d) j (slotOrder slots) rs)
fundConE sig rt ws ls rsig g sl rl d j ts xs kos es rs rsub ld lcon lka der sih =
    case lookupVal sig ld of
        Is (MkDecl ks csCons) -> case lookupVal csCons lcon of
            Is (MkCon slots) ->
                case actEAtCon Zero Zero sl d j ts (slotOrder slots) xs kos es of
                    Refl -> case actTyAtConApp Zero Zero sl d ts of
                        Refl -> case actTysAtNil Zero Zero sl of
                            Refl ->
                                case evalCompiledSlotsOpen
                                    sig
                                    rt
                                    d
                                    j
                                    ks
                                    (actTysAt Zero Zero sl ts)
                                    slots
                                    (actTysAt Zero Zero sl xs)
                                    (actRArgsAt Zero Zero sl kos)
                                    (actEsAt Zero Zero sl es)
                                    ws
                                    ls
                                    rsig
                                    NTVNil
                                    ld
                                    lcon
                                    (logicalKArgsSubstList sig [] g sl ts ks [] (relSubToSubOk rsub) lka)
                                    (conSlotsOkAt ld lcon (hasTypeSubstList sig [] g sl [] (ECon d j ts (slotOrder slots) xs kos es) (relSubToSubOk rsub) (logicalToHasType sig der))) of
                                    CompiledSlotsRes conCodes lcode scm -> case actArgsAtTyArgs Zero Zero sl (revTys ts) of
                                        Refl -> case actTysAtRevTys Zero Zero sl ts of
                                            Refl -> case skel0ConAppEq sig rt d (actTysAt Zero Zero sl ts) ld of
                                                Refl ->
                                                    case evalSlotsE
                                                        sig
                                                        rt
                                                        ws
                                                        g
                                                        sl
                                                        rl
                                                        d
                                                        (keepParamList ks (rolesOf rt d) (skelUsWith sig rt (lenSig sig) [] (eraseTys (actTysAt Zero Zero sl ts))))
                                                        slots
                                                        xs
                                                        kos
                                                        es
                                                        rs
                                                        (tyArgs (revTys ts))
                                                        conCodes
                                                        rsub
                                                        sih
                                                        scm of
                                                        EvalSlotsE esF rsF fs rdy rfs rrdy ifields ->
                                                            MkMuDataE
                                                                j
                                                                (actTysAt Zero Zero sl ts)
                                                                (slotOrder slots)
                                                                (actTysAt Zero Zero sl xs)
                                                                (actRArgsAt Zero Zero sl kos)
                                                                esF
                                                                rsF
                                                                conCodes
                                                                lcode
                                                                (CVBare (fieldStepsToCon fs) rdy)
                                                                (rFieldStepsToCon rfs)
                                                                rrdy
                                                                ifields
