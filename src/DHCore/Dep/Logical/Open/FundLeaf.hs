{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The cases of the open fundamental theorem for the rules without a
binder (step 13b-3e): variables, literals, matchabilities,
multiplicities, the change of level and 'EAbsurd'. See Note [The open
fundamental theorem] in "DHCore.Dep.Logical.Open.FundBase".
-}
module DHCore.Dep.Logical.Open.FundLeaf (
    fundVarO,
    fundVarRO,
    fundVarTRO,
    fundMatchO,
    fundMultOneO,
    fundMultManyO,
    fundMultMulO,
    fundLitO,
    fund0To1O,
    fundAbsurdO,
) where

import DHCore.Dep.Complete (absurdOpenWith)
import DHCore.Dep.Context
import DHCore.Dep.Logical.NbE (SubList (..), lenEntries (..), logicalRegularity0 (..))
import DHCore.Dep.Logical.Open.FundBase (SemVarRes (..), logicalRuntimeSubstList, semSubVar)
import DHCore.Dep.Logical.Open.Regularity (red1ToRed0)
import DHCore.Dep.Logical.Open.Relation (MatchValO (..), MultValO (..), PrimValO (..), Red0O, Red1O (..), RedAtO, World (..), worldNoCoer, worldNoTypeVar)
import DHCore.Dep.Logical.Open.SemSub (SemHitO (..), SemPartO (..), SemSub (..), semSubToSubOk)
import DHCore.Dep.Logical.Skeleton (primFromTagTag (..), skel0 (..))
import DHCore.Dep.Logical.SubAction (actCoAt (..), actEAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubActionCon (actEAtAbsurd, actEAtLit, actEAtMatch, actEAtMultMany, actEAtMultMul, actEAtMultOne, actTyAtMatch, actTyAtMultiplicity, actTyAtPrim)
import DHCore.Dep.Logical.SubstCompose (hasTypeSubstList)
import DHCore.Dep.Logical.Typing (Level (..), LogicalHasType, LogicalRuntimeType (..), logicalToHasType)
import DHCore.Dep.Logical.Wk (Wk (..))
import DHCore.Dep.Roles (LeastRoles (..))
import DHCore.Dep.Sig
import DHCore.Dep.Syntax hiding (shiftEN)
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | 'LTyVar': the semantic replacement of the variable, at Level 0 through 'red1ToRed0'.
fundVarO ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    RolesSig sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (lvl :: Level) (x :: Nat) (a :: Ty) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LookupEntry g x (ETerm a) ->
    LogicalRuntimeType sig g lvl a ->
    RedAtO sig rt lvl (actTyAt (lenEntries gt) Zero sl a) gt (actEAt (lenEntries gt) Zero sl (EVar x))
fundVarO sig rt rsig gt g sl lvl x a wd ss l lrt = case semSubVar sig rt gt g sl x ss l of
    SemVarRes _ (SemHitO _ _ (SPTerm r1)) -> case lvl of
        L1 -> r1
        L0 ->
            red1ToRed0
                sig
                rt
                rsig
                gt
                (actTyAt (lenEntries gt) Zero sl a)
                (skel0 sig rt (actTyAt (lenEntries gt) Zero sl a))
                (actEAt (lenEntries gt) Zero sl (EVar x))
                (worldNoTypeVar wd)
                Refl
                (logicalRuntimeSubstList sig gt g sl [] a (semSubToSubOk ss) lrt)
                r1

-- | 'LTyVarR': the semantic replacement of the retained variable.
fundVarRO ::
    foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (x :: Nat) ->
    SemSub sig rt gt sl g ->
    LookupEntry g x (ERet a) ->
    Red0O sig rt (skel0 sig rt (actTyAt (lenEntries gt) Zero sl a)) gt (actEAt (lenEntries gt) Zero sl (EVar x))
fundVarRO sig rt gt g sl x ss l = case semSubVar sig rt gt g sl x ss l of
    SemVarRes _ (SemHitO _ _ (SPRet _ r0)) -> r0

-- | 'LTyVarTR': the semantic replacement of the relevant type variable.
fundVarTRO ::
    foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (x :: Nat) ->
    SemSub sig rt gt sl g ->
    LookupEntry g x (ETypeR a) ->
    Red0O sig rt (skel0 sig rt (actTyAt (lenEntries gt) Zero sl a)) gt (actEAt (lenEntries gt) Zero sl (EVar x))
fundVarTRO sig rt gt g sl x ss l = case semSubVar sig rt gt g sl x ss l of
    SemVarRes _ (SemHitO _ _ (SPTypeR _ r0)) -> r0

-- | 'LTyMatch'.
fundMatchO ::
    foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (sl :: SubList) (m :: MatchFlag) ->
    RedAtO sig rt L0 (actTyAt (lenEntries gt) Zero sl TMatchability) gt (actEAt (lenEntries gt) Zero sl (EMatch m))
fundMatchO _ _ gt sl m = case actEAtMatch (lenEntries gt) Zero sl m of
    Refl -> case actTyAtMatch (lenEntries gt) Zero sl of
        Refl -> MVBare (Is m) StarRefl

-- | 'LTyMultOne'.
fundMultOneO ::
    foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (sl :: SubList) ->
    RedAtO sig rt L0 (actTyAt (lenEntries gt) Zero sl TMultiplicity) gt (actEAt (lenEntries gt) Zero sl EMultOne)
fundMultOneO _ _ gt sl = case actEAtMultOne (lenEntries gt) Zero sl of
    Refl -> case actTyAtMultiplicity (lenEntries gt) Zero sl of
        Refl -> MLVOneBare StarRefl

-- | 'LTyMultMany'.
fundMultManyO ::
    foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (sl :: SubList) ->
    RedAtO sig rt L0 (actTyAt (lenEntries gt) Zero sl TMultiplicity) gt (actEAt (lenEntries gt) Zero sl EMultMany)
fundMultManyO _ _ gt sl = case actEAtMultMany (lenEntries gt) Zero sl of
    Refl -> case actTyAtMultiplicity (lenEntries gt) Zero sl of
        Refl -> MLVManyBare StarRefl

-- | 'LTyMultMul'.
fundMultMulO ::
    foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (sl :: SubList) (p :: Expr) (q :: Expr) ->
    RedAtO sig rt L0 (actTyAt (lenEntries gt) Zero sl TMultiplicity) gt (actEAt (lenEntries gt) Zero sl (EMultMul p q))
fundMultMulO _ _ gt sl p q = case actEAtMultMul (lenEntries gt) Zero sl p q of
    Refl -> case actTyAtMultiplicity (lenEntries gt) Zero sl of
        Refl -> MLVMulBare (Is (actEAt (lenEntries gt) Zero sl p)) (Is (actEAt (lenEntries gt) Zero sl q)) StarRefl

-- | 'LTyLit'.
fundLitO ::
    foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (sl :: SubList) (l :: PrimLit) ->
    RedAtO sig rt L0 (actTyAt (lenEntries gt) Zero sl (TPrim (litType l))) gt (actEAt (lenEntries gt) Zero sl (ELit l))
fundLitO _ _ gt sl l = case actEAtLit (lenEntries gt) Zero sl l of
    Refl -> case actTyAtPrim (lenEntries gt) Zero sl (litType l) of
        Refl -> case primFromTagTag (litType l) of
            Refl -> PVBare (Is l) Refl StarRefl

-- | 'LTy0To1': the Level-0 result of the premise, with the runtime type of its type.
fund0To1O ::
    foreach (sig :: Sig) (rt :: RoleTable) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (e :: Expr) (a :: Ty) ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g L0 e a ->
    Red0O sig rt (skel0 sig rt (actTyAt (lenEntries gt) Zero sl a)) gt (actEAt (lenEntries gt) Zero sl e) ->
    Red1O sig rt (actTyAt (lenEntries gt) Zero sl a) gt (actEAt (lenEntries gt) Zero sl e)
fund0To1O sig _ gt g sl e a ss d0 r0 =
    R1Base (logicalRuntimeSubstList sig gt g sl [] a (semSubToSubOk ss) (logicalRegularity0 sig g e a d0)) r0

-- | 'LTyAbsurd': the target has no coercion variables, so the coercion is consistent.
fundAbsurdO ::
    forall lvl a res.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LeastRoles sig rt ->
    foreach (gt :: List Entry) (g :: List Entry) (sl :: SubList) (r :: Ty) (co :: Co) ->
    World sig WkId gt gt ->
    SemSub sig rt gt sl g ->
    LogicalHasType sig g lvl (EAbsurd r co) a ->
    res
fundAbsurdO sig rt ws lr gt g sl r co wd ss der =
    case actEAtAbsurd (lenEntries gt) Zero sl r co of
        Refl -> case hasTypeSubstList sig gt g sl [] (EAbsurd r co) (semSubToSubOk ss) (logicalToHasType sig der) of
            TyAbsurd hco' ap' _ -> absurdOpenWith sig rt gt ws lr (worldNoCoer wd) (actCoAt (lenEntries gt) Zero sl co) hco' ap'
