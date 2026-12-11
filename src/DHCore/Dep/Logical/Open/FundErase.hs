{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The binary fundamental lemma for erasure (steps 13b-5b and 13b-5b'):
the dispatchers 'fundE' (Level 0) and 'fundE1' (Level 1) and the
functions on the list judgments that are mutually recursive with them.
See Note [The binary fundamental lemma] in
"DHCore.Dep.Logical.Open.FundEraseBase", Note [The binary fundamental
lemma at Level 1] and Note [Erasure soundness] in
"DHCore.Dep.Logical.Open.EraseSound".
-}
module DHCore.Dep.Logical.Open.FundErase (
    NoResult (..),
    peIs,
    peIsList,
    fundE,
    fundE1,
    fundAltsE,
    fundAltsRE,
    fundSlotsE,
    fundLitsE,
    fundLitsE1,
) where

import DHCore.Dep.Context
import DHCore.Dep.EraseThm (RTerm (..), eraseTerm (..), rApplyOrd (..))
import DHCore.Dep.Hilbert.SystemTCompile (decEqSlotTags)
import DHCore.Dep.Logical.NbE (SubList (..), isLevel)
import DHCore.Dep.Logical.Open.EraseRel (PEList (..), ProofErased (..))
import DHCore.Dep.Logical.Open.FundEraseAlt (AltsE (..), AltsRE (..), fundCaseE, fundCaseProofE, fundCaseRE, noFieldSlots)
import DHCore.Dep.Logical.Open.FundEraseBase (FundE (..), FundE1 (..))
import DHCore.Dep.Logical.Open.FundEraseCase (LitE (..), LitE1 (..), fundCaseLitE, fundCaseLitE1, fundCaseMatchE, fundCaseMatchE1, fundLetE, fundLetE1)
import DHCore.Dep.Logical.Open.FundEraseData (SlotsE (..), fundConE)
import DHCore.Dep.Logical.Open.FundEraseL1 (
    fund0To1E,
    fundAppE1,
    fundAppRE1,
    fundCoAppE1,
    fundCoAppRE1,
    fundCoLamE1,
    fundCoLamRE1,
    fundLamE1,
    fundLamRE1,
    fundTAppIdxE1,
    fundTAppTypeE1,
    fundTLamIdxE1,
    fundTLamTypeE1,
    fundVarE1,
 )
import DHCore.Dep.Logical.Open.FundEraseTerm
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Typing (Level (..), LogicalAltsOk (..), LogicalAltsROk (..), LogicalHasType (..), LogicalKind (..), LogicalLitBranches (..), LogicalSlotsOk (..), logicalKArgsToKArgs, logicalToHasType)
import DHCore.Dep.Roles (LeastRoles (..))
import DHCore.Dep.Sig
import DHCore.Dep.Syntax hiding (RCoApp, shiftEN)
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Why 'fundE' gives no result for a term. See Note [Erasure soundness] in "DHCore.Dep.Logical.Open.EraseSound".
type NoResult :: Type
data NoResult
    = -- | A 'PECaseProof' node fails the Pass C1 condition at its 'LTyCase' node.
      C1Mismatch
    | -- | A fixed point. 'fundE' returns this result at 'PEFix'.
      FixPoint

{- Note [The binary fundamental lemma at Level 1]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'fundE' walks a derivation at Level 0 and gives 'FundE'. 'fundE1' walks a
derivation at Level 1 and gives 'FundE1'. The two are mutually recursive
through the premises at the other level:

  * 'LTy0To1' at Level 1 has its premise at Level 0. 'fundE1' takes the
    result of 'fundE' and adds the runtime type ('fund0To1E').
  * 'LTyApp' and 'LTyAppR' at Level 1 have the argument at Level 0, and
    'LTyCaseMatch' and 'LTyCaseLit' at Level 1 have the scrutinee at
    Level 0. 'fundE1' takes these results from 'fundE'.
  * 'LTyLet' has the bound term at its own level, the level of the
    kinding of its type ('isLevel'). The level of the body is the level of
    the conclusion. Both dispatchers make a 'FundE1' for the bound term,
    because 'RPTerm' holds 'RelE1': at Level 0 with 'fund0To1E', at
    Level 1 with 'fundE1'. 'fundLetE' (Level 0 body) and 'fundLetE1'
    (Level 1 body) take it.

The dispatchers have no separate column for the level. A level column
would select the result type by a type family, and GHC rejects a case on
a retained constructor at such a type (error GHC-83605). Each clause calls the dispatcher of the level of its
premise directly, so each recursive call is on a premise of the
derivation.

Before step 13b-5b', 'fundE' gave no result ('L1Let') for a 'let' with a
bound term at Level 1. Now both dispatchers give a result for each
derivation, except at a failed Pass C1 condition ('C1Mismatch').
-}

-- | The runtime term of a 'ProofErased' witness as a value.
peIs :: foreach (e :: Expr) -> ProofErased sig e r -> Is r
peIs (EVar x) PEVar = Is (RVar x)
peIs (EMatch m) PEMatch = Is (RCon Zero (matchFlagTag m) [] [])
peIs EMultOne PEMultOne = Is (RCon Zero (Succ (Succ Zero)) [] [])
peIs EMultMany PEMultMany = Is (RCon Zero (Succ (Succ (Succ Zero))) [] [])
peIs (EMultMul p q) (PEMultMul pp pq) = case peIs p pp of
    Is rp -> case peIs q pq of
        Is rq -> Is (RCon Zero (Succ (Succ (Succ (Succ Zero)))) [TagTm, TagTm] [rp, rq])
peIs (ELit l) PELit = Is (RLit l)
peIs (ELam _ _ _ b) (PELam pb) = case peIs b pb of
    Is rb -> Is (RLam rb)
peIs (ELamR _ _ _ _ b) (PELamR pb) = case peIs b pb of
    Is rb -> Is (RLam rb)
peIs (EApp f u) (PEApp pf pu) = case peIs f pf of
    Is rf -> case peIs u pu of
        Is ru -> Is (RApp rf ru)
peIs (ETLam _ _ b) (PETLam pb) = case peIs b pb of
    Is rb -> Is (RBox rb)
peIs (ETApp f _) (PETApp pf) = case peIs f pf of
    Is rf -> Is (RUnbox rf)
peIs (ECoLam _ _ b) (PECoLam pb) = case peIs b pb of
    Is rb -> Is (RCoLam rb)
peIs (ECoLamR _ _ b) (PECoLamR pb) = case peIs b pb of
    Is rb -> Is (RCoLam rb)
peIs (ECoApp f _) (PECoApp pf) = case peIs f pf of
    Is rf -> Is (RCoApp rf)
peIs (ECoAppR f _) (PECoAppR pf) = case peIs f pf of
    Is rf -> Is (RCoApp rf)
peIs (ECast e _) (PECast pe) = peIs e pe
peIs (ECastR e _) (PECastR pe) = peIs e pe
peIs (ECon d i _ ord _ _ es) (PECon pes) = case peIsList es pes of
    Is rs -> Is (RCon (Succ d) i ord rs)
peIs (ECaseMatch e _ m u) (PECaseMatch pe pm pu) = case peIs e pe of
    Is re -> case peIs m pm of
        Is rm -> case peIs u pu of
            Is ru -> Is (RCase re [rm, ru])
peIs (ECaseLit e _ keys arms def) (PECaseLit pe parms pdef) = case peIs e pe of
    Is re -> case peIsList arms parms of
        Is rarms -> case peIs def pdef of
            Is rdef -> Is (RCaseLit re keys rarms rdef)
peIs (ECase _ e _ alts) (PECase pe palts) = case peIs e pe of
    Is re -> case peIsList alts palts of
        Is ralts -> Is (RCase re ralts)
peIs (ECaseR _ _ e _ _ alts) (PECaseR pe palts) = case peIs e pe of
    Is re -> case peIsList alts palts of
        Is ralts -> Is (RCaseR re ralts)
peIs (ELet _ _ e b) (PELet pe pb) = case peIs e pe of
    Is re -> case peIs b pb of
        Is rb -> Is (RLet re rb)
peIs (EAbsurd _ _) PEAbsurd = Is RAbsurd
peIs (EFix _ e) PEFix = Is (RFix (eraseTerm e))
peIs (ECase _ _ _ [alt]) (PECaseProof ord _ pa) = case peIs alt pa of
    Is ra -> Is (rApplyOrd ord ra [])

-- | The runtime terms of a 'PEList' witness as a value.
peIsList :: foreach (es :: List Expr) -> PEList sig es rs -> Is rs
peIsList [] PENil = Is []
peIsList (e : es) (PECons pe pes) = case peIs e pe of
    Is r -> case peIsList es pes of
        Is rs -> Is (r : rs)

{- | The binary fundamental lemma at Level 0, before any substitution.
It walks the typing derivation and the 'ProofErased' witness together.
The result does not depend on the substitutions. See Note [Erasure
soundness] in "DHCore.Dep.Logical.Open.EraseSound".
-}
fundE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (e :: Expr) (a :: Ty) (r :: RTerm) ->
    LogicalHasType sig g L0 e a ->
    ProofErased sig e r ->
    Either NoResult (FundE sig rt g e a r)
fundE sig rt _ _ (MkLeastRoles rsig _) g (EVar x) a _ (LTyVar l lrt) PEVar = Right (FundE (\sl _ rs -> fundVarE sig rt rsig g sl x a rs l lrt))
fundE _ _ _ _ _ g (EVar x) _ _ (LTyVarR l _) PEVar = Right (FundE (\sl _ rs -> fundVarRE g sl x rs l))
fundE _ _ _ _ _ g (EVar x) _ _ (LTyVarTR l _) PEVar = Right (FundE (\sl _ rs -> fundVarTRE g sl x rs l))
fundE _ _ _ _ _ _ (EMatch m) _ _ LTyMatch PEMatch = Right (FundE (\sl _ rs -> fundMatchE sl m rs))
fundE _ _ _ _ _ _ EMultOne _ _ LTyMultOne PEMultOne = Right (FundE (\sl _ rs -> fundMultOneE sl rs))
fundE _ _ _ _ _ _ EMultMany _ _ LTyMultMany PEMultMany = Right (FundE (\sl _ rs -> fundMultManyE sl rs))
fundE _ _ _ _ _ _ (EMultMul p q) _ _ (LTyMultMul _ _) (PEMultMul pp pq) = case peIs p pp of
    Is rp -> case peIs q pq of
        Is rq -> Right (FundE (\sl _ rs -> fundMultMulE sl p q rp rq rs))
fundE _ _ _ _ _ _ (ELit l) _ _ LTyLit PELit = Right (FundE (\sl _ rs -> fundLitE sl l rs))
fundE sig rt ws _ lr g (EAbsurd t co) _ _ der@(LTyAbsurd _ _ _) PEAbsurd =
    Right (FundE (\sl _ rs -> fundAbsurdE sig rt ws lr g sl t co rs der))
fundE sig rt ws ls lr g (ELam tm mp a body) _ (RLam rb) (LTyLam _ ka de fr) (PELam pb) =
    case typeOfD sig (ETerm a : g) body (logicalToHasType sig de) of
        Is b -> case fundE sig rt ws ls lr (ETerm a : g) body b rb de pb of
            Left nr -> Left nr
            Right fb -> Right (FundE (\sl rl rs -> fundLamE sig rt g sl rl tm mp a body b rb rs ka fr fb))
fundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ELamR tm vis mp a body) _ (RLam rb) (LTyLamR _ _ kb de) (PELamR pb) =
    case typeOfD sig (ERet a : g) body (logicalToHasType sig de) of
        Is b -> case fundE sig rt ws ls lr (ERet a : g) body b rb de pb of
            Left nr -> Left nr
            Right fb -> Right (FundE (\sl rl rs -> fundLamRE sig rt rsig g sl rl tm vis mp a body b rb rs kb fb))
fundE sig rt ws ls lr g (EApp f u) b (RApp rf ru) der@(LTyApp df de) (PEApp pf pu) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TArr tm mf mp a _) -> case fundE sig rt ws ls lr g f (TArr tm mf mp a b) rf df pf of
            Left nr -> Left nr
            Right (FundE ff) -> case fundE sig rt ws ls lr g u a ru de pu of
                Left nr -> Left nr
                Right (FundE fu) -> Right (FundE (\sl rl rs -> fundAppE sig rt ws g sl rl f u rf ru tm mf mp a b rs der (ff sl rl rs) (fu sl rl rs)))
fundE sig rt ws ls lr@(MkLeastRoles rsig _) g (EApp f u) _ (RApp rf ru) der@(LTyAppR df de) (PEApp pf pu) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TPi tm vis mp a b) -> case fundE sig rt ws ls lr g f (TPi tm vis mp a b) rf df pf of
            Left nr -> Left nr
            Right (FundE ff) -> case fundE sig rt ws ls lr g u a ru de pu of
                Left nr -> Left nr
                Right (FundE fu) -> Right (FundE (\sl rl rs -> fundAppRE sig rt ws rsig g sl rl f u rf ru tm vis mp a b rs der df (ff sl rl rs) (fu sl rl rs)))
fundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ETLam tm k body) _ (RBox rb) (LTyTLamIdx lwik kb de) (PETLam pb) = case k of
    KType -> case lwik of {}
    KUnboxed _ -> case lwik of {}
    KFun _ _ _ -> case lwik of {}
    KCoFun _ _ _ -> case lwik of {}
    KTy a -> case typeOfD sig (EType (KTy a) : g) body (logicalToHasType sig de) of
        Is b -> case fundE sig rt ws ls lr (EType (KTy a) : g) body b rb de pb of
            Left nr -> Left nr
            Right fb -> Right (FundE (\sl rl rs -> fundTLamIdxE sig rt rsig g sl rl tm a body b rb rs kb fb))
fundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ETApp f t) _ (RUnbox rf) der@(LTyTAppIdx df _) (PETApp pf) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TAll tm mf (KTy a) b) -> case fundE sig rt ws ls lr g f (TAll tm mf (KTy a) b) rf df pf of
            Left nr -> Left nr
            Right (FundE ff) -> Right (FundE (\sl rl rs -> fundTAppIdxE sig rt ws rsig g sl f rf t tm mf a b rs der df (ff sl rl rs)))
fundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoLam t1 t2 body) _ (RCoLam rb) (LTyCoLam _ _ kb de) (PECoLam pb) =
    case typeOfD sig (ECoer t1 t2 : g) body (logicalToHasType sig de) of
        Is b -> case fundE sig rt ws ls lr (ECoer t1 t2 : g) body b rb de pb of
            Left nr -> Left nr
            Right fb -> Right (FundE (\sl rl rs -> fundCoLamE sig rt rsig g sl rl t1 t2 body b rb rs kb fb))
fundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoLamR t1 t2 body) _ (RCoLam rb) (LTyCoLamR _ _ kb de) (PECoLamR pb) =
    case typeOfD sig (ECoerR t1 t2 : g) body (logicalToHasType sig de) of
        Is b -> case fundE sig rt ws ls lr (ECoerR t1 t2 : g) body b rb de pb of
            Left nr -> Left nr
            Right fb -> Right (FundE (\sl rl rs -> fundCoLamRE sig rt rsig g sl rl t1 t2 body b rb rs kb fb))
fundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoApp f co) _ (RCoApp rf) der@(LTyCoApp df hco) (PECoApp pf) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArr t1 t2 b) -> case fundE sig rt ws ls lr g f (TCoArr t1 t2 b) rf df pf of
            Left nr -> Left nr
            Right (FundE ff) -> Right (FundE (\sl rl rs -> fundCoAppE sig rt ws rsig g sl f rf co t1 t2 b rs der df (ff sl rl rs)))
fundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoAppR f rco) _ (RCoApp rf) der@(LTyCoAppR df hrco) (PECoAppR pf) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArrR t1 t2 b) -> case fundE sig rt ws ls lr g f (TCoArrR t1 t2 b) rf df pf of
            Left nr -> Left nr
            Right (FundE ff) -> Right (FundE (\sl rl rs -> fundCoAppRE sig rt ws rsig g sl f rf rco t1 t2 b rs der df (ff sl rl rs)))
fundE sig rt ws ls lr g (ECast e0 co) a r (LTyCastPrim de hco) (PECast pe) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> case fundE sig rt ws ls lr g e0 te r de pe of
            Left nr -> Left nr
            Right (FundE fe) -> Right (FundE (\sl rl rs -> fundCastE sig rt ws ls lr g sl e0 r co te a rs de hco LKPrim (fe sl rl rs)))
fundE sig rt ws ls lr g (ECast e0 co) a r (LTyCast de hco kt2) (PECast pe) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> case fundE sig rt ws ls lr g e0 te r de pe of
            Left nr -> Left nr
            Right (FundE fe) -> Right (FundE (\sl rl rs -> fundCastE sig rt ws ls lr g sl e0 r co te a rs de hco kt2 (fe sl rl rs)))
fundE sig rt ws ls lr g (ECastR e0 rco) a r (LTyCastRPrim de hrco) (PECastR pe) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> case fundE sig rt ws ls lr g e0 te r de pe of
            Left nr -> Left nr
            Right (FundE fe) -> Right (FundE (\sl rl rs -> fundCastRE sig rt ws ls lr g sl e0 r rco te a rs de hrco LKPrim (fe sl rl rs)))
fundE sig rt ws ls lr g (ECastR e0 rco) a r (LTyCastR de hrco kt2) (PECastR pe) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> case fundE sig rt ws ls lr g e0 te r de pe of
            Left nr -> Left nr
            Right (FundE fe) -> Right (FundE (\sl rl rs -> fundCastRE sig rt ws ls lr g sl e0 r rco te a rs de hrco kt2 (fe sl rl rs)))
fundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ECon d j ts _ xs kos es) _ (RCon _ _ _ rs0) der@(LTyCon ld lcon lka slots) (PECon pes) =
    case fundSlotsE sig rt ws ls lr g es slots pes of
        Left nr -> Left nr
        Right sih -> Right (FundE (\sl rl rs -> fundConE sig rt ws ls rsig g sl rl d j ts xs kos es rs0 rs ld lcon lka der sih))
fundE sig rt ws ls lr g (ECaseMatch e0 r m u) _ (RCase re [rm, ru]) (LTyCaseMatch de _ dm du) (PECaseMatch pe pm pu) =
    case fundE sig rt ws ls lr g e0 TMatchability re de pe of
        Left nr -> Left nr
        Right (FundE fe) -> case fundE sig rt ws ls lr g m r rm dm pm of
            Left nr -> Left nr
            Right (FundE fm) -> case fundE sig rt ws ls lr g u r ru du pu of
                Left nr -> Left nr
                Right (FundE fu) -> Right (FundE (\sl rl rs -> fundCaseMatchE sig rt sl rl e0 r m u re rm ru (fe sl rl rs) (fm sl rl rs) (fu sl rl rs)))
fundE sig rt ws ls lr g (ECaseLit e0 r ks arms def) _ (RCaseLit re _ rarms rdef) (LTyCaseLit de _ _ lbs ddef) (PECaseLit pe parms pdef) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is (TPrim p) -> case fundE sig rt ws ls lr g e0 (TPrim p) re de pe of
            Left nr -> Left nr
            Right (FundE fe) -> case fundLitsE sig rt ws ls lr (ETerm (TPrim p) : g) arms rarms lbs parms of
                Left nr -> Left nr
                Right lits -> case fundE sig rt ws ls lr (ETerm (TPrim p) : g) def (shiftTy Zero r) rdef ddef pdef of
                    Left nr -> Left nr
                    Right fdef -> Right (FundE (\sl rl rs -> fundCaseLitE sig rt ws g sl rl p e0 r ks arms def re rarms rdef rs de (fe sl rl rs) lits fdef))
fundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ECase q e0 r alts) _ (RCase re ralts) (LTyCase _ de ld lka _ lalts) (PECase pe palts) =
    case conPartsKArgs ld (typeOfD sig g e0 (logicalToHasType sig de)) (logicalKArgsToKArgs sig lka) of
        Is2 d ts -> case fundE sig rt ws ls lr g e0 (tConApp d ts) re de pe of
            Left nr -> Left nr
            Right (FundE fe) -> case fundAltsE sig rt ws ls lr g alts ralts lalts palts of
                Left nr -> Left nr
                Right aes -> Right (FundE (\sl rl rs -> fundCaseE sig rt ws ls rsig g sl rl q e0 r alts ralts d ts re rs de ld lka (fe sl rl rs) aes))
fundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ECase q p r [alt]) _ _ (LTyCase _ de ld lka _ lalts) (PECaseProof ord pp pa) =
    case lalts of
        LAltsCons _ _ LAltsNil -> case lookupVal sig ld of
            Is (MkDecl _ [MkCon slots]) -> case noFieldSlots slots of
                Nothing -> Left C1Mismatch
                Just nf -> case decEqSlotTags ord (slotOrder slots) of
                    Nothing -> Left C1Mismatch
                    Just Refl -> case conPartsKArgs ld (typeOfD sig g p (logicalToHasType sig de)) (logicalKArgsToKArgs sig lka) of
                        Is2 d ts -> case peIs p pp of
                            Is rp -> case peIs alt pa of
                                Is ra -> case fundE sig rt ws ls lr g p (tConApp d ts) rp de pp of
                                    Left nr -> Left nr
                                    Right (FundE fp) -> case fundAltsE sig rt ws ls lr g [alt] [ra] lalts (PECons pa PENil) of
                                        Left nr -> Left nr
                                        Right aes -> Right (FundE (\sl rl rs -> fundCaseProofE sig rt ws ls rsig g sl rl q p r alt ra slots d ts rp rs de ld lka nf (fp sl rl rs) aes))
fundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ECaseR q i e0 co r alts) _ (RCaseR re ralts) der@(LTyCaseR _ de _ hco ld lka _ lalts) (PECaseR pe palts) =
    case conPartsKArgs ld (typeOfD sig g e0 (logicalToHasType sig de)) (logicalKArgsToKArgs sig lka) of
        Is2 d ts -> case fundE sig rt ws ls lr g e0 (tConApp d ts) re de pe of
            Left nr -> Left nr
            Right (FundE fe) -> case fundAltsRE sig rt ws ls lr g alts ralts lalts palts of
                Left nr -> Left nr
                Right aes -> Right (FundE (\sl rl rs -> fundCaseRE sig rt ws ls rsig g sl rl q i e0 co r alts ralts d ts re rs der de hco ld lka (fe sl rl rs) aes))
fundE sig rt ws ls lr g (ELet mp a e0 body) _ (RLet re rb) (LTyLet _ ka de db fr _) (PELet pe pb) =
    case typeOfD sig (ETerm a : g) body (logicalToHasType sig db) of
        Is r -> case fundE sig rt ws ls lr (ETerm a : g) body r rb db pb of
            Left nr -> Left nr
            Right fb -> case isLevel ka of
                Is L0 -> case fundE sig rt ws ls lr g e0 a re de pe of
                    Left nr -> Left nr
                    Right (FundE fe) -> Right (FundE (\sl rl rs -> fundLetE sig rt g sl rl mp a e0 body r re rb rs de fr (fund0To1E sig rt g sl e0 a re rs de (fe sl rl rs)) fb))
                Is L1 -> case fundE1 sig rt ws ls lr g e0 a re de pe of
                    Left nr -> Left nr
                    Right (FundE1 fe) -> Right (FundE (\sl rl rs -> fundLetE sig rt g sl rl mp a e0 body r re rb rs de fr (fe sl rl rs) fb))
fundE _ _ _ _ _ _ (EFix _ _) _ _ (LTyFixNat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) PEFix = Left FixPoint
fundE _ _ _ _ _ _ (EFix _ _) _ _ (LTyFixNatR{}) PEFix = Left FixPoint
fundE _ _ _ _ _ _ (EFix _ _) _ _ (LTyFixData{}) PEFix = Left FixPoint

{- | The binary fundamental lemma at Level 1, before any substitution. See
Note [The binary fundamental lemma at Level 1].
-}
fundE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (e :: Expr) (a :: Ty) (r :: RTerm) ->
    LogicalHasType sig g L1 e a ->
    ProofErased sig e r ->
    Either NoResult (FundE1 sig rt g e a r)
fundE1 _ _ _ _ _ g (EVar x) _ _ (LTyVar l _) PEVar = Right (FundE1 (\sl _ rs -> fundVarE1 g sl x rs l))
fundE1 sig rt ws _ lr g (EAbsurd t co) _ _ der@(LTyAbsurd _ _ _) PEAbsurd =
    Right (FundE1 (\sl _ rs -> fundAbsurdE sig rt ws lr g sl t co rs der))
fundE1 sig rt ws ls lr g (ELam tm mp a body) _ (RLam rb) (LTyLam _ ka de fr) (PELam pb) =
    case typeOfD sig (ETerm a : g) body (logicalToHasType sig de) of
        Is b -> case fundE1 sig rt ws ls lr (ETerm a : g) body b rb de pb of
            Left nr -> Left nr
            Right fb -> Right (FundE1 (\sl rl rs -> fundLamE1 sig rt g sl rl tm mp a body b rb rs ka fr fb))
fundE1 sig rt ws ls lr g (ELamR tm vis mp a body) _ (RLam rb) (LTyLamR _ _ _ de) (PELamR pb) =
    case typeOfD sig (ERet a : g) body (logicalToHasType sig de) of
        Is b -> case fundE1 sig rt ws ls lr (ERet a : g) body b rb de pb of
            Left nr -> Left nr
            Right fb -> Right (FundE1 (\sl rl rs -> fundLamRE1 sig rt sl rl tm vis mp a body b rb rs fb))
fundE1 sig rt ws ls lr g (EApp f u) b (RApp rf ru) der@(LTyApp df de) (PEApp pf pu) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TArr tm mf mp a _) -> case fundE1 sig rt ws ls lr g f (TArr tm mf mp a b) rf df pf of
            Left nr -> Left nr
            Right (FundE1 ff) -> case fundE sig rt ws ls lr g u a ru de pu of
                Left nr -> Left nr
                Right (FundE fu) -> Right (FundE1 (\sl rl rs -> fundAppE1 sig rt ws g sl rl f u rf ru tm mf mp a b rs der (ff sl rl rs) (fu sl rl rs)))
fundE1 sig rt ws ls lr@(MkLeastRoles rsig _) g (EApp f u) _ (RApp rf ru) der@(LTyAppR df de) (PEApp pf pu) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TPi tm vis mp a b) -> case fundE1 sig rt ws ls lr g f (TPi tm vis mp a b) rf df pf of
            Left nr -> Left nr
            Right (FundE1 ff) -> case fundE sig rt ws ls lr g u a ru de pu of
                Left nr -> Left nr
                Right (FundE fu) -> Right (FundE1 (\sl rl rs -> fundAppRE1 sig rt ws rsig g sl rl f u rf ru tm vis mp a b rs der de (ff sl rl rs) (fu sl rl rs)))
fundE1 sig rt ws ls lr g (ETLam tm k body) _ (RBox rb) (LTyTLamIdx lwik _ de) (PETLam pb) = case k of
    KType -> case lwik of {}
    KUnboxed _ -> case lwik of {}
    KFun _ _ _ -> case lwik of {}
    KCoFun _ _ _ -> case lwik of {}
    KTy a -> case typeOfD sig (EType (KTy a) : g) body (logicalToHasType sig de) of
        Is b -> case fundE1 sig rt ws ls lr (EType (KTy a) : g) body b rb de pb of
            Left nr -> Left nr
            Right fb -> Right (FundE1 (\sl rl rs -> fundTLamIdxE1 sig rt sl rl tm a body b rb rs fb))
fundE1 sig rt ws ls lr g (ETLam tm _ body) _ (RBox rb) (LTyTLamType _ de) (PETLam pb) =
    case typeOfD sig (EType KType : g) body (logicalToHasType sig de) of
        Is b -> case fundE1 sig rt ws ls lr (EType KType : g) body b rb de pb of
            Left nr -> Left nr
            Right fb -> Right (FundE1 (\sl rl rs -> fundTLamTypeE1 sig rt sl rl tm body b rb rs fb))
fundE1 sig rt ws ls lr@(MkLeastRoles rsig _) g (ETApp f t) _ (RUnbox rf) der@(LTyTAppIdx df kt) (PETApp pf) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TAll tm mf (KTy a) b) -> case fundE1 sig rt ws ls lr g f (TAll tm mf (KTy a) b) rf df pf of
            Left nr -> Left nr
            Right (FundE1 ff) -> Right (FundE1 (\sl rl rs -> fundTAppIdxE1 sig rt ws rsig g sl f rf t tm mf a b rs der kt (ff sl rl rs)))
fundE1 sig rt ws ls lr g (ETApp f t) _ (RUnbox rf) der@(LTyTAppType df kt) (PETApp pf) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TAll tm mf KType b) -> case fundE1 sig rt ws ls lr g f (TAll tm mf KType b) rf df pf of
            Left nr -> Left nr
            Right (FundE1 ff) -> Right (FundE1 (\sl rl rs -> fundTAppTypeE1 sig rt ws g sl f rf t tm mf b rs der kt (ff sl rl rs)))
fundE1 sig rt ws ls lr g (ECoLam t1 t2 body) _ (RCoLam rb) (LTyCoLam _ _ _ de) (PECoLam pb) =
    case typeOfD sig (ECoer t1 t2 : g) body (logicalToHasType sig de) of
        Is b -> case fundE1 sig rt ws ls lr (ECoer t1 t2 : g) body b rb de pb of
            Left nr -> Left nr
            Right fb -> Right (FundE1 (\sl rl rs -> fundCoLamE1 sig rt sl rl t1 t2 body b rb rs fb))
fundE1 sig rt ws ls lr g (ECoLamR t1 t2 body) _ (RCoLam rb) (LTyCoLamR _ _ _ de) (PECoLamR pb) =
    case typeOfD sig (ECoerR t1 t2 : g) body (logicalToHasType sig de) of
        Is b -> case fundE1 sig rt ws ls lr (ECoerR t1 t2 : g) body b rb de pb of
            Left nr -> Left nr
            Right fb -> Right (FundE1 (\sl rl rs -> fundCoLamRE1 sig rt sl rl t1 t2 body b rb rs fb))
fundE1 sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoApp f co) _ (RCoApp rf) der@(LTyCoApp df hco) (PECoApp pf) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArr t1 t2 b) -> case fundE1 sig rt ws ls lr g f (TCoArr t1 t2 b) rf df pf of
            Left nr -> Left nr
            Right (FundE1 ff) -> Right (FundE1 (\sl rl rs -> fundCoAppE1 sig rt ws rsig g sl f rf co t1 t2 b rs der hco (ff sl rl rs)))
fundE1 sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoAppR f rco) _ (RCoApp rf) der@(LTyCoAppR df hrco) (PECoAppR pf) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArrR t1 t2 b) -> case fundE1 sig rt ws ls lr g f (TCoArrR t1 t2 b) rf df pf of
            Left nr -> Left nr
            Right (FundE1 ff) -> Right (FundE1 (\sl rl rs -> fundCoAppRE1 sig rt ws rsig g sl f rf rco t1 t2 b rs der hrco (ff sl rl rs)))
fundE1 sig rt ws ls lr g (ECaseMatch e0 r m u) _ (RCase re [rm, ru]) (LTyCaseMatch de _ dm du) (PECaseMatch pe pm pu) =
    case fundE sig rt ws ls lr g e0 TMatchability re de pe of
        Left nr -> Left nr
        Right (FundE fe) -> case fundE1 sig rt ws ls lr g m r rm dm pm of
            Left nr -> Left nr
            Right (FundE1 fm) -> case fundE1 sig rt ws ls lr g u r ru du pu of
                Left nr -> Left nr
                Right (FundE1 fu) -> Right (FundE1 (\sl rl rs -> fundCaseMatchE1 sig rt sl rl e0 r m u re rm ru (fe sl rl rs) (fm sl rl rs) (fu sl rl rs)))
fundE1 sig rt ws ls lr g (ECaseLit e0 r ks arms def) _ (RCaseLit re _ rarms rdef) (LTyCaseLit de _ _ lbs ddef) (PECaseLit pe parms pdef) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is (TPrim p) -> case fundE sig rt ws ls lr g e0 (TPrim p) re de pe of
            Left nr -> Left nr
            Right (FundE fe) -> case fundLitsE1 sig rt ws ls lr (ETerm (TPrim p) : g) arms rarms lbs parms of
                Left nr -> Left nr
                Right lits -> case fundE1 sig rt ws ls lr (ETerm (TPrim p) : g) def (shiftTy Zero r) rdef ddef pdef of
                    Left nr -> Left nr
                    Right fdef -> Right (FundE1 (\sl rl rs -> fundCaseLitE1 sig rt ws g sl rl p e0 r ks arms def re rarms rdef rs de (fe sl rl rs) lits fdef))
fundE1 sig rt ws ls lr g (ELet mp a e0 body) _ (RLet re rb) (LTyLet _ ka de db fr _) (PELet pe pb) =
    case typeOfD sig (ETerm a : g) body (logicalToHasType sig db) of
        Is r -> case fundE1 sig rt ws ls lr (ETerm a : g) body r rb db pb of
            Left nr -> Left nr
            Right fb -> case isLevel ka of
                Is L0 -> case fundE sig rt ws ls lr g e0 a re de pe of
                    Left nr -> Left nr
                    Right (FundE fe) -> Right (FundE1 (\sl rl rs -> fundLetE1 sig rt g sl rl mp a e0 body r re rb rs de fr (fund0To1E sig rt g sl e0 a re rs de (fe sl rl rs)) fb))
                Is L1 -> case fundE1 sig rt ws ls lr g e0 a re de pe of
                    Left nr -> Left nr
                    Right (FundE1 fe) -> Right (FundE1 (\sl rl rs -> fundLetE1 sig rt g sl rl mp a e0 body r re rb rs de fr (fe sl rl rs) fb))
fundE1 sig rt ws ls lr g e a r (LTy0To1 d0) pe = case fundE sig rt ws ls lr g e a r d0 pe of
    Left nr -> Left nr
    Right (FundE fe) -> Right (FundE1 (\sl rl rs -> fund0To1E sig rt g sl e a r rs d0 (fe sl rl rs)))

-- | The alternatives of 'LTyCase' with their results.
fundAltsE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (alts :: List Expr) (ralts :: List RTerm) ->
    LogicalAltsOk sig g q alts cs ts r ->
    PEList sig alts ralts ->
    Either NoResult (AltsE sig rt g q alts cs ts r ralts)
fundAltsE _ _ _ _ _ _ [] [] LAltsNil PENil = Right AENil
fundAltsE sig rt ws ls lr g (alt : alts) (ralt : ralts) (LAltsCons sm da rest) (PECons pa pas) =
    case typeOfD sig g alt (logicalToHasType sig da) of
        Is ta -> case fundE sig rt ws ls lr g alt ta ralt da pa of
            Left nr -> Left nr
            Right fa -> case fundAltsE sig rt ws ls lr g alts ralts rest pas of
                Left nr -> Left nr
                Right aes -> Right (AECons sm da fa aes)

-- | The alternatives of 'LTyCaseR' with their results.
fundAltsRE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (alts :: List Expr) (ralts :: List RTerm) ->
    LogicalAltsROk sig g q alts cs ts i d j r ->
    PEList sig alts ralts ->
    Either NoResult (AltsRE sig rt g q alts cs ts i d j r ralts)
fundAltsRE _ _ _ _ _ _ [] [] LAltsRNil PENil = Right ARENil
fundAltsRE sig rt ws ls lr g (alt : alts) (ralt : ralts) (LAltsRCons fo fm da rest) (PECons pa pas) =
    case typeOfD sig g alt (logicalToHasType sig da) of
        Is ta -> case fundE sig rt ws ls lr g alt ta ralt da pa of
            Left nr -> Left nr
            Right fa -> case fundAltsRE sig rt ws ls lr g alts ralts rest pas of
                Left nr -> Left nr
                Right aes -> Right (ARECons fo fm da fa aes)

-- | The slots of 'LTyCon' with the results of the fields.
fundSlotsE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (es :: List Expr) ->
    LogicalSlotsOk sig g slots xs kos es env ->
    PEList sig es rs ->
    Either NoResult (SlotsE sig rt g slots xs kos es env rs)
fundSlotsE _ _ _ _ _ _ [] LSlotsNil PENil = Right SENil
fundSlotsE sig rt ws ls lr g es (LSlotsExIdx kx rest) pes = case fundSlotsE sig rt ws ls lr g es rest pes of
    Left nr -> Left nr
    Right sih -> Right (SEExIdx kx sih)
fundSlotsE sig rt ws ls lr g es (LSlotsEq kco rest) pes = case fundSlotsE sig rt ws ls lr g es rest pes of
    Left nr -> Left nr
    Right sih -> Right (SEEq kco sih)
fundSlotsE sig rt ws ls lr g es (LSlotsEqR kco rest) pes = case fundSlotsE sig rt ws ls lr g es rest pes of
    Left nr -> Left nr
    Right sih -> Right (SEEqR kco sih)
fundSlotsE sig rt ws ls lr g (e : es) (LSlotsPrim de rest) (PECons pe pes) =
    case typeOfD sig g e (logicalToHasType sig de) of
        Is te -> case peIs e pe of
            Is r -> case fundE sig rt ws ls lr g e te r de pe of
                Left nr -> Left nr
                Right fe -> case fundSlotsE sig rt ws ls lr g es rest pes of
                    Left nr -> Left nr
                    Right sih -> Right (SEPrim de fe sih)
fundSlotsE sig rt ws ls lr g (e : es) (LSlotsField de rest) (PECons pe pes) =
    case typeOfD sig g e (logicalToHasType sig de) of
        Is te -> case peIs e pe of
            Is r -> case fundE sig rt ws ls lr g e te r de pe of
                Left nr -> Left nr
                Right fe -> case fundSlotsE sig rt ws ls lr g es rest pes of
                    Left nr -> Left nr
                    Right sih -> Right (SEField de fe sih)

-- | The literal branches of 'LTyCaseLit' with their results.
fundLitsE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (arms :: List Expr) (rarms :: List RTerm) ->
    LogicalLitBranches sig g L0 ks arms t ->
    PEList sig arms rarms ->
    Either NoResult (LitE sig rt g ks arms t rarms)
fundLitsE _ _ _ _ _ _ [] [] LLBNil PENil = Right LENil
fundLitsE sig rt ws ls lr g (arm : arms) (rarm : rarms) (LLBCons de rest) (PECons pe pes) =
    case typeOfD sig g arm (logicalToHasType sig de) of
        Is ta -> case fundE sig rt ws ls lr g arm ta rarm de pe of
            Left nr -> Left nr
            Right fa -> case fundLitsE sig rt ws ls lr g arms rarms rest pes of
                Left nr -> Left nr
                Right lits -> Right (LECons fa lits)

-- | The literal branches of 'LTyCaseLit' at Level 1 with their results.
fundLitsE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (arms :: List Expr) (rarms :: List RTerm) ->
    LogicalLitBranches sig g L1 ks arms t ->
    PEList sig arms rarms ->
    Either NoResult (LitE1 sig rt g ks arms t rarms)
fundLitsE1 _ _ _ _ _ _ [] [] LLBNil PENil = Right LE1Nil
fundLitsE1 sig rt ws ls lr g (arm : arms) (rarm : rarms) (LLBCons de rest) (PECons pe pes) =
    case typeOfD sig g arm (logicalToHasType sig de) of
        Is ta -> case fundE1 sig rt ws ls lr g arm ta rarm de pe of
            Left nr -> Left nr
            Right fa -> case fundLitsE1 sig rt ws ls lr g arms rarms rest pes of
                Left nr -> Left nr
                Right lits -> Right (LE1Cons fa lits)
