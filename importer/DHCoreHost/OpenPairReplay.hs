{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

-- | Recheck the open witnesses and exact arm of an imported Pair transport.
module DHCoreHost.OpenPairReplay (checkOpenBody) where

import Control.Monad (unless)
import DHCore.Dep.Check (CheckRoles, Checked (..), check, checkClosed, checkKind, checkedRolesOf)
import DHCore.Dep.Context (NoCoer (..))
import DHCore.Dep.Eq (eqE, eqTy)
import DHCore.Dep.FunExt.PointwiseNominal (NominalEqualityDecl)
import DHCore.Dep.FunExt.PointwisePair
import DHCore.Dep.Hilbert.SystemTCompile (recognizeLogicalKind0)
import DHCore.Dep.Logical.NbE (lenEntries (..))
import DHCore.Dep.Logical.Neutral (Ne (..))
import DHCore.Dep.Logical.Open.Relation (World, worldId)
import DHCore.Dep.Logical.Open.SemSub (SemSub, semSubId)
import DHCore.Dep.Logical.Positivity (LogicalSig, checkLogicalSig)
import DHCore.Dep.Logical.Skeleton (NoTypeVarCtx (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubstIdList (IdFixes (..), idSL (..))
import DHCore.Dep.Logical.Typing
import DHCore.Dep.Logical.Wk (Wk (WkId))
import DHCore.Dep.Roles (LeastRoles (..))
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Entry (..), HasType, WfSig)
import DHCoreHost.PointwiseReplay (sameDecl, toNat, traceLength)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Unit)

-- | Independently derive logical typing for a checked witness at its open type.
type LogicalWitnessRecognizer =
    foreach (sig :: Sig) ->
    CheckRoles sig ->
    foreach (g :: List Entry) (e :: Expr) (ty :: Ty) ->
    HasType sig g e ty -> Maybe (LogicalHasType sig g L0 e ty)

-- | Recheck the two actual witnesses in the open client context.
checkOpenBody :: LogicalWitnessRecognizer -> foreach (sig :: Sig) (b :: Nat) (d :: Nat) (closure :: Expr) -> IO Unit
checkOpenBody recognize sig b d closure =
    case (checkLogicalSig sig, checkClosed sig closure) of
        (Just ls, Just (Checked ws _ typed)) ->
            case eval sig ws (toNat 16) closure typed of
                Evaluated (ELamR ModeL Required _ b1 (ELamR ModeL Required _ b2 (ELam ModeP _ payload body))) trace _ _
                    | b1 == TCon b && b2 == TCon b -> do
                        checkInOpenWorld recognize sig b d payload body (mkLogicalWfSig sig ws ls)
                        putStrLn ("PASS actual open witnesses carry logical typing after " ++ show (traceLength trace) ++ " linking steps")
                _ -> fail "the linked transport did not expose its original three binders"
        (Nothing, _) -> fail "the reachable signature lacks logical positivity"
        _ -> fail "the kernel rejects the ordinary transport closure"

-- | Enter the common world with both retained arguments and the actual payload binder.
checkInOpenWorld ::
    LogicalWitnessRecognizer ->
    foreach (sig :: Sig) (b :: Nat) (d :: Nat) (payload :: Ty) (body :: Expr) ->
    LogicalWfSig sig ->
    IO Unit
checkInOpenWorld recognize sig b d payload body (MkLogicalWfSig rt ws ls lr@(MkLeastRoles rsig _)) =
    let roles = checkedRolesOf sig ws
        g = ETerm payload : [ERet (TCon b), ERet (TCon b)]
     in case (lookupAt sig b, lookupAt sig d, checkKind sig roles [ERet (TCon b), ERet (TCon b)] payload KType) of
            (Just (Found (MkDecl [] _) groundLookup), Just (Found eqDecl eqLookup), Just kind) ->
                case sameDecl eqDecl (MkDecl [KType, KTy (TVar Zero), KTy (TVar (Succ Zero))] [MkCon [SEq (MkEqn (TVar Zero) (TVar (Succ Zero)))]]) of
                    Just Refl ->
                        case (recognizeLogicalKind0 sig [ERet (TCon b), ERet (TCon b)] payload kind, eqTy (actTyAt (Succ (Succ Zero)) Zero (idSL [ERet (TCon b), ERet (TCon b)]) payload) payload) of
                            (Just lk, Just Refl) ->
                                let wc =
                                        LWCTerm
                                            lk
                                            ( LWCRet
                                                (LKConApp (Is b) (Is []) groundLookup LKArgsNil)
                                                (LWCRet (LKConApp (Is b) (Is []) groundLookup LKArgsNil) LWCNil)
                                            )
                                    wd = worldId wc (NTVTerm (NTVRet (NTVRet NTVNil))) (NCTerm (NCRet (NCRet NCNil)))
                                    ss = semSubId sig rt rsig g wd (IFCons Refl (IFCons Refl (IFCons Refl IFNil)))
                                 in checkActualCases recognize sig rt g b d body ws ls lr wd ss eqLookup
                            _ -> fail "the linked Pair payload lacks logical kinding or identity action"
                    Nothing -> fail "the linked equality declaration changed"
            _ -> fail "the linked open world does not kind-check"

-- | The inputs of the theorem, recovered by inspecting the relocated linked body.
data OpenCaseParts = OpenCaseParts !Nat !Ty !Expr !Ty !Ty !Ty !Expr !Ty !Ty

openCaseParts :: Expr -> Maybe OpenCaseParts
openCaseParts (ECase q1 first (TApp (TApp (TCon pair) _) _) [ECoLam r1 l1 (ECase q2 second _ [ECoLam r2 l2 _])]) =
    let dropCo = coerRepl (CoRefl unitBody)
     in Just (OpenCaseParts pair q1 first l1 r1 (substTy Zero dropCo q2) (substE Zero dropCo second) (substTy Zero dropCo l2) (substTy Zero dropCo r2))
openCaseParts _ = Nothing

-- | Feed the actual checked case and its two rederived scrutinees into the theorem.
checkActualCases ::
    LogicalWitnessRecognizer ->
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (b :: Nat) (d :: Nat) (body :: Expr) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    World sig WkId g g ->
    SemSub sig rt g (idSL g) g ->
    Lookup sig d NominalEqualityDecl ->
    IO Unit
checkActualCases recognize sig rt g b d body ws ls lr wd ss eqDecl = case openCaseParts body of
    Nothing -> fail "the open client does not have the two pointwise cases"
    Just (OpenCaseParts pair q1 first l1 r1 q2 second l2 r2) ->
        let expected = pairCases pair (EVar Zero) q1 first l1 r1 q2 second l2 r2
         in case eqE body expected of
                Nothing -> fail "the relocated client has a different arm shape"
                Just Refl ->
                    case ( check sig (checkedRolesOf sig ws) g expected (tConApp pair [r1, r2])
                         , checkOpenWitness recognize sig rt g b d first l1 r1 ws ls lr wd ss
                         , checkOpenWitness recognize sig rt g b d second l2 r2 ws ls lr wd ss
                         ) of
                        (Just typed, Just one, Just two) -> do
                            let roles = checkedRolesOf sig ws
                            case ( check sig roles g first (tConApp d [TCon b, l2, r2])
                                 , check sig roles g second (tConApp d [TCon b, l1, r1])
                                 ) of
                                (Nothing, Nothing) -> putStrLn "PASS neither open witness types at the other retained index"
                                _ -> fail "an open witness received the other retained index's type"
                            case openPairTransport sig rt g d pair (EVar Zero) q1 first (TCon b) l1 r1 q2 second (TCon b) l2 r2 ws wd eqDecl one two typed of
                                PairFirstNeutral residual (NeCase _) trace _ -> do
                                    unless (traceLength trace > 0 && demandedIndex residual == Just (Succ (Succ Zero))) $
                                        fail "the first retained index's demand disappeared"
                                    putStrLn ("PASS actual client stays neutral at its first Refl case in " ++ show (traceLength trace) ++ " typed steps")
                                _ -> fail "the actual open client entered a Refl branch"
                        _ -> fail "the actual body or a pointwise application lacks the required typing"

-- | Read the demanded variable in the neutral residual of this replay.
demandedIndex :: Expr -> Maybe Nat
demandedIndex (ECase _ e _ _) = demandedIndex e
demandedIndex (ECaseR _ _ e _ _ _) = demandedIndex e
demandedIndex (ECoApp e _) = demandedIndex e
demandedIndex (ECoAppR e _) = demandedIndex e
demandedIndex (ECast e _) = demandedIndex e
demandedIndex (ECastR e _) = demandedIndex e
demandedIndex (EVar n) = Just n
demandedIndex _ = Nothing

-- | Derive one witness and use the explicitly checked identity action.
checkOpenWitness ::
    LogicalWitnessRecognizer ->
    foreach (sig :: Sig) (rt :: RoleTable) (g :: List Entry) (b :: Nat) (d :: Nat) (e :: Expr) (lhs :: Ty) (rhs :: Ty) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    World sig WkId g g ->
    SemSub sig rt g (idSL g) g ->
    Maybe (PointwiseWitnessAt sig rt g d e (TCon b) lhs rhs)
checkOpenWitness recognize sig rt g b d e lhs rhs ws ls lr wd ss =
    let roles = checkedRolesOf sig ws
        n = lenEntries g
     in case ( eqE (actEAt n Zero (idSL g) e) e
             , eqTy (actTyAt n Zero (idSL g) (TCon b)) (TCon b)
             , eqTy (actTyAt n Zero (idSL g) lhs) lhs
             , eqTy (actTyAt n Zero (idSL g) rhs) rhs
             ) of
            (Just Refl, Just Refl, Just Refl, Just Refl) ->
                case check sig roles g e (tConApp d [TCon b, lhs, rhs]) of
                    Just typed -> case recognize sig roles g e (tConApp d [TCon b, lhs, rhs]) typed of
                        Just logical -> Just (pointwiseWitnessAt sig rt g g (idSL g) d e (TCon b) lhs rhs ws ls lr wd ss logical)
                        Nothing -> Nothing
                    Nothing -> Nothing
            _ -> Nothing
