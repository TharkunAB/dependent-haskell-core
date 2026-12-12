{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Host-side checked module environment backed by "DHCore.Dep.Env".

A 'CheckedEnv' pairs the kernel-validated signature and finite typing telescope
with the verified binding table (names, statuses, types, stored bodies, and
optional local-assumption provenance). It supports opaque checked bindings,
transparent definitional bindings (exposing @TVar Zero ~ shiftTy Zero (reflect
e)@), and assumed declarations, with zero dependency on the GHC API.
-}
module DHCoreHost.CheckedEnv (
    Assumption,
    CheckedEntry (..),
    CheckOutcome (..),
    CheckedEnv,
    initCheckedEnv,
    checkedEnvSig,
    checkedEnvDepth,
    checkedEnvEntries,
    setCheckedEnvEval,
    inferInCheckedEnv,
    checkLinearInCheckedEnv,
    checkLogicalInCheckedEnv,
    closeInCheckedEnv,
    closeOpaqueCheckedEntry,
    evalInCheckedEnv,
    checkAndExtendEnv,
    extendAssumedInEnv,
    extendAssumedRowInEnv,
    localAssumptions,
    formatAssumptions,
) where

import Control.Monad (foldM)
import DHCore.Dep.Check (CheckRoles, InferredIn (..), checkedRolesOf, synthIn, synthInContext, wfSig)
import DHCore.Dep.Env (
    CheckedDefs (..),
    CheckedExt (..),
    EnvMode (Complete),
    TransparentExt (..),
    extendAssumedIn,
    extendCheckedIn,
    extendTransparentIn,
 )
import DHCore.Dep.Force (derivSize, runtimeTypeSize, wfSigSize)
import DHCore.Dep.Fresh (freshFlagE, freshFlagTy)
import DHCore.Dep.Hilbert.SystemTCompile (recognizeLogicalBinding)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as IC
import DHCore.Dep.Linear.TypedUsage (CheckedTypedUsage (..), checkTypedUsage)
import DHCore.Dep.LinkedClosure (opaqueClosure, transparentClosure)
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Logical.Typing (LogicalHasType (..))
import DHCore.Dep.Run (FiniteResult (..), evalFinite)
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Syntax (
    Co (..),
    ConSpine (..),
    Expr (..),
    KCo (..),
    Kind (..),
    RArg (..),
    RCo (..),
    SizeOrdEv (..),
    SizeSubEv (..),
    SubMultCo (..),
    TermMode (..),
    Ty (..),
    shiftTy,
    tConSpine,
    unmatchableTy,
 )
import DHCore.Dep.Typing (Entry (..), WfSig)
import DHCoreHost.Mutate (prettyTy)
import DHCoreHost.OHS (OhsStatus (..))
import DHCoreHost.Traverse (
    CollectIntSet (..),
    reindexExpr,
    reindexTy,
    toNat,
    traverseVarsExpr,
    traverseVarsTy,
 )
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import Data.List (foldl', intercalate)
import Data.Maybe (listToMaybe)
import Data.Nat.Dependent (Nat (..), natToInt)
import qualified Data.Set as Set
import Data.Type.Equality ((:~:) (Refl))

-- | A local assumed binding identified by its occurrence name and 1-based scope index.
type Assumption = (String, Int)

-- | One binding recorded in a 'CheckedEnv' (including its stored body when retained).
data CheckedEntry = CheckedEntry
    { ceName :: !String
    , ceStatus :: !OhsStatus
    , ceType :: !Ty
    , ceBody :: !(Maybe Expr)
    , ceReason :: !String
    }
    deriving (Eq, Show)

data CloseStep
    = CloseOpaque !Ty !Expr
    | CloseTransparent !Ty !Expr
    | CloseUnavailable

-- | Existential wrapper around the finite-scope kernel state.
data EnvScope where
    EnvScope ::
        forall (n :: Nat).
        Is n ->
        foreach (sig :: Sig) (g :: IC.Context n) ->
        WfSig sig ->
        CheckRoles sig ->
        Maybe (WfCtx sig (IC.forgetContext g)) ->
        EnvScope

-- | Kernel-validated module environment storing checked types and bodies.
data CheckedEnv = CheckedEnv
    { ceSigRaw :: !Sig
    , ceKeepBodies :: !Bool
    , ceEvalEnabled :: !Bool
    , ceScope :: !EnvScope
    , ceAssumptions :: !(Maybe (Bool, [Set.Set Assumption]))
    , ceCloseChain :: !(Maybe [CloseStep])
    , ceCloseHasMissing :: !Bool
    , ceEntriesRev :: ![CheckedEntry]
    , ceIllKinded :: ![(Int, String)]
    {- ^ The level and the name of each entry whose type does not kind-check.
    See Note [Assumed rows whose types do not kind-check].
    -}
    }

-- | Outcome of validating and extending one binding in a 'CheckedEnv'.
data CheckOutcome
    = CheckPassed !CheckedEnv !(Maybe (Set.Set Assumption)) !(Maybe String)
    | CheckFailed !CheckedEnv !String
    | CheckScopeError !String

-- | Validate a signature with the kernel and initialize an empty 'CheckedEnv'.
initCheckedEnv :: Bool -> Bool -> Bool -> Sig -> Either String CheckedEnv
initCheckedEnv keepBodies evalEnabled trackAssumptions sig =
    case wfSig sig of
        Just ws
            | wfSigSize ws > 0 ->
                let cr = checkedRolesOf sig ws
                    scope = EnvScope (Is Zero) sig IC.Empty ws cr (Just EmptyCtx)
                 in Right
                        CheckedEnv
                            { ceSigRaw = sig
                            , ceKeepBodies = keepBodies || evalEnabled
                            , ceEvalEnabled = evalEnabled
                            , ceScope = scope
                            , ceAssumptions = if trackAssumptions then Just (False, []) else Nothing
                            , ceCloseChain = Just []
                            , ceCloseHasMissing = False
                            , ceEntriesRev = []
                            , ceIllKinded = []
                            }
        _ -> Left "the kernel rejects the signature"

-- | The validated signature of a 'CheckedEnv'.
checkedEnvSig :: CheckedEnv -> Sig
checkedEnvSig = ceSigRaw

-- | Current de Bruijn telescope depth of a 'CheckedEnv'.
checkedEnvDepth :: CheckedEnv -> Int
checkedEnvDepth env = case ceScope env of
    EnvScope (Is n) _ _ _ _ _ -> natToInt n

-- | All recorded bindings in declaration order.
checkedEnvEntries :: CheckedEnv -> [CheckedEntry]
checkedEnvEntries = reverse . ceEntriesRev

{- | Verify a binding against the full polymorphic graded kernel usage checker
('DHCore.Dep.Linear.TypedUsage.checkTypedUsage') layered over its verified
'HasType' derivation. Prior top-level module bindings in 'CheckedEnv' are
treated as unrestricted.
-}
checkLinearInCheckedEnv :: CheckedEnv -> Expr -> Ty -> Bool
checkLinearInCheckedEnv env expr ty = case ceScope env of
    EnvScope (Is n) sig g _ cr mwg -> case mwg of
        Nothing -> False
        Just wg
            | not (null (illKindedIn env (`freshFlagE` expr))) -> False
            | otherwise -> case I.elaborateE n n expr of
                Just (I.ImageE (Is term) Refl) -> case synthInContext sig cr g wg term of
                    Just (InferredIn (Is a) d)
                        | derivSize d > 0 && I.forgetTy a == ty ->
                            case checkTypedUsage sig (IC.forgetContext g) (I.forgetE term) d of
                                Just (CheckedTypedUsage _ u) -> u `seq` True
                                Nothing -> False
                    _ -> False
                Nothing -> False

{- | The head rule of the logical derivation of a binding, if the recognizer
of the logical fragment ('recognizeLogicalBinding') gives one: @fix@ for
'LTyFixNat', 'LTyFixNatR' and 'LTyFixData'. The other rules give @term@.
-}
checkLogicalInCheckedEnv :: CheckedEnv -> Expr -> Maybe String
checkLogicalInCheckedEnv env expr = case ceScope env of
    EnvScope (Is n) sig g _ cr mwg -> case mwg of
        Nothing -> Nothing
        Just wg
            | not (null (illKindedIn env (`freshFlagE` expr))) -> Nothing
            | otherwise -> case I.elaborateE n n expr of
                Just (I.ImageE (Is term) Refl) -> case synthInContext sig cr g wg term of
                    Just (InferredIn (Is a) d) -> case recognizeLogicalBinding sig cr (IC.forgetContext g) (I.forgetE term) (I.forgetTy a) d of
                        Just LTyFixNat{} -> Just "fix"
                        Just LTyFixNatR{} -> Just "fix"
                        Just LTyFixData{} -> Just "fix"
                        Just _ -> Just "term"
                        Nothing -> Nothing
                    Nothing -> Nothing
                Nothing -> Nothing

-- | Enable or disable closed-term evaluation while preserving stored closure steps.
setCheckedEnvEval :: Bool -> CheckedEnv -> CheckedEnv
setCheckedEnvEval evalEnabled env =
    env
        { ceEvalEnabled = evalEnabled
        , ceKeepBodies = ceKeepBodies env || evalEnabled
        }

-- | Infer the type of an expression in the current telescope, forcing its derivation.
inferInCheckedEnv :: CheckedEnv -> Expr -> Maybe Ty
inferInCheckedEnv env e = case ceScope env of
    EnvScope (Is n) sig g _ cr mwg -> case mwg of
        Nothing -> Nothing
        Just wg
            | not (null (illKindedIn env (`freshFlagE` e))) -> Nothing
            | otherwise -> case I.elaborateE n n e of
                Just (I.ImageE (Is term) Refl) -> case synthInContext sig cr g wg term of
                    Just (InferredIn (Is a) d) | derivSize d > 0 -> Just (I.forgetTy a)
                    _ -> Nothing
                Nothing -> Nothing

{- Note [Dead-binding pruning before closed evaluation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'evalInCheckedEnv' closes the target expression over 'ceCloseChain' and runs
the kernel evaluator ('synthIn' and 'evalFinite') in the empty context.
Wrapping dead preceding bindings around the target term builds nested
call-by-name 'ELet' and 'ECoApp'/'EApp'/'ELamR'/'ECoLam' redexes whose
preservation derivations grow quickly with the number of dead wrappers.

'pruneCloseChain' removes unreachable steps before building the closed term:

  1. Collect all free de Bruijn levels referenced by the target expression.
  2. Scan 'ceCloseChain' in reverse declaration order (newest first). Keep a
     'CloseOpaque' step when its single level is needed. Keep a
     'CloseTransparent' step (both its retained value slot and its equation
     slot) when either of its two levels is needed. Add all free de Bruijn
     levels of each kept step's type and body to the needed set.
     An assumed value or a rejected equation occupies one unavailable slot.
     If pruning keeps any unavailable slot, 'closeInCheckedEnv' fails.
  3. Assign compact de Bruijn levels @0 .. M - 1@ to the kept steps in
     declaration order, and re-index each kept step and the target expression
     with 'reindexTy' and 'reindexExpr'.

Explicit replay can close an expression that does not reach an unavailable
slot. Ordinary importer evaluation still stops after the first assumption.

The kernel checks the pruned closed expression from scratch with 'I.elaborateE',
'synthIn', and 'evalFinite', so pruning adds no trust.
-}

{- | Prune dead bindings from 'ceCloseChain' before closing an expression for
evaluation. See Note [Dead-binding pruning before closed evaluation].
-}
pruneCloseChain :: [CloseStep] -> Expr -> ([CloseStep], Expr)
pruneCloseChain stepsRev e =
    let (totalDepth, indexedAsc) = assignLevels 0 (reverse stepsRev)
        freeIn depth trav x acc =
            runCollectIntSet
                ( trav
                    ( \c v ->
                        CollectIntSet $ \s ->
                            let !vi = natToInt v
                             in if vi >= c
                                    then
                                        let !lvl = depth - 1 - (vi - c)
                                         in if lvl >= 0 then IntSet.insert lvl s else s
                                    else s
                    )
                    0
                    x
                )
                acc
        stepFree depth step acc = case step of
            CloseOpaque a ex -> freeIn depth traverseVarsExpr ex (freeIn depth traverseVarsTy a acc)
            CloseTransparent a ex -> freeIn depth traverseVarsExpr ex (freeIn depth traverseVarsTy a acc)
            CloseUnavailable -> acc
        stepNeeded needed lvl step = case step of
            CloseOpaque _ _ -> IntSet.member lvl needed
            CloseTransparent _ _ -> IntSet.member lvl needed || IntSet.member (lvl + 1) needed
            CloseUnavailable -> IntSet.member lvl needed
        (_, keptAsc) =
            foldl'
                ( \(!needed, !kept) item@(lvl, _, step) ->
                    if stepNeeded needed lvl step
                        then (stepFree lvl step needed, item : kept)
                        else (needed, kept)
                )
                (freeIn totalDepth traverseVarsExpr e IntSet.empty, [])
                (reverse indexedAsc)
     in if length keptAsc == length indexedAsc
            then (stepsRev, e)
            else
                let remapVar oldDepth newDepth levelMap c v =
                        let !vi = natToInt v
                         in if vi < c
                                then v
                                else
                                    let !oldLvl = oldDepth - 1 - (vi - c)
                                     in case IntMap.lookup oldLvl levelMap of
                                            Just newLvl -> toNat (c + (newDepth - 1 - newLvl))
                                            Nothing -> v
                    (finalDepth, finalMap, reindexedRev) =
                        foldl'
                            ( \(!newDepth, !levelMap, !accRev) (oldLvl, w, step) ->
                                let f = remapVar oldLvl newDepth levelMap
                                    step' = case step of
                                        CloseOpaque a ex -> CloseOpaque (reindexTy f 0 a) (reindexExpr f 0 ex)
                                        CloseTransparent a ex -> CloseTransparent (reindexTy f 0 a) (reindexExpr f 0 ex)
                                        CloseUnavailable -> CloseUnavailable
                                    levelMap' = case step of
                                        CloseOpaque _ _ -> IntMap.insert oldLvl newDepth levelMap
                                        CloseTransparent _ _ ->
                                            IntMap.insert (oldLvl + 1) (newDepth + 1) (IntMap.insert oldLvl newDepth levelMap)
                                        CloseUnavailable -> levelMap
                                 in (newDepth + w, levelMap', step' : accRev)
                            )
                            (0, IntMap.empty, [])
                            keptAsc
                    e' = reindexExpr (remapVar totalDepth finalDepth finalMap) 0 e
                 in (reindexedRev, e')
  where
    stepWidth (CloseOpaque _ _) = 1
    stepWidth (CloseTransparent _ _) = 2
    stepWidth CloseUnavailable = 1
    assignLevels !depth [] = (depth, [])
    assignLevels !depth (s : ss) =
        let !w = stepWidth s
            (tot, rest) = assignLevels (depth + w) ss
         in (tot, (depth, w, s) : rest)

-- | Close an expression over the reachable stored bodies in 'CheckedEnv'.
closeInCheckedEnv :: CheckedEnv -> Expr -> Maybe Expr
closeInCheckedEnv env e = do
    steps <- ceCloseChain env
    let (prunedSteps, prunedExpr) = pruneCloseChain steps e
    foldM wrapStep prunedExpr prunedSteps
  where
    wrapStep body (CloseOpaque ty rhs) = Just (opaqueClosure ty rhs body)
    wrapStep body (CloseTransparent ty rhs) = Just (transparentClosure ty rhs body)
    wrapStep _ CloseUnavailable = Nothing

-- | Prune a verified entry's telescope and keep the reachable opaque bindings as lets.
closeOpaqueCheckedEntry :: CheckedDefs Complete sig g -> Expr -> Either String Expr
closeOpaqueCheckedEntry defs e =
    let (steps, entry) = pruneCloseChain (closeSteps defs) e
     in foldM wrapOpaque entry steps
  where
    closeSteps :: CheckedDefs Complete sig g -> [CloseStep]
    closeSteps DefsEmpty = []
    closeSteps (DefChecked (Is a) (Is rhs) _ _ rest) = CloseOpaque a rhs : closeSteps rest
    closeSteps (DefTransparent (Is a) (Is rhs) _ _ rest) = CloseTransparent a rhs : closeSteps rest

    wrapOpaque body (CloseOpaque a rhs) = Right (opaqueClosure a rhs body)
    wrapOpaque _ (CloseTransparent _ _) = Left "a reachable transparent definition has a retained equation slot"
    wrapOpaque _ CloseUnavailable = Left "a reachable definition has no checked body"

-- | Evaluate a closed datatype expression by closing it over the stored bodies in 'CheckedEnv'.
evalInCheckedEnv :: CheckedEnv -> Ty -> Expr -> Maybe String
evalInCheckedEnv env ty e
    | not (ceEvalEnabled env) || ceCloseHasMissing env || not (isDataResult ty) = Nothing
    | Just closed <- closeInCheckedEnv env e = Just (evalClosed closed)
    | otherwise = Nothing
  where
    isDataResult TMatchability = True
    isDataResult TMultiplicity = True
    isDataResult t = case tConSpine t of
        IsConSpine _ _ -> True
        _ -> False
    fuel = iterate Succ Zero !! 10000
    evalClosed :: foreach (closed :: Expr) -> String
    evalClosed closed = case ceScope env of
        EnvScope _ sig _ ws cr _ -> case I.elaborateE Zero Zero closed of
            Just (I.ImageE (Is term) Refl) -> case synthIn sig cr IC.Empty term of
                Just (InferredIn (Is a) d) ->
                    derivSize d `seq` case evalFinite sig ws fuel term a d of
                        FiniteLimit _ _ _ -> "out of fuel"
                        FiniteValue (Is v) _ _ dv -> derivSize dv `seq` show (I.forgetE v)
                Nothing -> "not evaluated: the kernel rejects the closed expression"
            Nothing -> "not evaluated: the kernel rejects the closed expression"

{- | Find previously assumed local bindings mentioned in a type or expression
in a single traversal, with an @O(1)@ fast path when no earlier entry carries
assumptions.
-}
localAssumptions :: Ty -> Maybe Expr -> [Set.Set Assumption] -> Set.Set Assumption
localAssumptions ty mBody past
    | IntMap.null initial = Set.empty
    | otherwise = snd (goMaybeExpr 0 mBody (goTy 0 ty (initial, Set.empty)))
  where
    !initial = IntMap.fromList [(ix, s) | (ix, s) <- zip [0 ..] past, not (Set.null s)]

    freeOffset :: Int -> Nat -> Int
    freeOffset !d n
        | d == 0 = natToInt n
        | otherwise = case n of
            Zero -> -1
            Succ n' -> freeOffset (d - 1) n'

    goVar :: Int -> Nat -> (IntMap.IntMap (Set.Set Assumption), Set.Set Assumption) -> (IntMap.IntMap (Set.Set Assumption), Set.Set Assumption)
    goVar !d n st@(remMap, acc)
        | IntMap.null remMap = st
        | otherwise =
            let !ix = freeOffset d n
             in if ix < 0
                    then st
                    else case IntMap.updateLookupWithKey (\_ _ -> Nothing) ix remMap of
                        (Just roots, remMap') ->
                            let !acc' = Set.union roots acc
                             in (remMap', acc')
                        (Nothing, _) -> st

    goList ::
        (Int -> a -> (IntMap.IntMap (Set.Set Assumption), Set.Set Assumption) -> (IntMap.IntMap (Set.Set Assumption), Set.Set Assumption)) ->
        Int ->
        [a] ->
        (IntMap.IntMap (Set.Set Assumption), Set.Set Assumption) ->
        (IntMap.IntMap (Set.Set Assumption), Set.Set Assumption)
    goList _ _ [] st = st
    goList f !d (x : xs) st
        | IntMap.null (fst st) = st
        | otherwise = goList f d xs (f d x st)

    goMaybeExpr !d mExpr st = case mExpr of
        Nothing -> st
        Just e -> goExpr d e st

    goKind !d k st
        | IntMap.null (fst st) = st
        | otherwise = case k of
            KType -> st
            KUnboxed _ -> st
            KTy a -> goTy d a st
            KFun m k1 k2 -> goKind (d + 1) k2 (goKind d k1 (goTy d m st))
            KCoFun t1 t2 k2 -> goKind (d + 1) k2 (goTy d t2 (goTy d t1 st))

    goTy !d t st
        | IntMap.null (fst st) = st
        | otherwise = case t of
            TVar y -> goVar d y st
            TMatchability -> st
            TMultiplicity -> st
            TMultOne -> st
            TMultMany -> st
            TMultMul p q -> goTy d q (goTy d p st)
            TSize -> st
            TExtSize -> st
            TSize0 -> st
            TSizeUp i -> goTy d i st
            TSizeMax i j -> goTy d j (goTy d i st)
            TSizeFin i -> goTy d i st
            TSizeInfty -> st
            TSizeLt _ i j -> goTy d j (goTy d i st)
            TSizeLe _ i j -> goTy d j (goTy d i st)
            TSizeSub a b -> goTy d b (goTy d a st)
            TDelayed _ i fn -> goTy d fn (goTy d i st)
            TSizeArr p b -> goTy d b (goTy d p st)
            THidden e -> goExpr d e st
            TArr _ m mp a b -> goTy d b (goTy d a (goTy d mp (goTy d m st)))
            TAll _ m k b -> goTy (d + 1) b (goKind d k (goTy d m st))
            TExists _ k b -> goTy (d + 1) b (goKind d k st)
            TPi _ _ mp a b -> goTy (d + 1) b (goTy d a (goTy d mp st))
            TCoArr t1 t2 b -> goTy (d + 1) b (goTy d t2 (goTy d t1 st))
            TCoArrR t1 t2 b -> goTy (d + 1) b (goTy d t2 (goTy d t1 st))
            TCon _ -> st
            TFam _ args -> goList goTy d args st
            TPrim _ -> st
            TSolo field -> goTy d field st
            TApp f a -> goTy d a (goTy d f st)
            TCast u kco -> goKCo d kco (goTy d u st)
            TCApp f co -> goCo d co (goTy d f st)
            TPro _ _ ts fs -> goList goTy d fs (goList goTy d ts st)
            TTm e -> goExpr d e st

    goKCo !d kco st
        | IntMap.null (fst st) = st
        | otherwise = case kco of
            KCoRefl k -> goKind d k st
            KCoSym k -> goKCo d k st
            KCoTrans k1 k2 -> goKCo d k2 (goKCo d k1 st)
            KCoTy c -> goCo d c st
            KCoFunK cm k1 k2 -> goKCo (d + 1) k2 (goKCo d k1 (goCo d cm st))
            KCoCoFun e1 e2 kb -> goKCo (d + 1) kb (goCo d e2 (goCo d e1 st))
            KCoAllDom rco -> goRCo d rco st

    goCo !d c st
        | IntMap.null (fst st) = st
        | otherwise = case c of
            CoVar y -> goVar d y st
            CoRefl t -> goTy d t st
            CoSym c1 -> goCo d c1 st
            CoTrans c1 c2 -> goCo d c2 (goCo d c1 st)
            CoCon _ cs -> goList goCo d cs st
            CoFamily _ _ ts lhs -> goList goTy d lhs (goList goTy d ts st)
            CoFamilyCong _ cs -> goList goCo d cs st
            CoApp c1 c2 -> goCo d c2 (goCo d c1 st)
            CoCApp c0 c1 c2 -> goCo d c2 (goCo d c1 (goCo d c0 st))
            CoAppL c1 -> goCo d c1 st
            CoAppR c1 -> goCo d c1 st
            CoPro _ _ ts cs -> goList goCo d cs (goList goTy d ts st)
            CoStep e1 e2 -> goExpr d e2 (goExpr d e1 st)
            CoNth _ c1 -> goCo d c1 st
            CoCall f cs -> goList goCo d cs (goExpr d f st)
            CoFunExt _ left right proof -> goExpr d proof (goTy d right (goTy d left st))
            CoCase q c1 c2 cs -> goList goCo d cs (goCo d c2 (goCo d c1 (goTy d q st)))
            CoCaseR q c1 c2 c3 c4 c5 cs -> goList goCo d cs (goCo d c5 (goCo d c4 (goCo d c3 (goCo d c2 (goCo d c1 (goTy d q st))))))
            CoFieldR _ _ xs kos es rco -> goRCo d rco (goList goExpr d es (goList goRArg d kos (goList goTy d xs st)))
            CoCoArrL rco -> goRCo d rco st
            CoCoArrR rco -> goRCo d rco st
            CoKindDom kco -> goKCo d kco st
            CoMultMul c1 c2 -> goCo d c2 (goCo d c1 st)
            CoSelMult c1 -> goCo d c1 st
            CoSelMultR rco -> goRCo d rco st
            CoSizeUp c1 -> goCo d c1 st
            CoSizeUpDom c1 -> goCo d c1 st
            CoSizeMax c1 c2 -> goCo d c2 (goCo d c1 st)
            CoSizeFin c1 -> goCo d c1 st
            CoSizeFinDom c1 -> goCo d c1 st
            CoSizeLt _ c1 c2 -> goCo d c2 (goCo d c1 st)
            CoSizeLe _ c1 c2 -> goCo d c2 (goCo d c1 st)
            CoSizeOrdL c1 -> goCo d c1 st
            CoSizeOrdR c1 -> goCo d c1 st
            CoSizeSub c1 c2 -> goCo d c2 (goCo d c1 st)
            CoSizeSubL c1 -> goCo d c1 st
            CoSizeSubR c1 -> goCo d c1 st
            CoDelayed _ c1 c2 -> goCo d c2 (goCo d c1 st)
            CoDelayedSize r1 -> goRCo d r1 st
            CoDelayedFn r1 -> goRCo d r1 st
            CoSizeArr c1 c2 -> goCo d c2 (goCo d c1 st)
            CoSizeArrDom r1 -> goRCo d r1 st
            CoSizeArrCod c1 -> goCo d c1 st
            CoArr _ m cpi c1 c2 -> goCo d c2 (goCo d c1 (goCo d cpi (goTy d m st)))
            CoAll _ mf k c1 -> goCo (d + 1) c1 (goKind d k (goTy d mf st))
            CoAllD _ cm kco c1 -> goCo (d + 1) c1 (goKCo d kco (goCo d cm st))
            CoExists _ c1 -> goCo d c1 st
            CoPi _ _ _ mp a c1 -> goCo (d + 1) c1 (goTy d a (goTy d mp st))
            CoPiD _ _ _ cpi c1 c2 -> goCo (d + 1) c2 (goCo d c1 (goCo d cpi st))
            CoCoArr e1 e2 b -> goCo (d + 1) b (goCo d e2 (goCo d e1 st))
            CoPiDom c1 -> goCo d c1 st
            CoDom c1 -> goCo d c1 st
            CoCod c1 -> goCo d c1 st
            CoInst c1 arg -> goCo d arg (goCo d c1 st)
            CoInstR c1 arg -> goCo d arg (goCo d c1 st)
            CoCoInst c1 a1 a2 -> goCo d a2 (goCo d a1 (goCo d c1 st))
            CoGRefl t c1 -> goCo d c1 (goTy d t st)
            CoGReflFun t kco -> goKCo d kco (goTy d t st)
            CoLam _ mp ca cb -> goCo (d + 1) cb (goCo d ca (goTy d mp st))
            CoLamR _ _ _ mp ca cb -> goCo (d + 1) cb (goCo d ca (goTy d mp st))
            CoTLam _ kco cb -> goCo (d + 1) cb (goKCo d kco st)
            CoCoLam e1 e2 cb -> goCo (d + 1) cb (goCo d e2 (goCo d e1 st))
            CoFix ca cb -> goCo (d + 1) cb (goCo d ca st)
            CoLet mp ca ce cb -> goCo (d + 1) cb (goCo d ce (goCo d ca (goTy d mp st)))
            CoAbsurd dr c1 c2 -> goCo d c2 (goCo d c1 (goCo d dr st))

    goRCo !d rc st
        | IntMap.null (fst st) = st
        | otherwise = case rc of
            RCoVar y -> goVar d y st
            RCoRefl t -> goTy d t st
            RCoReplay t1 t2 e1 e2 -> goExpr d e2 (goExpr d e1 (goTy d t2 (goTy d t1 st)))
            RCoPackPush t1 t2 e r1 -> goRCo d r1 (goExpr d e (goTy d t2 (goTy d t1 st)))
            RCoSym r1 -> goRCo d r1 st
            RCoTrans r1 r2 -> goRCo d r2 (goRCo d r1 st)
            RCoSub c1 -> goCo d c1 st
            RCoNew _ ts -> goList goTy d ts st
            RCoArr _ m cpi r1 r2 -> goRCo d r2 (goRCo d r1 (goCo d cpi (goTy d m st)))
            RCoAll _ mf k r1 -> goRCo (d + 1) r1 (goKind d k (goTy d mf st))
            RCoAllD _ cm kco r1 -> goRCo (d + 1) r1 (goKCo d kco (goCo d cm st))
            RCoExists _ r1 -> goRCo d r1 st
            RCoPi _ _ _ mp a r1 -> goRCo (d + 1) r1 (goTy d a (goTy d mp st))
            RCoPiD _ _ _ cpi c1 r2 -> goRCo (d + 1) r2 (goCo d c1 (goCo d cpi st))
            RCoCon _ rargs -> goList goRArg d rargs st
            RCoApp r1 c2 -> goCo d c2 (goRCo d r1 st)
            RCoDom r1 -> goRCo d r1 st
            RCoCod r1 -> goRCo d r1 st
            RCoInst r1 t -> goTy d t (goRCo d r1 st)
            RCoInstK r1 t -> goTy d t (goRCo d r1 st)
            RCoInstArr r1 t -> goTy d t (goRCo d r1 st)
            RCoFunDom r1 -> goRCo d r1 st
            RCoFunInst r1 e -> goExpr d e (goRCo d r1 st)
            RCoPiDom r1 -> goRCo d r1 st
            RCoInstR r1 e -> goExpr d e (goRCo d r1 st)
            RCoCoInst r1 c1 -> goCo d c1 (goRCo d r1 st)
            RCoRCoArrL r1 -> goRCo d r1 st
            RCoRCoArrR r1 -> goRCo d r1 st
            RCoRCoInst r1 r2 -> goRCo d r2 (goRCo d r1 st)
            RCoField _ _ xs kos es r1 -> goRCo d r1 (goList goExpr d es (goList goRArg d kos (goList goTy d xs st)))
            RCoSizeArr c1 r1 -> goRCo d r1 (goCo d c1 st)
            RCoSizeArrCod r1 -> goRCo d r1 st
            RCoSoloField r1 -> goRCo d r1 st

    goRArg !d arg st
        | IntMap.null (fst st) = st
        | otherwise = case arg of
            RANom c1 -> goCo d c1 st
            RARep r1 -> goRCo d r1 st
            RAPhant t1 t2 -> goTy d t2 (goTy d t1 st)
            RASizeOrd ev -> goSizeOrdEv d ev st
            RASizeSub ev -> goSizeSubEv d ev st

    goSizeOrdEv !d ev st
        | IntMap.null (fst st) = st
        | otherwise = case ev of
            SOrdVar y -> goVar d y st
            SOrdCast e1 c1 c2 -> goCo d c2 (goCo d c1 (goSizeOrdEv d e1 st))
            SOrdReflLe _ t -> goTy d t st
            SOrdZeroLe t -> goTy d t st
            SOrdUpLt t -> goTy d t st
            SOrdTransLe _ e1 e2 -> goSizeOrdEv d e2 (goSizeOrdEv d e1 st)
            SOrdTransLt _ e1 e2 -> goSizeOrdEv d e2 (goSizeOrdEv d e1 st)
            SOrdTransLtLe _ e1 e2 -> goSizeOrdEv d e2 (goSizeOrdEv d e1 st)
            SOrdTransLeLt _ e1 e2 -> goSizeOrdEv d e2 (goSizeOrdEv d e1 st)
            SOrdLtToLe e1 -> goSizeOrdEv d e1 st
            SOrdUpMonoLe e1 -> goSizeOrdEv d e1 st
            SOrdUpMonoLt e1 -> goSizeOrdEv d e1 st
            SOrdLtUp e1 -> goSizeOrdEv d e1 st
            SOrdUpLe e1 -> goSizeOrdEv d e1 st
            SOrdMaxL t1 t2 -> goTy d t2 (goTy d t1 st)
            SOrdMaxR t1 t2 -> goTy d t2 (goTy d t1 st)
            SOrdMaxLubLe e1 e2 -> goSizeOrdEv d e2 (goSizeOrdEv d e1 st)
            SOrdMaxLubLt _ e1 e2 -> goSizeOrdEv d e2 (goSizeOrdEv d e1 st)
            SOrdFinInf t -> goTy d t st
            SOrdLeInf t -> goTy d t st
            SOrdExtZeroLe t -> goTy d t st
            SOrdFinMonoLe e1 -> goSizeOrdEv d e1 st
            SOrdFinUnpackLe e1 -> goSizeOrdEv d e1 st
            SOrdFinLt e1 -> goSizeOrdEv d e1 st
            SOrdFinUnpackLt e1 -> goSizeOrdEv d e1 st
            SOrdExtLtToLe e1 -> goSizeOrdEv d e1 st
            SOrdExtUpLe e1 -> goSizeOrdEv d e1 st
            SOrdExtLtToUpLe e1 -> goSizeOrdEv d e1 st
            SOrdExtMaxLubLe e1 e2 -> goSizeOrdEv d e2 (goSizeOrdEv d e1 st)

    goSizeSubEv !d ev st
        | IntMap.null (fst st) = st
        | otherwise = case ev of
            SSubVar y -> goVar d y st
            SubCast e1 c1 -> goCo d c1 (goSizeSubEv d e1 st)
            SubRefl t -> goTy d t st
            SubTrans e1 e2 -> goSizeSubEv d e2 (goSizeSubEv d e1 st)
            SubFun _ mf mp e1 e2 -> goSizeSubEv d e2 (goSizeSubEv d e1 (goTy d mp (goTy d mf st)))
            SubDelay _ i j fn1 fn2 ordEv subEv ->
                goSizeSubEv d subEv (goSizeOrdEv d ordEv (goTy d fn2 (goTy d fn1 (goTy d j (goTy d i st)))))

    goSubMultCo !d sc st
        | IntMap.null (fst st) = st
        | otherwise = case sc of
            SMCoRefl t -> goTy d t st
            SMCoOne _ mf w a b -> goTy d b (goTy d a (goTy d w (goTy d mf st)))
            SMCoArr _ mf mp sc1 sc2 -> goSubMultCo d sc2 (goSubMultCo d sc1 (goTy d mp (goTy d mf st)))
            SMCoAll _ mf k sc1 -> goSubMultCo (d + 1) sc1 (goKind d k (goTy d mf st))
            SMCoPi _ _ mp a sc1 -> goSubMultCo (d + 1) sc1 (goTy d a (goTy d mp st))
            SMCoTrans sc1 sc2 -> goSubMultCo d sc2 (goSubMultCo d sc1 st)

    goExpr !d e st
        | IntMap.null (fst st) = st
        | otherwise = case e of
            EVar y -> goVar d y st
            EMatch _ -> st
            EMultOne -> st
            EMultMany -> st
            EMultMul p q -> goExpr d q (goExpr d p st)
            ESize0 -> st
            ESizeUp x -> goExpr d x st
            ESizeMax x y -> goExpr d y (goExpr d x st)
            ESizeFin x -> goExpr d x st
            ESizeInfty -> st
            ELam _ mp a b -> goExpr (d + 1) b (goTy d a (goTy d mp st))
            ELamR _ _ mp a b -> goExpr (d + 1) b (goTy d a (goTy d mp st))
            EApp f x -> goExpr d x (goExpr d f st)
            ETLam _ k b -> goExpr (d + 1) b (goKind d k st)
            ETApp f t -> goTy d t (goExpr d f st)
            ECoLam t1 t2 b -> goExpr (d + 1) b (goTy d t2 (goTy d t1 st))
            ECoLamR t1 t2 b -> goExpr (d + 1) b (goTy d t2 (goTy d t1 st))
            EPack s w x -> goExpr d x (goTy d w (goTy d s st))
            EUnpack q s p r b -> goExpr (d + 2) b (goTy d r (goExpr d p (goTy d s (goTy d q st))))
            EObservedCase s orig cur r arms -> goList goExpr (d + 2) arms (goTy d r (goExpr d cur (goExpr d orig (goTy d s st))))
            EObservedField s cur term -> goExpr d term (goExpr d cur (goTy d s st))
            EPrivateField s orig cur -> goExpr d cur (goExpr d orig (goTy d s st))
            EUnpackNested s pkg r arms -> goList goExpr (d + 2) arms (goTy d r (goExpr d pkg (goTy d s st)))
            EUnpackCase s pkg r arms -> goList goExpr (d + 1) arms (goTy d r (goExpr d pkg (goTy d s st)))
            EUnpackPack q s w payload b -> goExpr (d + 2) b (goExpr d payload (goTy d w (goTy d s (goTy d q st))))
            ECoApp f c1 -> goCo d c1 (goExpr d f st)
            ECoAppR f r1 -> goRCo d r1 (goExpr d f st)
            ECast x c1 -> goCo d c1 (goExpr d x st)
            ECastR x r1 -> goRCo d r1 (goExpr d x st)
            ESubMult x sc -> goSubMultCo d sc (goExpr d x st)
            ESizeOrdLam p b -> goExpr (d + 1) b (goTy d p st)
            ESizeSubLam a b body -> goExpr (d + 1) body (goTy d b (goTy d a st))
            ESizeOrdApp f ev -> goSizeOrdEv d ev (goExpr d f st)
            ESizeSubApp f ev -> goSizeSubEv d ev (goExpr d f st)
            EDelay _ i fn x -> goExpr d x (goTy d fn (goTy d i st))
            EForce j ev x -> goExpr d x (goSizeOrdEv d ev (goTy d j st))
            ECoerceSize x ev -> goSizeSubEv d ev (goExpr d x st)
            ECon _ _ ts _ xs kos es -> goList goExpr d es (goList goRArg d kos (goList goTy d xs (goList goTy d ts st)))
            ESolo field -> goExpr d field st
            ECaseSolo producer arm -> goExpr d arm (goExpr d producer st)
            EIntAdd _ a b -> goExpr d b (goExpr d a st)
            ECaseLit x r _ arms def -> goExpr (d + 1) def (goList goExpr (d + 1) arms (goTy d r (goExpr d x st)))
            ECase q x r alts -> goList goExpr d alts (goTy d r (goExpr d x (goTy d q st)))
            ECaseMatch x r m u -> goExpr d u (goExpr d m (goTy d r (goExpr d x st)))
            ECaseR q i x c1 r alts -> goList goExpr d alts (goTy d r (goCo d c1 (goExpr d x (goTy d i (goTy d q st)))))
            ELet mp a x b -> goExpr (d + 1) b (goExpr d x (goTy d a (goTy d mp st)))
            EFix a b -> goExpr (d + 1) b (goTy d a st)
            ELit _ -> st
            ETy t -> goTy d t st
            EAbsurd r c1 -> goCo d c1 (goTy d r st)

-- | Render an assumption set in the standard diagnostic format.
formatAssumptions :: Set.Set Assumption -> String
formatAssumptions roots
    | Set.null roots = "none"
    | otherwise = intercalate ", " [n ++ "@" ++ show ix | (n, ix) <- Set.toAscList roots]

{- Note [Assumed rows whose types do not kind-check]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The translator fixes the de Bruijn layout of the rows before the kernel checks
them. So an assumed row, and a row that the kernel rejects, must still add an
entry to the kernel context. The kernel adds an assumed entry only if its
type kind-checks ('extendAssumedIn').

If the type does not kind-check, the row fails. Its entry gets the type
'placeholderTy', @forall (a :: Type). a -> a@, and 'ceIllKinded' records the
entry. The placeholder type is inhabited, so the entry adds no assumption
that the kernel cannot prove. A later row that mentions the entry fails, and
if its type mentions the entry, its own entry gets the placeholder type too.
'inferInCheckedEnv' rejects a term that mentions the entry. The other later
rows are checked as usual. Before, the context lost its well-formedness
derivation, and each later row failed with "preceding declaration failed
validation".
-}

{- | The type of an entry whose type does not kind-check. See Note [Assumed rows
whose types do not kind-check].
-}
placeholderTy :: Ty
placeholderTy = TAll ModeP unmatchableTy KType (TArr ModeP unmatchableTy TMultMany (TVar Zero) (TVar Zero))

{- | The names of the entries whose types do not kind-check and that are not
fresh by the given test. See Note [Assumed rows whose types do not
kind-check].
-}
illKindedIn :: CheckedEnv -> (Nat -> Bool) -> [String]
illKindedIn env fresh = [name | (level, name) <- ceIllKinded env, not (fresh (iterate Succ Zero !! (checkedEnvDepth env - 1 - level)))]

{- | Add an assumed entry of the given type. The flag is 'False' when the type
does not kind-check or mentions an entry whose type does not kind-check. Then
the entry has 'placeholderTy'. See Note [Assumed rows whose types do not
kind-check].
-}
assumeEntry :: CheckedEnv -> String -> Ty -> Either String (CheckedEnv, Bool)
assumeEntry env name ty = case ceScope env of
    EnvScope (Is n) sig g ws cr mwg -> case (I.elaborateTy n n ty, I.elaborateTy n n placeholderTy) of
        (Just (I.ImageTy (Is t) Refl), Just (I.ImageTy (Is p) Refl)) -> case mwg of
            Nothing -> Right (env{ceScope = EnvScope (Is (Succ n)) sig (IC.Extend (IC.TermVar t) g) ws cr Nothing}, True)
            Just wg -> case (if null (illKindedIn env (`freshFlagTy` ty)) then extendAssumedIn sig cr g wg t else Nothing) of
                Just rt -> Right (env{ceScope = EnvScope (Is (Succ n)) sig (IC.Extend (IC.TermVar t) g) ws cr (Just (ExtendCtx (TermEntry rt) wg))}, True)
                Nothing ->
                    Right
                        ( env
                            { ceScope = EnvScope (Is (Succ n)) sig (IC.Extend (IC.TermVar p) g) ws cr (extendAssumedIn sig cr g wg p >>= \rp -> Just (ExtendCtx (TermEntry rp) wg))
                            , ceIllKinded = (natToInt n, name) : ceIllKinded env
                            }
                        , False
                        )
        _ -> Left (name ++ ": declaration refers outside its Core context")

{- | Extend a 'CheckedEnv' with an assumed declaration whose body is outside the
subset. The row fails if its type does not kind-check. See Note [Assumed rows
whose types do not kind-check].
-}
extendAssumedInEnv :: CheckedEnv -> String -> Ty -> String -> CheckOutcome
extendAssumedInEnv env name ty reason = case assumeEntry env name ty of
    Left err -> CheckScopeError err
    Right (env1, kinded) ->
        let assump' =
                fmap
                    ( \(hasAny, past) ->
                        let roots = if hasAny then localAssumptions ty Nothing past else Set.empty
                         in (True, Set.insert (name, 1 + checkedEnvDepth env) roots : past)
                    )
                    (ceAssumptions env)
            msg = case illKindedIn env (`freshFlagTy` ty) of
                bad : _ -> name ++ ": the type uses " ++ bad ++ ", whose type does not kind-check"
                [] -> name ++ ": the type does not kind-check"
            entry = CheckedEntry name OhsAssumed ty Nothing (if kinded then reason else msg)
            env' =
                env1
                    { ceAssumptions = assump'
                    , ceCloseChain = if ceKeepBodies env then fmap (CloseUnavailable :) (ceCloseChain env) else Nothing
                    , ceCloseHasMissing = True
                    , ceEntriesRev = entry : ceEntriesRev env
                    }
         in if kinded then CheckPassed env' (assump' >>= listToMaybe . snd) Nothing else CheckFailed env' msg

{- Note [Rejected transparent rows]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A transparent row takes two context entries: the retained value and the
equation above it (see Note [Transparent source-table rows] in
"DHCore.DepImport"). The translator fixes this layout before the kernel checks
the row. So the de Bruijn indices of each later row count two entries.

When the kernel rejects a transparent row, or when a mutation pass only
assumes it, the environment must still add two entries. The first entry is
the assumed value, as for an assumed row. The second entry is an assumed term
of the same type in place of the equation ('extendEquationPlaceholder'). It is
not an equation. Thus a later row that uses the equation as a coercion fails,
because it depends on the rejected body. Both entries are recorded as local
assumptions, and the module has one 'CheckedEntry' for the row.
-}

{- | Extend a 'CheckedEnv' with an assumed row. A transparent row takes two
entries. See Note [Rejected transparent rows].
-}
extendAssumedRowInEnv :: CheckedEnv -> String -> OhsStatus -> Ty -> String -> CheckOutcome
extendAssumedRowInEnv env name status ty reason = case (extendAssumedInEnv env name ty reason, status) of
    (CheckPassed env' roots val, OhsTransparent) -> either CheckScopeError (\env'' -> CheckPassed env'' roots val) (extendEquationPlaceholder env' name ty)
    (CheckFailed env' msg, OhsTransparent) -> either CheckScopeError (`CheckFailed` msg) (extendEquationPlaceholder env' name ty)
    (outcome, _) -> outcome

{- | Add the assumed entry that stands in for the equation of a transparent row
whose value is the most recent entry. See Note [Rejected transparent rows].
-}
extendEquationPlaceholder :: CheckedEnv -> String -> Ty -> Either String CheckedEnv
extendEquationPlaceholder env name ty = do
    (env', _) <- assumeEntry env name (shiftTy Zero ty)
    Right
        env'
            { ceAssumptions =
                fmap
                    ( \(_, past) ->
                        let prev = maybe Set.empty id (listToMaybe past)
                         in (True, Set.insert (name, 1 + checkedEnvDepth env) prev : past)
                    )
                    (ceAssumptions env)
            , ceCloseChain = if ceKeepBodies env then fmap (CloseUnavailable :) (ceCloseChain env) else Nothing
            , ceCloseHasMissing = True
            }

-- | Check a binding (opaque or transparent) against its expected type and extend 'CheckedEnv'.
checkAndExtendEnv :: CheckedEnv -> String -> OhsStatus -> Ty -> Expr -> CheckOutcome
checkAndExtendEnv env name status ty expr = case ceScope env of
    EnvScope (Is n) sig g ws cr mwg -> case I.elaborateTy n n ty of
        Nothing -> CheckScopeError (name ++ ": declaration refers outside its Core context")
        Just (I.ImageTy (Is t) Refl) ->
            let failExtend msg = case assumeEntry env name ty of
                    Left err -> CheckScopeError err
                    Right (env1, _) ->
                        let assump' =
                                fmap
                                    ( \(hasAny, past) ->
                                        let roots = if hasAny then localAssumptions ty Nothing past else Set.empty
                                         in (True, Set.insert (name, 1 + natToInt n) roots : past)
                                    )
                                    (ceAssumptions env)
                            entry = CheckedEntry name OhsAssumed ty Nothing msg
                            env' =
                                env1
                                    { ceAssumptions = assump'
                                    , ceCloseChain = if ceKeepBodies env then fmap (CloseUnavailable :) (ceCloseChain env) else Nothing
                                    , ceCloseHasMissing = True
                                    , ceEntriesRev = entry : ceEntriesRev env
                                    }
                         in -- See Note [Rejected transparent rows].
                            case status of
                                OhsTransparent -> either CheckScopeError (`CheckFailed` msg) (extendEquationPlaceholder env' name ty)
                                _ -> CheckFailed env' msg
             in -- See Note [Assumed rows whose types do not kind-check].
                case (mwg, illKindedIn env (\x -> freshFlagTy x ty && freshFlagE x expr)) of
                    (Nothing, _) -> failExtend (name ++ ": preceding declaration failed validation")
                    (Just _, bad : _) -> failExtend (name ++ ": uses " ++ bad ++ ", whose type does not kind-check")
                    (Just wg, []) -> case I.elaborateE n n expr of
                        Nothing -> failExtend (name ++ ": the kernel rejects the translation")
                        Just (I.ImageE (Is term) Refl) ->
                            let onFail = case synthInContext sig cr g wg term of
                                    Just (InferredIn (Is actual) d)
                                        | derivSize d > 0 && I.forgetTy actual /= ty ->
                                            failExtend (name ++ ": kernel type " ++ prettyTy (I.forgetTy actual) ++ ", GHC type " ++ prettyTy ty)
                                    _ -> failExtend (name ++ ": the kernel rejects the translation")
                             in case status of
                                    OhsTransparent -> case extendTransparentIn sig cr g wg t term of
                                        Just (TransparentExt (Is g2) _ wg2 rt de)
                                            | runtimeTypeSize rt > 0 && derivSize de > 0 ->
                                                let evalRes = evalInCheckedEnv env ty expr
                                                    scope' = EnvScope (Is (Succ (Succ n))) sig g2 ws cr (Just wg2)
                                                    (reported, assump') = case ceAssumptions env of
                                                        Nothing -> (Nothing, Nothing)
                                                        Just (hasAny, past) ->
                                                            let !roots = if hasAny then localAssumptions ty (Just expr) past else Set.empty
                                                             in (Just roots, Just (hasAny, roots : roots : past))
                                                    chain' = if ceKeepBodies env then fmap (CloseTransparent ty expr :) (ceCloseChain env) else Nothing
                                                    storedBody = if ceKeepBodies env then Just expr else Nothing
                                                    entry = CheckedEntry name OhsTransparent ty storedBody ""
                                                    env' =
                                                        env
                                                            { ceScope = scope'
                                                            , ceAssumptions = assump'
                                                            , ceCloseChain = chain'
                                                            , ceEntriesRev = entry : ceEntriesRev env
                                                            }
                                                 in CheckPassed env' reported evalRes
                                        _ -> onFail
                                    _ -> case extendCheckedIn sig cr g wg t term of
                                        Just (CheckedExt wg' rt de)
                                            | runtimeTypeSize rt > 0 && derivSize de > 0 ->
                                                let evalRes = evalInCheckedEnv env ty expr
                                                    scope' = EnvScope (Is (Succ n)) sig (IC.Extend (IC.TermVar t) g) ws cr (Just wg')
                                                    (reported, assump') = case ceAssumptions env of
                                                        Nothing -> (Nothing, Nothing)
                                                        Just (hasAny, past) ->
                                                            let !roots = if hasAny then localAssumptions ty (Just expr) past else Set.empty
                                                             in (Just roots, Just (hasAny, roots : past))
                                                    chain' = if ceKeepBodies env then fmap (CloseOpaque ty expr :) (ceCloseChain env) else Nothing
                                                    storedBody = if ceKeepBodies env then Just expr else Nothing
                                                    entry = CheckedEntry name OhsVerified ty storedBody ""
                                                    env' =
                                                        env
                                                            { ceScope = scope'
                                                            , ceAssumptions = assump'
                                                            , ceCloseChain = chain'
                                                            , ceEntriesRev = entry : ceEntriesRev env
                                                            }
                                                 in CheckPassed env' reported evalRes
                                        _ -> onFail
