{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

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
    evalInCheckedEnv,
    checkAndExtendEnv,
    extendAssumedInEnv,
    extendAssumedRowInEnv,
    localAssumptions,
    formatAssumptions,
    toCheckedOhs,
) where

import DHCore.Dep.Check (CheckRoles, InferredIn (..), checkedRolesOf, synthIn, synthInContext, wfSig)
import DHCore.Dep.Env (CheckedExt (..), TransparentExt (..), extendAssumedIn, extendCheckedIn, extendTransparentIn)
import DHCore.Dep.Force (derivSize, runtimeTypeSize, wfSigSize)
import DHCore.Dep.Fresh (freshFlagE, freshFlagTy)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as IC
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Run (FiniteResult (..), evalFinite)
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Syntax (
    Co (..),
    ConSpine (..),
    Expr (..),
    RetVis (..),
    Ty (..),
    reflect,
    shiftTy,
    tConSpine,
 )
import DHCore.Dep.Typing (WfSig)
import DHCoreHost.Mutate (prettyTy)
import DHCoreHost.OHS (OhsBinding (..), OhsImport, OhsModule (..), OhsStatus (..), ohsFormatVersion)
import Data.List (intercalate)
import Data.Maybe (listToMaybe)
import Data.Nat.Dependent (Nat (..), natToInt)
import qualified Data.Set as Set
import Data.Type.Equality ((:~:) (Refl))
import Data.Word (Word8)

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
    , ceAssumptions :: !(Maybe [Set.Set Assumption])
    , ceCloseChain :: !(Maybe [CloseStep])
    , ceEntriesRev :: ![CheckedEntry]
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
                            , ceAssumptions = if trackAssumptions then Just [] else Nothing
                            , ceCloseChain = Just []
                            , ceEntriesRev = []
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
        Just wg -> case I.elaborateE n n e of
            Just (I.ImageE (Is term) Refl) -> case synthInContext sig cr g wg term of
                Just (InferredIn (Is a) d) | derivSize d > 0 -> Just (I.forgetTy a)
                _ -> Nothing
            Nothing -> Nothing

-- | Evaluate a closed datatype expression by closing it over the stored bodies in 'CheckedEnv'.
evalInCheckedEnv :: CheckedEnv -> Ty -> Expr -> Maybe String
evalInCheckedEnv env ty e
    | not (ceEvalEnabled env) || not (isDataResult ty) = Nothing
    | Just steps <- ceCloseChain env = Just (evalClosed steps)
    | otherwise = Nothing
  where
    isDataResult TMatchability = True
    isDataResult t = case tConSpine t of
        IsConSpine _ _ -> True
        _ -> False
    fuel = iterate Succ Zero !! 10000
    wrapStep body (CloseOpaque a ex) = ELet a ex body
    wrapStep body (CloseTransparent a ex) =
        ECoApp (EApp (ELamR Specified a (ECoLam (TVar Zero) (shiftTy Zero (reflect ex)) body)) ex) (CoRefl (reflect ex))
    evalClosed steps =
        let closed = foldl wrapStep e steps
         in case ceScope env of
                EnvScope _ sig _ ws cr _ -> case I.elaborateE Zero Zero closed of
                    Just (I.ImageE (Is term) Refl) -> case synthIn sig cr IC.Empty term of
                        Just (InferredIn (Is a) d) ->
                            derivSize d `seq` case evalFinite sig ws fuel term a d of
                                FiniteLimit _ _ _ -> "out of fuel"
                                FiniteValue (Is v) _ _ dv -> derivSize dv `seq` show (I.forgetE v)
                        Nothing -> "not evaluated: the kernel rejects the closed expression"
                    Nothing -> "not evaluated: the kernel rejects the closed expression"

-- | Find previously assumed local bindings mentioned in a type or expression.
localAssumptions :: Ty -> Maybe Expr -> [Set.Set Assumption] -> Set.Set Assumption
localAssumptions ty body = walk Zero
  where
    walk _ [] = Set.empty
    walk index (roots : rest)
        | Set.null roots || (freshFlagTy index ty && maybe True (freshFlagE index) body) = later
        | otherwise = Set.union roots later
      where
        later = walk (Succ index) rest

-- | Render an assumption set in the standard diagnostic format.
formatAssumptions :: Set.Set Assumption -> String
formatAssumptions roots
    | Set.null roots = "none"
    | otherwise = intercalate ", " [n ++ "@" ++ show ix | (n, ix) <- Set.toAscList roots]

-- | Extend a 'CheckedEnv' with an assumed declaration whose body is outside the subset.
extendAssumedInEnv :: CheckedEnv -> String -> Ty -> String -> Either String (CheckedEnv, Maybe (Set.Set Assumption))
extendAssumedInEnv env name ty reason = case ceScope env of
    EnvScope (Is n) sig g ws cr mwg -> case I.elaborateTy n n ty of
        Nothing -> Left (name ++ ": declaration refers outside its Core context")
        Just (I.ImageTy (Is t) Refl) ->
            let mwg' = mwg >>= \wg -> extendAssumedIn sig cr g wg t >>= \rt -> Just (ExtendCtx (TermEntry rt) wg)
                scope' = EnvScope (Is (Succ n)) sig (IC.Extend (IC.TermVar t) g) ws cr mwg'
                assump' = fmap (\past -> Set.insert (name, 1 + natToInt n) (localAssumptions ty Nothing past) : past) (ceAssumptions env)
                entry = CheckedEntry name OhsAssumed ty Nothing reason
                env' =
                    env
                        { ceScope = scope'
                        , ceAssumptions = assump'
                        , ceCloseChain = Nothing
                        , ceEntriesRev = entry : ceEntriesRev env
                        }
             in Right (env', assump' >>= listToMaybe)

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
extendAssumedRowInEnv :: CheckedEnv -> String -> OhsStatus -> Ty -> String -> Either String (CheckedEnv, Maybe (Set.Set Assumption))
extendAssumedRowInEnv env name status ty reason = do
    (env', roots) <- extendAssumedInEnv env name ty reason
    case status of
        OhsTransparent -> (\env'' -> (env'', roots)) <$> extendEquationPlaceholder env' name ty
        _ -> Right (env', roots)

{- | Add the assumed entry that stands in for the equation of a transparent row
whose value is the most recent entry. See Note [Rejected transparent rows].
-}
extendEquationPlaceholder :: CheckedEnv -> String -> Ty -> Either String CheckedEnv
extendEquationPlaceholder env name ty = case ceScope env of
    EnvScope (Is n) sig g ws cr mwg -> case I.elaborateTy n n (shiftTy Zero ty) of
        Nothing -> Left (name ++ ": declaration refers outside its Core context")
        Just (I.ImageTy (Is t) Refl) ->
            let mwg' = mwg >>= \wg -> extendAssumedIn sig cr g wg t >>= \rt -> Just (ExtendCtx (TermEntry rt) wg)
             in Right
                    env
                        { ceScope = EnvScope (Is (Succ n)) sig (IC.Extend (IC.TermVar t) g) ws cr mwg'
                        , ceAssumptions = fmap (Set.singleton (name, 1 + natToInt n) :) (ceAssumptions env)
                        , ceCloseChain = Nothing
                        }

-- | Check a binding (opaque or transparent) against its expected type and extend 'CheckedEnv'.
checkAndExtendEnv :: CheckedEnv -> String -> OhsStatus -> Ty -> Expr -> CheckOutcome
checkAndExtendEnv env name status ty expr = case ceScope env of
    EnvScope (Is n) sig g ws cr mwg -> case I.elaborateTy n n ty of
        Nothing -> CheckScopeError (name ++ ": declaration refers outside its Core context")
        Just (I.ImageTy (Is t) Refl) ->
            let failExtend msg =
                    let mwg' = mwg >>= \wg -> extendAssumedIn sig cr g wg t >>= \rt -> Just (ExtendCtx (TermEntry rt) wg)
                        scope' = EnvScope (Is (Succ n)) sig (IC.Extend (IC.TermVar t) g) ws cr mwg'
                        assump' = fmap (\past -> Set.insert (name, 1 + natToInt n) (localAssumptions ty Nothing past) : past) (ceAssumptions env)
                        entry = CheckedEntry name OhsAssumed ty Nothing msg
                        env' =
                            env
                                { ceScope = scope'
                                , ceAssumptions = assump'
                                , ceCloseChain = Nothing
                                , ceEntriesRev = entry : ceEntriesRev env
                                }
                     in -- See Note [Rejected transparent rows].
                        case status of
                            OhsTransparent -> either CheckScopeError (`CheckFailed` msg) (extendEquationPlaceholder env' name ty)
                            _ -> CheckFailed env' msg
             in case mwg of
                    Nothing -> failExtend (name ++ ": preceding declaration failed validation")
                    Just wg -> case I.elaborateE n n expr of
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
                                                    assump' = fmap (\past -> let roots = localAssumptions ty (Just expr) past in Set.empty : roots : past) (ceAssumptions env)
                                                    reported = fmap (\past -> localAssumptions ty (Just expr) past) (ceAssumptions env)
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
                                                    reported = fmap (\past -> localAssumptions ty (Just expr) past) (ceAssumptions env)
                                                    assump' = fmap (\past -> localAssumptions ty (Just expr) past : past) (ceAssumptions env)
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

-- | Assemble a kernel-checked 'OhsModule' from a validated 'CheckedEnv' and ordered bindings.
toCheckedOhs :: CheckedEnv -> String -> Word8 -> String -> [OhsImport] -> [OhsBinding] -> OhsModule
toCheckedOhs env modName optLvl safeMode imports binds =
    OhsModule
        { ohsVersion = ohsFormatVersion
        , ohsModuleName = modName
        , ohsOptLevel = optLvl
        , ohsSafeMode = safeMode
        , ohsImports = imports
        , ohsSig = ceSigRaw env
        , ohsBindings = binds
        , ohsKernelChecked = True
        }
