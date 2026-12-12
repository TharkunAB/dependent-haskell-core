{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Decode ordinary family equations from the compiler's declaration environment.
module DHCore.DepImport.Family (
    FamilyEnv,
    emptyFamilyEnv,
    ordinaryRuleTyCon,
    getFamilyEnv,
    FamilyDecl (..),
    FamilyFlavour (..),
    FamilyUse (..),
    lookupFamily,
    specializedBranches,
    closedCoveringBranch,
    constraintNormalizationApplication,
    constraintNormalizationUse,
    decodeFamily,
    checkArgumentKinds,
    monomorphicDatatype,
    promotedResultFamily,
    appliedPromotedResultFamily,
    promotedFamilyUse,
    appliedPromotedFamilyUse,
    LambdaFamily (..),
    isLambdaFamily,
    lambdaBranches,
    lambdaFamily,
    retainedSigmaHead,
    retainedSigmaCon,
    scopedSumHead,
    scopedSumOwner,
    scopedSumBranch,
) where

import Control.Monad (guard, unless, zipWithM_)
import Data.Function (on)
import Data.List (findIndex, isPrefixOf, nub, sortBy, tails)
import qualified Data.Map.Strict as Map
import Data.Maybe (catMaybes, isJust, isNothing)
import qualified Data.Set as Set
import GHC.Builtin.WiredIn.Types (liftedTypeKind)
import GHC.Core.Coercion (coercionLKind, coercionRole, isReflCo)
import GHC.Core.Coercion.Axiom
import GHC.Core.DataCon (DataCon, dataConExTyCoVars, dataConFullSig, dataConName, dataConOrigArgTys, dataConRepArgBinders, dataConRepArity, dataConTeleBndrs, dataConTyCon, dataConUnivTyVars, isLazyDataConRep, isVanillaDataCon)
import GHC.Core.FamInstEnv (famInstAxiom, famInstEnvElts)
import GHC.Core.TyCo.Compare (eqType, eqTypes)
import GHC.Core.TyCo.FVs (tyCoVarsOfType)
import GHC.Core.TyCo.Rep (Coercion, Type (TermVarTy), scaledMult, scaledThing)
import qualified GHC.Core.TyCo.Subst as Subst
import GHC.Core.TyCon (FamTyConFlav (..), TyCon, famTyConFlav_maybe, isAlgTyCon, isCoinductiveTyCon, isNewTyCon, isPrimTyCon, isPromotedDataCon, isPromotedDataCon_maybe, tyConArity, tyConDataCons, tyConKind, tyConName, tyConResKind, tyConRoles, tyConTyVars)
import GHC.Core.Type (coreFullView, getTyVar_maybe, isConstraintKind, isLiftedTypeKind, isManyTy, isOneTy, mkAppTy, mkTyConApp, mkTyVarTy, splitAppTys, splitTyConApp_maybe, tcIsLiftedTypeKind, typeKind)
import GHC.Data.FastString (fsLit)
import GHC.Driver.Env (HscEnv, hscEPS, hsc_HPT, hsc_units)
import GHC.Types.Id (sourceTableId_maybe)
import GHC.Types.Name (Name, getOccString, nameModule_maybe, stableNameCmp)
import GHC.Types.TypeEnv (TypeEnv, typeEnvCoAxioms, typeEnvIds, typeEnvTyCons)
import GHC.Types.Var (TyVar, isId, tyVarKind, varType)
import GHC.Types.Var.Set (isEmptyVarSet, minusVarSet, mkVarSet, sizeVarSet)
import GHC.Unit.External (eps_PTE, eps_fam_inst_env)
import GHC.Unit.Home.ModInfo (hm_details)
import GHC.Unit.Home.PackageTable (concatHpt)
import GHC.Unit.Info (PackageName (PackageName))
import GHC.Unit.Module (GenUnit (RealUnit), Module, mkModule, mkModuleName, moduleName, moduleNameString)
import GHC.Unit.Module.ModDetails (md_fam_insts, md_types)
import GHC.Unit.State (lookupPackageName)
import GHC.Unit.Types (Definite (Definite))

-- | Canonical family declarations and source-table exceptions in the loaded modules.
data FamilyEnv
    = FamilyEnv
        (Map.Map Name TyCon)
        (Map.Map Name (Map.Map Name (CoAxiom Branched)))
        (Set.Set Name)
        (Maybe Module)

-- | Direct Core callers must supply the declaration environment to use a family axiom.
emptyFamilyEnv :: FamilyEnv
emptyFamilyEnv = FamilyEnv Map.empty Map.empty Set.empty Nothing

ordinaryRuleTyCon :: CoAxiomRule -> Maybe TyCon
ordinaryRuleTyCon (UnbranchedAxiom ax) = Just (coAxiomTyCon ax)
ordinaryRuleTyCon (BranchedAxiom ax _) = Just (coAxiomTyCon ax)
ordinaryRuleTyCon _ = Nothing

-- | Collect the target, home and external declarations in the same compiler session.
getFamilyEnv :: HscEnv -> TypeEnv -> IO FamilyEnv
getFamilyEnv hsc current = do
    homes <- concatHpt (pure . hm_details) (hsc_HPT hsc)
    eps <- hscEPS hsc
    let envs = current : eps_PTE eps : map md_types homes
        insts = concatMap md_fam_insts homes ++ famInstEnvElts (eps_fam_inst_env eps)
        tycons = [(tyConName tc, tc) | env <- envs, tc <- typeEnvTyCons env]
        axioms = concatMap typeEnvCoAxioms envs ++ map (toBranchedAxiom . famInstAxiom) insts
        open =
            Map.fromListWith
                Map.union
                [ (tyConName tc, Map.singleton (coAxiomName ax) ax)
                | ax <- axioms
                , let tc = coAxiomTyCon ax
                , Just OpenTypeFamilyTyCon <- [famTyConFlav_maybe tc]
                ]
        source = Set.fromList [tyConName tc | env <- envs, v <- typeEnvIds env, Just tc <- [sourceTableId_maybe v]]
        sigmaModule = do
            uid <- lookupPackageName (hsc_units hsc) (PackageName (fsLit "ghc-experimental"))
            pure (mkModule (RealUnit (Definite uid)) (mkModuleName "GHC.Sigma"))
    pure (FamilyEnv (Map.fromList tycons) open source sigmaModule)

-- | Open equations are disjoint. Closed equations retain their source order.
data FamilyFlavour = OpenFamily | ClosedFamily deriving (Eq, Show)

-- | All equations for a saturated family. Each list entry has its authentic axiom name.
data FamilyDecl = FamilyDecl
    { familyTyCon :: TyCon
    , familyFlavour :: FamilyFlavour
    , familyBranches :: [(Name, CoAxBranch)]
    }

-- | A reflexive substitution for one checked branch in a compiler family declaration.
data FamilyUse = FamilyUse
    { useDecl :: FamilyDecl
    , useBranch :: Int
    , useAxiom :: Name
    , useArguments :: [Type]
    , useLhs :: [Type]
    , useRhs :: Type
    }

-- | Source-table functions have an existing translation through kernel reduction.
lookupFamily :: FamilyEnv -> TyCon -> Either String FamilyDecl
lookupFamily (FamilyEnv types open source _) claimed = do
    let name = tyConName claimed
    unless (Set.notMember name source) (Left "source-table family")
    tc <- maybe (Left "family declaration absent from the compiler environment") Right (Map.lookup name types)
    case famTyConFlav_maybe tc of
        Just OpenTypeFamilyTyCon -> do
            let axs = sortBy (stableNameCmp `on` coAxiomName) (Map.elems (Map.findWithDefault Map.empty name open))
            bs <- traverse openBranch axs
            pure (FamilyDecl tc OpenFamily bs)
        Just (ClosedTypeFamilyTyCon (CTF mb)) ->
            case mb of
                Nothing -> pure (FamilyDecl tc ClosedFamily [])
                Just ax -> do
                    unless (coAxiomRole ax == Nominal) (Left "ordinary closed family with a non-nominal axiom")
                    pure (FamilyDecl tc ClosedFamily [(coAxiomName ax, b) | b <- fromBranches (coAxiomBranches ax)])
        _ -> Left "outside ordinary open and closed type families"
  where
    openBranch ax = case fromBranches (coAxiomBranches ax) of
        [b] | coAxiomRole ax == Nominal -> Right (coAxiomName ax, b)
        _ -> Left "ordinary open family without a nominal single-branch axiom"

-- | Certify a mismatch at a generative nominal constructor position.
rigidMismatch :: Type -> Type -> Bool
rigidMismatch = rigidMismatchBy (\tc -> isAlgTyCon tc || isPromotedDataCon tc)

-- | Rigid nominal constructors are injective in each argument.
rigidMismatchBy :: (TyCon -> Bool) -> Type -> Type -> Bool
rigidMismatchBy rigid l r = case (headArgs l, headArgs r) of
    (Just (a, as), Just (b, bs)) -> a /= b || or (zipWith (rigidMismatchBy rigid) as bs)
    _ -> False
  where
    headArgs t = do
        h@(tc, _) <- splitTyConApp_maybe (coreFullView t)
        if rigid tc then Just h else Nothing

{- Note [Open family kind specialization]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A closed mask fixes the object kind of the kernel family. Keep the
original registry index beside each retained branch. Only a mismatch
between rigid nominal constructors can exclude an open equation.
A type variable or a family application supplies no mismatch.
-}
specializedBranches :: [Maybe Type] -> FamilyDecl -> [(Int, (Name, CoAxBranch))]
specializedBranches mask decl =
    [ entry
    | entry@(_, (_, b)) <- zip [0 ..] (familyBranches decl)
    , familyFlavour decl == ClosedFamily || not (omits (coAxBranchLHS b))
    ]
  where
    omits lhs = length lhs == length mask && or (zipWith apart mask lhs)
    apart (Just k) pat = isEmptyVarSet (tyCoVarsOfType k) && rigidMismatchBy rigid k pat
    apart Nothing _ = False
    rigid tc = isAlgTyCon tc || isPromotedDataCon tc || isPrimTyCon tc

{- | A total fallback that covers the other equation of a closed family.
The declared telescope and both native equations must have the ordinary
first-order Type shape. Compare the instantiated results in the first
branch's scope before translating either equation.
-}
closedCoveringBranch :: FamilyDecl -> Maybe CoAxBranch
closedCoveringBranch (FamilyDecl tc ClosedFamily [(_, first), (_, fallback)]) = do
    let inputs = tyConTyVars tc
        captures = coAxBranchTyVars fallback
        patterns = coAxBranchLHS first
        inScope = coAxBranchTyVars first
    guard (not (null inputs) && all ((`eqType` liftedTypeKind) . tyVarKind) inputs)
    guard (tyConResKind tc `eqType` liftedTypeKind)
    guard (all ((`eqType` liftedTypeKind) . tyVarKind) (inScope ++ captures))
    columns <- traverse getTyVar_maybe (coAxBranchLHS fallback)
    guard (length columns == length captures && Set.fromList columns == Set.fromList captures)
    guard (all (constructorType inScope) (coAxBranchRHS first : patterns))
    guard (constructorType captures (coAxBranchRHS fallback))
    intoFirst <- traverse (\v -> lookup v (zip columns patterns)) captures
    (lhs, rhs) <- either (const Nothing) Just (instantiate tc first (map mkTyVarTy inScope))
    (covered, result) <- either (const Nothing) Just (instantiate tc fallback intoFirst)
    guard (eqTypes lhs covered && eqType rhs result)
    pure fallback
  where
    constructorType vars t
        | Just v <- getTyVar_maybe (coreFullView t) = v `elem` vars
        | Just (headTc, args) <- splitTyConApp_maybe (coreFullView t) =
            isAlgTyCon headTc && length args == tyConArity headTc && all (constructorType vars) args
        | otherwise = False
closedCoveringBranch _ = Nothing

-- | Decode a branch without using the axiom application's cached incompatibility list.
decodeFamily :: FamilyEnv -> CoAxiomRule -> [Coercion] -> Either String FamilyUse
decodeFamily env rule args = do
    (claimed, flavour, rawIndex, name, raw) <- case rule of
        UnbranchedAxiom ax -> pure (coAxiomTyCon ax, OpenFamily, 0, coAxiomName ax, coAxiomSingleBranch ax)
        BranchedAxiom ax i -> do
            unless (i >= 0 && i < numBranches (coAxiomBranches ax)) (Left "family branch index out of range")
            pure (coAxiomTyCon ax, ClosedFamily, i, coAxiomName ax, coAxiomNthBranch ax i)
        _ -> Left "not an ordinary user family axiom"
    decl <- lookupFamily env claimed
    unless (familyFlavour decl == flavour && coAxiomRuleRole rule == Nominal) (Left "family axiom role or flavour mismatch")
    let branches = familyBranches decl
    index <- case flavour of
        OpenFamily -> maybe (Left "open axiom absent from its family declaration") Right (findIndex ((== name) . fst) branches)
        ClosedFamily -> pure rawIndex
    b <- case drop index branches of
        (actual, b) : _ | actual == name -> pure b
        _ -> Left "family axiom does not identify a declared branch"
    let ts = map coercionLKind args
    unless (all (\c -> coercionRole c == Nominal && isReflCo c) args) (Left "family instantiation needs reflexive nominal arguments")
    (lhs, rhs) <- instantiate (familyTyCon decl) b ts
    (rawLhs, rawRhs) <- instantiate (familyTyCon decl) raw ts
    unless (eqTypes lhs rawLhs && eqType rhs rawRhs) (Left "family endpoints disagree with the registered declaration")
    let apart a z = or (zipWith rigidMismatch a z)
    case flavour of
        OpenFamily -> checkOpenApartness branches
        ClosedFamily ->
            unless
                (all (apart lhs . coAxBranchLHS . snd) (take index branches) || isJust (closedCoveringBranch decl))
                (Left "earlier closed family branch has no rigid mismatch")
    pure (FamilyUse decl index name ts lhs rhs)

-- | Check apartness of the loaded ordinary open equations.
checkOpenApartness :: [(Name, CoAxBranch)] -> Either String ()
checkOpenApartness branches =
    unless
        (and [or (zipWith rigidMismatch (coAxBranchLHS x) (coAxBranchLHS y)) | x : rest <- tails (map snd branches), y <- rest])
        (Left "open family equations have no rigid mismatch")

-- | Check the native domain of the constraint normalization.
constraintNormalizationApplication :: TyCon -> [Type] -> Bool
constraintNormalizationApplication tc args
    | Just OpenTypeFamilyTyCon <- famTyConFlav_maybe tc
    , tyConArity tc == 3
    , [classifier, headTy, obj] <- args
    , tcIsLiftedTypeKind classifier
    , Just (carrier, []) <- splitTyConApp_maybe (coreFullView headTy)
    , isAlgTyCon carrier && not (isNewTyCon carrier || isCoinductiveTyCon carrier)
    , closedFirstOrderDatatype obj || liftedTypeVariable obj =
        isConstraintKind (typeKind (mkTyConApp tc args))
    | otherwise = False
  where
    liftedTypeVariable obj = case getTyVar_maybe (coreFullView obj) of
        Just v -> tcIsLiftedTypeKind (tyVarKind v)
        Nothing -> False

-- | Require a saturated lifted datatype with first-order arguments.
closedFirstOrderDatatype :: Type -> Bool
closedFirstOrderDatatype t
    | Just (h, fields) <- splitTyConApp_maybe (coreFullView t)
    , isAlgTyCon h
    , length fields == tyConArity h
    , tcIsLiftedTypeKind (typeKind t) =
        all closedFirstOrderDatatype fields
    | otherwise = False

{- | Select one live nominal equation at an eligible constraint application.
The candidate fixes the native classifier and carrier. Its one parameter
is absent from the dictionary result. Check all competing branches.
-}
constraintNormalizationUse :: FamilyEnv -> TyCon -> [Type] -> Either String FamilyUse
constraintNormalizationUse env tc args = do
    decl <- lookupFamily env tc
    let live = familyTyCon decl
    unless
        ( familyFlavour decl == OpenFamily
            && eqType (tyConKind live) (tyConKind tc)
            && constraintNormalizationApplication live args
        )
        (Left "outside constraint normalization")
    checkArgumentKinds (tyConTyVars live) args
    let branches = familyBranches decl
    checkOpenApartness branches
    case [(index, axiom, branch, captures) | (index, (axiom, branch)) <- zip [0 ..] branches, Just captures <- [match branch]] of
        [(index, axiom, branch, captures)] -> do
            (lhs, rhs) <- instantiate live branch captures
            unless
                ( eqTypes lhs args
                    && isConstraintKind (typeKind rhs)
                    && and [or (zipWith rigidMismatch lhs (coAxBranchLHS other)) | (i, (_, other)) <- zip [0 ..] branches, i /= index]
                )
                (Left "closed constraint equation has a mismatched endpoint or an applicable competitor")
            pure (FamilyUse decl index axiom captures lhs rhs)
        _ -> Left "no unique closed constraint equation in the live registry"
  where
    match branch = do
        [k, h, a] <- pure args
        [pKind, pHead, pObj] <- pure (coAxBranchLHS branch)
        [v] <- pure (coAxBranchTyVars branch)
        let rhs = coAxBranchRHS branch
        guard (eqType pKind k && eqType pHead h && getTyVar_maybe pObj == Just v)
        guard (isEmptyVarSet (tyCoVarsOfType rhs))
        (payload, rhsArgs) <- splitTyConApp_maybe (coreFullView rhs)
        guard (isAlgTyCon payload && length rhsArgs == tyConArity payload)
        guard (all closedFirstOrderDatatype rhsArgs)
        pure [a]

-- | Recognize the non-Type applications of an ordinary result-polymorphic open family.
promotedResultFamily :: TyCon -> [Type] -> Bool
promotedResultFamily tc args
    | Just OpenTypeFamilyTyCon <- famTyConFlav_maybe tc
    , Just _ <- getTyVar_maybe (tyConResKind tc) =
        length args == tyConArity tc && not (isLiftedTypeKind (typeKind (mkTyConApp tc args)))
    | otherwise = False

-- | Recognize the supported applied-carrier shape of an ordinary open family.
appliedPromotedResultFamily :: TyCon -> [Type] -> Bool
appliedPromotedResultFamily tc = isJust . appliedPromotedCarrier tc

{- | Identify the fixed carrier column and the exact carrier parameters.
The declared result must apply one telescope variable to distinct variables
from that telescope. The application supplies a closed algebraic head for it.
-}
appliedPromotedCarrier :: TyCon -> [Type] -> Maybe (Int, TyCon, [Type])
appliedPromotedCarrier tc args = do
    guard (length args == tyConArity tc)
    Just OpenTypeFamilyTyCon <- pure (famTyConFlav_maybe tc)
    let binders = tyConTyVars tc
        (headTy, indices) = splitAppTys (tyConResKind tc)
    headVar <- getTyVar_maybe headTy
    indexVars <- traverse getTyVar_maybe indices
    guard (not (null indexVars) && length (nub (headVar : indexVars)) == 1 + length indexVars)
    headSlot <- findIndex (== headVar) binders
    let inputs = zip binders args
    headArg <- lookup headVar inputs
    indexArgs <- traverse (`lookup` inputs) indexVars
    (parent, []) <- splitTyConApp_maybe (coreFullView headArg)
    guard (isAlgTyCon parent && not (isNewTyCon parent || isCoinductiveTyCon parent))
    guard (length indexArgs == tyConArity parent)
    let carrier = mkTyConApp parent indexArgs
    guard (tcIsLiftedTypeKind (typeKind carrier))
    guard (eqType carrier (typeKind (mkTyConApp tc args)))
    pure (headSlot, parent, indexArgs)

-- | Verify a saturated vanilla nullary constructor at the exact carrier indices.
nullaryAtCarrier :: TyCon -> [Type] -> Type -> Bool
nullaryAtCarrier parent params rhs
    | Just (p, args) <- splitTyConApp_maybe (coreFullView rhs)
    , Just dc <- isPromotedDataCon_maybe p =
        dataConTyCon dc == parent
            && isVanillaDataCon dc
            && null (dataConOrigArgTys dc)
            && length (dataConUnivTyVars dc) == length params
            && eqTypes args params
    | otherwise = False

{- | An exact lifted inductive datatype with no parameters.
See Note [Closed family kind classifiers] in "DHCore.DepImport".
-}
monomorphicDatatype :: Type -> Maybe TyCon
monomorphicDatatype t
    | Just (tc, []) <- splitTyConApp_maybe (coreFullView t)
    , null (tyConTyVars tc)
    , isAlgTyCon tc
    , not (isNewTyCon tc || isCoinductiveTyCon tc)
    , tcIsLiftedTypeKind (typeKind t) =
        Just tc
    | otherwise = Nothing

{- | Authenticate a saturated promoted-result open equation and record where
its branch variables occur in the application. See Note [Promoted open family
normalization] in "DHCore.DepImport".
-}
promotedFamilyUse :: FamilyEnv -> TyCon -> [Type] -> Either String (FamilyUse, CoAxBranch, [(TyVar, Int)])
promotedFamilyUse env tc args = do
    let app = mkTyConApp tc args
        carrier = typeKind app
    unless (promotedResultFamily tc args && isJust (monomorphicDatatype carrier)) $
        Left "fixed family requires a closed monomorphic result carrier"
    decl <- lookupFamily env tc
    unless (promotedResultFamily (familyTyCon decl) args) $
        Left "normalized family declaration disagrees with the application"
    let branches = familyBranches decl
    checkOpenApartness branches
    checkArgumentKinds (tyConTyVars (familyTyCon decl)) args
    case [(i, name, b, vars) | (i, (name, b)) <- zip [0 ..] branches, Just vars <- [match b]] of
        [(index, name, branch, vars)] -> do
            let ts = map (snd . snd) vars
            (lhs, rhs) <- instantiate (familyTyCon decl) branch ts
            unless (eqTypes lhs args && eqType (typeKind rhs) carrier) $
                Left "normalized family endpoints disagree with the registered declaration"
            fields <- case splitTyConApp_maybe (coreFullView (coAxBranchRHS branch)) of
                Just (p, _)
                    | isPromotedDataCon p ->
                        rhsCaptures (map fst vars) (coAxBranchRHS branch)
                _ -> Left "promoted family must have a linear constructor RHS"
            unless (length fields == length vars && all (\v -> length (filter (== v) fields) == 1) (map fst vars)) $
                Left "promoted family must have a linear constructor RHS"
            pure (FamilyUse decl index name ts lhs rhs, branch, map (fmap fst) vars)
        _ -> Left "no canonical promoted family equation at a closed discriminator"
  where
    resultSlot = getTyVar_maybe (tyConResKind tc) >>= (\v -> findIndex (== v) (tyConTyVars tc))
    match b = do
        let lhs = coAxBranchLHS b
            vs = coAxBranchTyVars b
        unless (length lhs == length args) Nothing
        matched <- traverse (matchColumn vs) (zip3 [0 ..] lhs args)
        slot <- resultSlot
        case drop slot matched of
            Nothing : _ -> pure ()
            _ -> Nothing
        let captures = catMaybes matched
        unless
            ( length captures == length vs
                && length (nub (map fst captures)) == length captures
                && any (\(i, m) -> i /= slot && isNothing m) (zip [0 ..] matched)
            )
            Nothing
        traverse (\v -> (,) v <$> lookup v captures) vs
    matchColumn vs (i, pat, actual)
        | Just v <- getTyVar_maybe (coreFullView pat)
        , v `elem` vs =
            Just (Just (v, (i, actual)))
        | Just p <- monomorphicDatatype pat
        , Just a <- monomorphicDatatype actual
        , p == a
        , eqType pat actual =
            Just Nothing
        | otherwise = Nothing
    rhsCaptures vars t
        | Just v <- getTyVar_maybe (coreFullView t)
        , v `elem` vars =
            Right [v]
        | Just (p, fields) <- splitTyConApp_maybe (coreFullView t)
        , Just dc <- isPromotedDataCon_maybe p
        , null (tyConTyVars (dataConTyCon dc))
        , isVanillaDataCon dc
        , length fields == length (dataConOrigArgTys dc) =
            concat <$> traverse (rhsCaptures vars) fields
        | otherwise = Left "promoted family must have a linear constructor RHS"

{- | Normalize at a declared fixed carrier head, using a single authentic
nominal rule. Each remaining column is either a distinct branch variable or
an exact monomorphic datatype. The RHS has no fields and its complete
parameter list agrees with the instantiated result carrier.
-}
appliedPromotedFamilyUse :: FamilyEnv -> TyCon -> [Type] -> Either String FamilyUse
appliedPromotedFamilyUse env tc args = do
    decl <- lookupFamily env tc
    let actualTyCon = familyTyCon decl
    (headSlot, parent, params) <-
        maybe (Left "applied promoted family requires a closed algebraic result head") Right (appliedPromotedCarrier actualTyCon args)
    checkArgumentKinds (tyConTyVars actualTyCon) args
    let branches = familyBranches decl
    checkOpenApartness branches
    case [(i, name, b, ts) | (i, (name, b)) <- zip [0 ..] branches, Just ts <- [match actualTyCon headSlot b]] of
        [(index, name, branch, ts)] -> do
            (lhs, rhs) <- instantiate actualTyCon branch ts
            unless (eqTypes lhs args && nullaryAtCarrier parent params rhs) $
                Left "applied promoted family RHS is not an exact nullary constructor"
            pure (FamilyUse decl index name ts lhs rhs)
        _ -> Left "no canonical promoted family equation at the applied carrier head"
  where
    match actualTyCon headSlot branch = do
        let patterns = coAxBranchLHS branch
            vars = coAxBranchTyVars branch
        guard (length patterns == length args)
        (_, parent, params) <- appliedPromotedCarrier actualTyCon patterns
        guard (nullaryAtCarrier parent params (coAxBranchRHS branch))
        columns <- traverse (matchColumn headSlot vars) (zip3 [0 ..] patterns args)
        let captures = catMaybes columns
        guard (length captures == length vars && length (nub (map fst captures)) == length vars)
        traverse (`lookup` captures) vars
    matchColumn headSlot vars (i, pat, actual)
        | i == headSlot = do
            (_, []) <- splitTyConApp_maybe (coreFullView pat)
            guard (eqType pat actual)
            pure Nothing
        | Just v <- getTyVar_maybe (coreFullView pat), v `elem` vars = pure (Just (v, actual))
        | Just _ <- monomorphicDatatype pat, eqType pat actual = pure Nothing
        | otherwise = Nothing

-- | Instantiate a homogeneous type-only telescope in binder order.
instantiate :: TyCon -> CoAxBranch -> [Type] -> Either String ([Type], Type)
instantiate tc b ts = do
    let vs = coAxBranchTyVars b
        ps = coAxBranchLHS b
    unless (null (coAxBranchCoVars b) && null (cab_eta_tvs b) && length ps == tyConArity tc) (Left "unsupported family telescope")
    unless (length vs == length ts && coAxBranchRoles b == replicate (length vs) Nominal) (Left "family instantiation arity or role mismatch")
    checkArgumentKinds vs ts
    let subst = Subst.zipTvSubst vs ts
        lhs = Subst.substTys subst ps
        rhs = Subst.substTy subst (coAxBranchRHS b)
        result = typeKind rhs
    unless (eqType (typeKind (mkTyConApp tc lhs)) result) (Left "family equation result kinds differ")
    let appliedNullary = case appliedPromotedCarrier tc lhs of
            Just (_, parent, params) -> nullaryAtCarrier parent params rhs
            Nothing -> False
    unless
        (isLiftedTypeKind result || (promotedResultFamily tc lhs && isJust (monomorphicDatatype result)) || appliedNullary)
        (Left "family result requires a lifted representation")
    pure (lhs, rhs)

-- | Check a native application against its telescope in binder order.
checkArgumentKinds :: [TyVar] -> [Type] -> Either String ()
checkArgumentKinds vs ts = do
    unless (length vs == length ts) (Left "family argument kind arity mismatch")
    zipWithM_ check [0 ..] (zip vs ts)
  where
    check i (v, t) =
        let earlier = Subst.zipTvSubst (take i vs) (take i ts)
         in unless (eqType (typeKind t) (Subst.substTy earlier (tyVarKind v))) (Left "family argument kind mismatch")

{- | A scoped family that the compiler made from a type lambda or a
type-level case. See Note [Type-level lambdas] in "DHCore.DepImport".
-}
data LambdaFamily
    = -- | One equation whose left side is every binder as a distinct variable.
      LambdaBody [TyVar] Type
    | {- | A match on the binder at the given column. Each equation gives the
      variables of the other columns in order, the constructor, the variables
      of its fields, and the right side.
      -}
      LambdaCase Int [([TyVar], DataCon, [TyVar], Type)]

{- | The equations of a scoped family that the compiler made from a type
lambda (@$lambda:@), a type-level case (@$case:@) or a node of a compiled
case (@$case-node:@). 'Nothing' for any other type constructor.
-}
scopedBranches :: TyCon -> Maybe [CoAxBranch]
scopedBranches tc = case famTyConFlav_maybe tc of
    Just (ClosedTypeFamilyTyCon (CTF_Scoped _ False ax))
        | any (`isPrefixOf` getOccString (tyConName tc)) ["$lambda:", "$lambda$", "$callback:", "$case:", "$case-node:"]
        , coAxiomRole ax == Nominal ->
            Just (fromBranches (coAxiomBranches ax))
    _ -> Nothing

-- | Whether the compiler made the family from a type lambda or a type-level case.
isLambdaFamily :: TyCon -> Bool
isLambdaFamily = isJust . scopedBranches

{- | The equations of a family from 'isLambdaFamily', read from the
declaration with the same name in the compiler environment. A type in the
Core of a binding can refer to an earlier copy of a case family, whose
equations are the source rows of the case. The declaration has the decision
tree, and the casts use its axioms.
-}
lambdaBranches :: FamilyEnv -> TyCon -> Maybe [CoAxBranch]
lambdaBranches families = scopedBranches . declaredTyCon families

-- | The declaration with the name of @tc@, or @tc@ if the environment does not have one.
declaredTyCon :: FamilyEnv -> TyCon -> TyCon
declaredTyCon (FamilyEnv types _ _ _) tc = Map.findWithDefault tc (tyConName tc) types

{- | The shape of a family from 'lambdaBranches', or the reason why the
importer cannot translate it.
-}
lambdaFamily :: FamilyEnv -> TyCon -> Maybe (Either String LambdaFamily)
lambdaFamily families claimed = shape <$> scopedBranches tc
  where
    tc = declaredTyCon families claimed
    shape bs = do
        unless (all plain bs) (Left "type lambda equation with coercion variables or a non-nominal role")
        case bs of
            [b] | Just vs <- distinctVars (coAxBranchLHS b) -> Right (LambdaBody vs (coAxBranchRHS b))
            _ -> do
                col <- case nub [i | b <- bs, (i, t) <- zip [0 :: Int ..] (coAxBranchLHS b), isNothing (getTyVar_maybe t)] of
                    [c] -> Right c
                    [] -> Left "type lambda with more than one equation and no constructor column"
                    _ -> Left "type lambda case on more than one column"
                LambdaCase col <$> mapM (equation col) bs
    plain b =
        let vs = coAxBranchTyVars b
         in null (coAxBranchCoVars b)
                && null (cab_eta_tvs b)
                && coAxBranchRoles b == replicate (length vs) Nominal
                && length (coAxBranchLHS b) == tyConArity tc
    equation col b = case splitAt col (coAxBranchLHS b) of
        (pre, p : post)
            | Just (pc, args) <- splitTyConApp_maybe p
            , Just dc <- isPromotedDataCon_maybe pc
            , isVanillaDataCon dc
            , let fields = drop (length (dataConUnivTyVars dc)) args
            , length fields == length (dataConOrigArgTys dc)
            , Just vs <- distinctVars (pre ++ post ++ fields) ->
                let (others, fs) = splitAt (length pre + length post) vs
                 in Right (others, dc, fs, coAxBranchRHS b)
        _ -> Left "type lambda case equation is not a constructor with distinct variables"
    distinctVars ts = do
        vs <- mapM getTyVar_maybe ts
        if sizeVarSet (mkVarSet vs) == length vs then Just vs else Nothing

-- | Recognize the nominal spelling before looking up its package identity.
retainedSigmaHead :: TyCon -> Bool
retainedSigmaHead tc =
    getOccString name == "Sigma"
        && maybe False ((== "GHC.Sigma") . moduleNameString . moduleName) (nameModule_maybe name)
  where
    name = tyConName tc

-- | Require the installed Sigma constructor and its two lazy runtime fields.
retainedSigmaCon :: FamilyEnv -> TyCon -> Either String DataCon
retainedSigmaCon (FamilyEnv types _ _ sigmaModule) claimed = do
    md <- maybe (Left "the live unit database does not contain ghc-experimental") Right sigmaModule
    let name = tyConName claimed
    unless (retainedSigmaHead claimed && nameModule_maybe name == Just md) $
        Left "retained sum does not use the installed Sigma"
    tc <- maybe (Left "installed Sigma declaration absent from the live type environment") Right (Map.lookup name types)
    unless
        ( isAlgTyCon tc
            && not (isNewTyCon tc || isCoinductiveTyCon tc)
            && tyConRoles tc == [Nominal, Representational]
        )
        $ Left "unexpected Sigma declaration kind or parameter roles"
    dc <- case tyConDataCons tc of
        [c] | getOccString (dataConName c) == "Pair", nameModule_maybe (dataConName c) == Just md, dataConTyCon c == tc -> Right c
        _ -> Left "Sigma lacks its installed Pair constructor"
    (a, p, w, payload, result) <- case dataConFullSig dc of
        ([a, p], [], [], [], [w, payload], result) -> Right (a, p, w, payload, result)
        _ -> Left "Pair has additional arguments or constraints"
    witness <- case dataConRepArgBinders dc of
        [Just w, Nothing] -> Right w
        bs -> Left ("Pair does not retain exactly its first field: " ++ show (map isJust bs))
    unless (null (dataConExTyCoVars dc) && null (dataConTeleBndrs dc) && dataConRepArity dc == 2 && isLazyDataConRep dc) $
        Left "Pair does not have exactly two lazy runtime fields"
    unless (isId witness && isManyTy (scaledMult w) && isOneTy (scaledMult payload)) $
        Left "Pair witness or payload multiplicity disagrees with the worker"
    unless (varType witness `eqType` mkTyVarTy a && scaledThing w `eqType` mkTyVarTy a) $
        Left "Pair witness does not have the declared domain"
    unless (scaledThing payload `eqType` mkAppTy (mkTyVarTy p) (TermVarTy witness)) $
        Left "Pair payload does not depend on its actual witness"
    unless (result `eqType` mkTyConApp tc [mkTyVarTy a, mkTyVarTy p]) $
        Left "Pair does not return the same Sigma parameters"
    pure dc

-- | Recognize the scoped sum arities handled by the importer.
scopedSumHead :: TyCon -> Bool
scopedSumHead tc = case scopedSumOwner tc of
    Just owner ->
        if owner == tyConName tc
            then tyConArity tc `elem` [1, 2, 5, 6]
            else tyConArity tc == 6
    _ -> False

-- | Find the root named by a compiler-generated scoped sum.
scopedSumOwner :: TyCon -> Maybe Name
scopedSumOwner tc = case famTyConFlav_maybe tc of
    Just (ClosedTypeFamilyTyCon (CTF_Scoped owner True _)) -> Just owner
    _ -> Nothing

{- | Read the exact single nominal equation from the live declaration.
For a nested sum, require the root equation to reference this child at
its ordered variables. See Note [Retained Sigma specialization] in
"DHCore.DepImport".
-}
scopedSumBranch :: FamilyEnv -> TyCon -> Maybe (Name, [TyVar], Type)
scopedSumBranch env@(FamilyEnv types _ _ _) claimed = do
    tc <- Map.lookup (tyConName claimed) types
    guard (scopedSumHead tc && isLiftedTypeKind (tyConResKind tc))
    Just (ClosedTypeFamilyTyCon (CTF_Scoped owner True ax)) <- pure (famTyConFlav_maybe tc)
    [b] <- pure (fromBranches (coAxiomBranches ax))
    let binders = coAxBranchTyVars b
        params = tyConTyVars tc
        rhs = coAxBranchRHS b
    guard
        ( coAxiomTyCon ax == tc
            && coAxiomRole ax == Nominal
            && coAxBranchRoles b == replicate (length params) Nominal
            && null (coAxBranchCoVars b)
            && null (cab_eta_tvs b)
            && length params == length binders
            && length (nub binders) == length binders
            && eqTypes (coAxBranchLHS b) (map mkTyVarTy binders)
            && kindsAgree params binders
            && isEmptyVarSet (tyCoVarsOfType rhs `minusVarSet` mkVarSet binders)
        )
    unless (owner == tyConName tc) $ do
        root <- Map.lookup owner types
        guard (scopedSumOwner root == Just owner && tyConArity root == 5 && nameModule_maybe owner == nameModule_maybe (tyConName tc))
        (_, parentBinders, parentRhs) <- scopedSumBranch env root
        (sigma, [domain, codomain]) <- splitTyConApp_maybe (coreFullView parentRhs)
        _ <- either (const Nothing) Just (retainedSigmaCon env sigma)
        (child, args) <- splitTyConApp_maybe (coreFullView codomain)
        (prefix, [from]) <- pure (splitAt 5 binders)
        guard (child == tc && eqTypes args (map mkTyVarTy parentBinders))
        either (const Nothing) pure (checkArgumentKinds prefix args)
        guard (eqType domain (Subst.substTy (Subst.zipTvSubst prefix args) (tyVarKind from)))
    pure (coAxiomName ax, binders, rhs)
  where
    kindsAgree ps vs
        | length vs `elem` [5, 6] = case checkArgumentKinds ps (map mkTyVarTy vs) of
            Right () -> kindsInScope [] vs
            Left _ -> False
        | otherwise =
            and (zipWith (\p v -> tyVarKind p `eqType` tyVarKind v) ps vs)
                && all (isEmptyVarSet . tyCoVarsOfType . tyVarKind) vs
    kindsInScope _ [] = True
    kindsInScope prefix (v : vs) =
        isEmptyVarSet (tyCoVarsOfType (tyVarKind v) `minusVarSet` mkVarSet prefix)
            && kindsInScope (v : prefix) vs
