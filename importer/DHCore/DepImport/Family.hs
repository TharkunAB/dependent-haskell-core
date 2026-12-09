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
    decodeFamily,
    lambdaBranch,
) where

import Control.Monad (unless, zipWithM_)
import Data.Function (on)
import Data.List (findIndex, isPrefixOf, sortBy, tails)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import GHC.Core.Coercion (coercionLKind, coercionRole, isReflCo)
import GHC.Core.Coercion.Axiom
import GHC.Core.FamInstEnv (famInstAxiom, famInstEnvElts)
import GHC.Core.TyCo.Compare (eqType, eqTypes)
import GHC.Core.TyCo.FVs (tyCoVarsOfType)
import GHC.Core.TyCo.Rep (Coercion, Type)
import qualified GHC.Core.TyCo.Subst as Subst
import GHC.Core.TyCon (FamTyConFlav (..), TyCon, famTyConFlav_maybe, isAlgTyCon, isPrimTyCon, isPromotedDataCon, tyConArity, tyConName)
import GHC.Core.Type (coreFullView, isLiftedTypeKind, mkTyVarTys, splitTyConApp_maybe, typeKind)
import GHC.Driver.Env (HscEnv, hscEPS, hsc_HPT)
import GHC.Types.Id (sourceTableId_maybe)
import GHC.Types.Name (Name, getOccString, stableNameCmp)
import GHC.Types.TypeEnv (TypeEnv, typeEnvCoAxioms, typeEnvIds, typeEnvTyCons)
import GHC.Types.Var (tyVarKind)
import GHC.Types.Var.Set (isEmptyVarSet, mkVarSet, sizeVarSet)
import GHC.Unit.External (eps_PTE, eps_fam_inst_env)
import GHC.Unit.Home.ModInfo (hm_details)
import GHC.Unit.Home.PackageTable (concatHpt)
import GHC.Unit.Module.ModDetails (md_fam_insts, md_types)

-- | Canonical family declarations and source-table exceptions in the loaded modules.
data FamilyEnv
    = FamilyEnv
        (Map.Map Name TyCon)
        (Map.Map Name (Map.Map Name (CoAxiom Branched)))
        (Set.Set Name)

-- | Direct Core callers must supply the declaration environment to use a family axiom.
emptyFamilyEnv :: FamilyEnv
emptyFamilyEnv = FamilyEnv Map.empty Map.empty Set.empty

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
    pure (FamilyEnv (Map.fromList tycons) open source)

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
    , useArguments :: [Type]
    , useLhs :: [Type]
    , useRhs :: Type
    }

-- | Source-table functions have an existing translation through kernel reduction.
lookupFamily :: FamilyEnv -> TyCon -> Either String FamilyDecl
lookupFamily (FamilyEnv types open source) claimed = do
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
        OpenFamily -> unless (and [apart (coAxBranchLHS x) (coAxBranchLHS y) | x : rest <- tails (map snd branches), y <- rest]) (Left "open family equations have no rigid mismatch")
        ClosedFamily -> unless (all (apart lhs . coAxBranchLHS . snd) (take index branches)) (Left "earlier closed family branch has no rigid mismatch")
    pure (FamilyUse decl index ts lhs rhs)

-- | Instantiate a homogeneous type-only telescope in binder order.
instantiate :: TyCon -> CoAxBranch -> [Type] -> Either String ([Type], Type)
instantiate tc b ts = do
    let vs = coAxBranchTyVars b
        ps = coAxBranchLHS b
    unless (null (coAxBranchCoVars b) && null (cab_eta_tvs b) && length ps == tyConArity tc) (Left "unsupported family telescope")
    unless (length vs == length ts && coAxBranchRoles b == replicate (length vs) Nominal) (Left "family instantiation arity or role mismatch")
    zipWithM_ check [0 ..] (zip vs ts)
    let subst = Subst.zipTvSubst vs ts
        rhs = Subst.substTy subst (coAxBranchRHS b)
    unless (isLiftedTypeKind (typeKind rhs)) (Left "family result requires a lifted representation")
    pure (Subst.substTys subst ps, rhs)
  where
    check i (v, t) = unless (eqType (typeKind t) (Subst.substTy (Subst.zipTvSubst (take i (coAxBranchTyVars b)) (take i ts)) (tyVarKind v))) (Left "family argument kind mismatch")

{- | The equation of a type lambda that the compiler lowered to a family.
'Nothing' means that the family is not a lowered lambda. Otherwise the result
is the one nominal equation, whose left side is every binder of the family
as a distinct variable, in order, or the reason why the family has another
shape. See Note [Type-level lambdas] in "DHCore.DepImport".
-}
lambdaBranch :: TyCon -> Maybe (Either String CoAxBranch)
lambdaBranch tc = case famTyConFlav_maybe tc of
    Just (ClosedTypeFamilyTyCon (CTF_Scoped _ False ax))
        | any (`isPrefixOf` getOccString (tyConName tc)) ["$lambda:", "$lambda$", "$callback:"] ->
            Just $ case fromBranches (coAxiomBranches ax) of
                [b]
                    | curried b -> Right b
                    | otherwise -> Left "type lambda equation is not a curried lambda"
                _ -> Left "type lambda with more than one equation"
      where
        curried b =
            let vs = coAxBranchTyVars b
             in coAxiomRole ax == Nominal
                    && null (coAxBranchCoVars b)
                    && null (cab_eta_tvs b)
                    && coAxBranchRoles b == replicate (length vs) Nominal
                    && length vs == tyConArity tc
                    && sizeVarSet (mkVarSet vs) == length vs
                    && eqTypes (coAxBranchLHS b) (mkTyVarTys vs)
    _ -> Nothing
