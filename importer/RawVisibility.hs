{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Check raw retained coercions before the simplifier drops reflexivity evidence.
module RawVisibility (main) where

import Control.Monad.IO.Class (liftIO)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Syntax (Co (..), Expr (..), RCo (..), RetVis (..), SubMultCo (..), TermMode (..), Ty (..))
import DHCore.DepImport (Binding (..), Imported (..), importBinds)
import Data.List (isPrefixOf)
import Data.Nat.Dependent (Nat (..))
import GHC (getSessionDynFlags, runGhc, setSessionDynFlags)
import GHC.Builtin.WiredIn.Types (boolTy, liftedTypeKind, manyDataConTy, matchableDataConTy, multiplicityTy, oneDataConTy, trueDataCon, unitTy, unmatchableDataConTy)
import qualified GHC.Core as Core
import GHC.Core.Coercion (mkReflCo, mkUnivCo)
import GHC.Core.DataCon (dataConWorkId)
import GHC.Core.Lint (lintExpr)
import GHC.Core.Predicate (mkNomEqPred)
import qualified GHC.Core.TyCo.Rep as R
import GHC.Core.Type (mkAppTy)
import GHC.Core.Utils (exprType)
import GHC.Data.FastString (fsLit)
import GHC.Driver.Config.Core.Lint (initLintConfig)
import GHC.Driver.Session (DynFlags)
import GHC.Types.Id (mkSysLocal)
import GHC.Types.Name (mkSysTvName, mkSystemVarName)
import GHC.Types.Unique.Supply (mkSplitUniqSupplyGrimily, uniqsFromSupply)
import qualified GHC.Types.Var as Var
import GHC.Utils.Outputable (showSDocUnsafe, vcat)
import System.Environment (getArgs)

main :: IO ()
main = do
    [libdir] <- getArgs
    runGhc (Just libdir) $ do
        flags <- getSessionDynFlags
        _ <- setSessionDynFlags flags
        liftIO (checkVisibility flags >> checkSubMultiplicity flags >> checkReflexiveShortcuts flags)

-- | Exercise distinct source flags, the domain role, and strict evaluation of a cast.
checkVisibility :: DynFlags -> IO ()
checkVisibility flags = do
    [x, b, top, loop, higher] <- take 5 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'p'
    let local key label t = mkSysLocal (fsLit label) key manyDataConTy t
        arg = local x "x" boolTy
        binder = local b "b" boolTy
        req = Var.DepFunVisible
        spec = Var.DepFunInvisibleSpec Var.SpecifiedSpec
        infer = Var.DepFunInvisibleSpec Var.InferredSpec
        piCo l r d = R.DepFunCo l r binder d
        rep = mkReflCo R.Representational boolTy
        hide f = Core.Cast f (piCo req spec R.MRefl rep)
        identity = Core.Lam arg (Core.Var arg)
        term = hide identity
        different = Core.Cast term (R.SubCo (piCo spec infer R.MRefl (R.Refl boolTy)))
        convert label ty e = case importBinds [Core.NonRec (local top label ty) e] of
            Right (Imported sig [Binding _ (Right t) r _]) -> pure (sig, t, r)
            _ -> fail (label ++ ": expected a translated binding type")
        checked label e = do
            case lintExpr (initLintConfig flags []) e of
                Just errors -> fail (label ++ ": " ++ showSDocUnsafe (vcat (foldr (:) [] errors)))
                Nothing -> pure ()
            (sig, t, r) <- convert label (exprType e) e
            case r of
                Right rhs | Just (Checked _ actual _) <- checkClosed sig rhs, actual == t -> pure (sig, t, rhs)
                _ -> fail (label ++ ": kernel rejected " ++ show (t, r))
        reject label reason e = do
            (_, _, r) <- convert label (exprType term) e
            case r of
                Left err | reason `isPrefixOf` err -> pure ()
                _ -> fail (label ++ ": unexpected translation " ++ show r)
    (_, ty, rhs) <- checked "hidden" term
    case (ty, rhs) of
        (TPi ModeP Specified _ _ _, ECastR (ELam _ _ _ (EVar Zero)) (RCoPi ModeP Required Specified _ _ _)) -> pure ()
        _ -> fail "hidden: the required-to-specified cast or its lambda was lost"
    (_, ty2, rhs2) <- checked "specificity" different
    case (ty2, rhs2) of
        (TPi ModeP Inferred _ _ _, ECastR _ (RCoSub (CoPi ModeP Specified Inferred _ _ _))) -> pure ()
        _ -> fail "specificity: the nominal endpoints were lost"
    -- GHC also accepts a binding at the other invisible specificity without an explicit cast.
    (implicitSig, expected, implicit) <- convert "implicitSpecificity" (exprType different) term
    case implicit of
        Right rhs'@(ECast _ (CoPi ModeP Specified Inferred _ _ _))
            | Just (Checked _ actual _) <- checkClosed implicitSig rhs', actual == expected -> pure ()
        _ -> fail "implicitSpecificity: missing nominal evidence for the declared binder"
    let vacuous = R.DepFunTy req binder boolTy
    case importBinds [Core.NonRec (local top "vacuous" vacuous) identity] of
        Right (Imported _ [Binding _ (Left "vacuous visible retained function type") _ _]) -> pure ()
        _ -> fail "vacuous: accepted a malformed direct retained type"
    let argTrue = Core.Var (dataConWorkId trueDataCon)
    let useFn = local higher "takeInferred" (exprType different)
        useArg = Core.App (Core.Lam useFn (Core.App (Core.Var useFn) argTrue)) term
    _ <- checked "implicitArgumentSpecificity" useArg
    (sig, _, call) <- checked "application" (Core.App term argTrue)
    case checkClosed sig call of
        Just (Checked ws _ d) -> case eval sig ws (iterate Succ Zero !! 20) call d of
            Evaluated (ECon _ (Succ Zero) _ _ _ _ _) _ _ _ -> pure ()
            _ -> fail "application: the visibility cast changed the argument"
        _ -> fail "application: the kernel rejected the call"
    let loopId = local loop "loop" (exprType identity)
        diverges = hide (Core.Let (Core.Rec [(loopId, Core.Var loopId)]) (Core.Var loopId))
    (loopSig, _, value) <- checked "diverging" diverges
    case checkClosed loopSig value of
        Just (Checked ws _ d) -> case eval loopSig ws (iterate Succ Zero !! 8) value d of
            OutOfFuel _ _ _ -> pure ()
            _ -> fail "diverging: a cast returned a function before it evaluated its operand"
        _ -> fail "diverging: the kernel rejected the cast"
    reject "wrongDomainRole" "retained function requires a nominal coercion from its domain:" (Core.Cast identity (piCo req spec (R.MCo rep) rep))
    reject "wrongNominalVisibility" "incompatible nominal retained function visibility, mode, or role:" (Core.Cast identity (R.SubCo (piCo req spec R.MRefl (R.Refl boolTy))))
    putStrLn "PASS retained visibility, specificity, application, divergence and malformed domain controls"

-- | The kernel drops arrow multiplicities. Check the compiler's exact relaxation evidence.
checkSubMultiplicity :: DynFlags -> IO ()
checkSubMultiplicity flags = do
    [arg, top, dependency, um, ufreeM] <- take 5 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'p'
    let identity mult =
            let x = mkSysLocal (fsLit "x") arg mult boolTy
             in Core.Lam x (Core.Var x)
        one = identity oneDataConTy
        many = identity manyDataConTy
        changedArg = R.mkVisFunTyMany unmatchableDataConTy unitTy boolTy
        changedRes = R.mkVisFunTyMany unmatchableDataConTy boolTy unitTy
        changedFlag = R.mkVisFunTyMany matchableDataConTy boolTy boolTy
        submit label source target prov deps = do
            let evidence = mkUnivCo prov deps R.Nominal (exprType source) target
                rhs = Core.Cast source (R.SubCo evidence)
                b = mkSysLocal (fsLit label) top manyDataConTy target
            case importBinds [Core.NonRec b rhs] of
                Right (Imported sig [Binding _ (Right ty) e _]) -> pure (sig, ty, e)
                _ -> fail (label ++ ": missing binding")
        rejectsWith prefix label source target prov deps = do
            (_, _, e) <- submit label source target prov deps
            case e of
                Left err | prefix `isPrefixOf` err -> pure ()
                _ -> fail (label ++ ": unexpected nominal evidence " ++ show e)
    (sig, t, e) <- submit "relax" one (exprType many) R.SubMultProv []
    case e of
        Right rhs@(ESubMult _ (SMCoOne _ _ TMultMany _ _))
            | Just (Checked _ actual _) <- checkClosed sig rhs, actual == t -> pure ()
        _ -> fail ("relax: expected checked ESubMult (SMCoOne ModeP ... TMultMany ...), got " ++ show e)
    rejectsWith "unsupported nominal coercion:" "wrongOrigin" one (exprType many) (R.PluginProv "role control") []
    rejectsWith "unsupported sub-multiplicity coercion:" "reverse" many (exprType one) R.SubMultProv []
    rejectsWith "unsupported sub-multiplicity coercion:" "changedArgument" one changedArg R.SubMultProv []
    rejectsWith "unsupported sub-multiplicity coercion:" "changedResult" one changedRes R.SubMultProv []
    rejectsWith "unsupported sub-multiplicity coercion:" "changedMatchability" one changedFlag R.SubMultProv []
    let cv = Var.mkCoVar (mkSystemVarName dependency (fsLit "evidence")) (mkNomEqPred boolTy boolTy)
    rejectsWith "unsupported sub-multiplicity coercion:" "nonemptyDependencies" one (exprType many) R.SubMultProv [R.CoVarCo cv]
    -- Representational SubMultProv checks the same arrow shape and empty dependencies.
    let submitRep label rhs =
            let b = mkSysLocal (fsLit label) top manyDataConTy (exprType rhs)
             in case importBinds [Core.NonRec b rhs] of
                    Right (Imported s [Binding _ (Right ty) out _]) -> pure (s, ty, out)
                    _ -> fail (label ++ ": missing binding")
        repCast source target prov deps =
            Core.Cast source (mkUnivCo prov deps R.Representational (exprType source) target)
        acceptRep label rhs = do
            case lintExpr (initLintConfig flags []) rhs of
                Nothing -> pure ()
                Just errs -> fail (label ++ ": Core Lint failed: " ++ showSDocUnsafe (vcat (foldr (:) [] errs)))
            (s, ty, out) <- submitRep label rhs
            case out of
                Right term | Just (Checked _ actual _) <- checkClosed s term, actual == ty -> pure ()
                _ -> fail (label ++ ": kernel rejected representational SubMultProv: " ++ show out)
        rejectRepWith prefix label rhs = do
            (_, _, out) <- submitRep label rhs
            case out of
                Left err | prefix `isPrefixOf` err -> pure ()
                _ -> fail (label ++ ": unexpected representational evidence " ++ show out)
        rejectBindTypeWith prefix label rhs = do
            let b = mkSysLocal (fsLit label) top manyDataConTy (exprType rhs)
             in case importBinds [Core.NonRec b rhs] of
                    Right (Imported _ [Binding _ (Left err) _ _]) | prefix `isPrefixOf` err -> pure ()
                    Right (Imported _ [Binding _ ty out _]) -> fail (label ++ ": unexpected binding type result " ++ show (ty, out))
                    _ -> fail (label ++ ": missing binding")
    acceptRep "repRelax" (repCast one (exprType many) R.SubMultProv [])
    -- Inverted SymCo SubMultProv MUST fail closed at both nominal and representational roles.
    let symNom = Core.Cast many (R.SubCo (R.SymCo (mkUnivCo R.SubMultProv [] R.Nominal (exprType one) (exprType many))))
        symRep = Core.Cast many (R.SymCo (mkUnivCo R.SubMultProv [] R.Representational (exprType one) (exprType many)))
    rejectRepWith "unsupported sub-multiplicity coercion:" "symSubMultNom" symNom
    rejectRepWith "unsupported sub-multiplicity coercion:" "symSubMultRep" symRep
    let mVar = Var.mkTyVar (mkSysTvName um (fsLit "m")) multiplicityTy
        freeMVar = Var.mkTyVar (mkSysTvName ufreeM (fsLit "freeM")) multiplicityTy
        castMult = R.CastTy boolTy (mkUnivCo (R.PluginProv "bogus mult") [] R.Nominal liftedTypeKind multiplicityTy)
        polyTarget = R.mkVisFunTy unmatchableDataConTy (R.TyVarTy mVar) boolTy boolTy
        freeTarget = R.mkVisFunTy unmatchableDataConTy (R.TyVarTy freeMVar) boolTy boolTy
        castTarget = R.mkVisFunTy unmatchableDataConTy castMult boolTy boolTy
    acceptRep "repRelaxPolyMult" (Core.Lam mVar (repCast one polyTarget R.SubMultProv []))
    rejectRepWith "unsupported representational coercion:" "repWrongOrigin" (repCast one (exprType many) (R.PluginProv "role control") [])
    rejectRepWith "unsupported sub-multiplicity coercion:" "repReverse" (repCast many (exprType one) R.SubMultProv [])
    rejectRepWith "unsupported sub-multiplicity coercion:" "repChangedArgument" (repCast one changedArg R.SubMultProv [])
    rejectRepWith "unsupported sub-multiplicity coercion:" "repChangedResult" (repCast one changedRes R.SubMultProv [])
    rejectRepWith "unsupported sub-multiplicity coercion:" "repChangedMatchability" (repCast one changedFlag R.SubMultProv [])
    rejectRepWith
        "unsupported sub-multiplicity coercion:"
        "repNonArrow"
        ( Core.Cast
            (Core.Var (dataConWorkId trueDataCon))
            R.UnivCo
                { R.uco_prov = R.SubMultProv
                , R.uco_role = R.Representational
                , R.uco_lty = boolTy
                , R.uco_rty = boolTy
                , R.uco_deps = R.NoUnivCoDeps
                }
        )
    rejectRepWith "unsupported sub-multiplicity coercion:" "repNonemptyDependencies" (Core.Lam cv (repCast one (exprType many) R.SubMultProv [R.CoVarCo cv]))
    -- Because multiplicities are now translated directly into TArr, free and bogus-cast
    -- multiplicity metadata are rejected immediately when translating the binding type.
    rejectBindTypeWith "free variable in a type:" "repFreeMultVar" (repCast one freeTarget R.SubMultProv [])
    rejectBindTypeWith "unsupported " "repCastMult" (repCast one castTarget R.SubMultProv [])
    putStrLn "PASS nominal and representational sub-multiplicity relaxation and rejection controls"

-- | Validate sub-coercions in reflexive ForAllCo, FunCo, and AppCo (Slice 11h).
checkReflexiveShortcuts :: DynFlags -> IO ()
checkReflexiveShortcuts flags = do
    [ua, uf, ufn, ux, uy, up, ucv, ueq, utop] <- take 9 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'r'
    let tv u s k = Var.mkTyVar (mkSysTvName u (fsLit s)) k
        local u s t = mkSysLocal (fsLit s) u manyDataConTy t
        a = tv ua "a" liftedTypeKind
        ta = R.TyVarTy a
        f = tv uf "f" (R.mkVisFunTyMany matchableDataConTy liftedTypeKind liftedTypeKind)
        tf = R.TyVarTy f
        p = tv up "p" (R.mkVisFunTyMany matchableDataConTy boolTy liftedTypeKind)
        tp = R.TyVarTy p
        fn = local ufn "fn" (R.mkVisFunTyMany unmatchableDataConTy boolTy boolTy)
        x = local ux "x" boolTy
        cv = Var.mkCoVar (mkSystemVarName ucv (fsLit "dep")) (mkNomEqPred boolTy boolTy)
        specVis = Var.Specified
        infVis = Var.Inferred
        polyTy vis = R.ForAllTy unmatchableDataConTy (Var.Bndr a vis) (R.mkVisFunTyMany unmatchableDataConTy ta ta)
        bogusNom t = R.UnivCo{R.uco_prov = R.PluginProv "bogus", R.uco_role = R.Nominal, R.uco_lty = t, R.uco_rty = t, R.uco_deps = R.NoUnivCoDeps}
        bogusRep t = R.UnivCo{R.uco_prov = R.PluginProv "bogus", R.uco_role = R.Representational, R.uco_lty = t, R.uco_rty = t, R.uco_deps = R.NoUnivCoDeps}
        translate label e = case importBinds [Core.NonRec (local utop label (exprType e)) e] of
            Right (Imported sig [Binding _ ty out _]) -> pure (sig, ty, out)
            _ -> fail (label ++ ": missing binding")
        accept label e = do
            case lintExpr (initLintConfig flags []) e of
                Nothing -> pure ()
                Just errs -> fail (label ++ ": Core Lint failed: " ++ showSDocUnsafe (vcat (foldr (:) [] errs)))
            (sig, ty, out) <- translate label e
            case (ty, out) of
                (Right expected, Right rhs) | Just (Checked _ actual _) <- checkClosed sig rhs, actual == expected -> pure ()
                _ -> fail (label ++ ": expected acceptance, got " ++ show (ty, out))
        reject label e = do
            (_, _, out) <- translate label e
            case out of
                Left _ -> pure ()
                Right rhs -> fail (label ++ ": expected rejection, got " ++ show rhs)
        castPoly co =
            let z = local uy "z" (polyTy specVis)
             in Core.Lam z (Core.Cast (Core.Var z) co)
        arrTy = R.mkVisFunTyMany unmatchableDataConTy boolTy boolTy
        castArr co =
            let z = local uy "z" arrTy
             in Core.Lam z (Core.Cast (Core.Var z) co)
        castApp co =
            let z = local uy "z" (mkAppTy tf boolTy)
             in foldr Core.Lam (Core.Cast (Core.Var z) co) [f, z]
    -- Valid reflexive controls pass Core Lint and the kernel.
    accept
        "forAllVisOnly"
        (castPoly (R.SubCo (R.ForAllCo a specVis infVis (R.Refl unmatchableDataConTy) R.MRefl (R.Refl (R.mkVisFunTyMany unmatchableDataConTy ta ta)))))
    accept
        "forAllReflKindMCo"
        (castPoly (R.SubCo (R.ForAllCo a specVis specVis (R.Refl unmatchableDataConTy) (R.MCo (R.Refl liftedTypeKind)) (R.Refl (R.mkVisFunTyMany unmatchableDataConTy ta ta)))))
    accept
        "funCoRefl"
        (castArr (R.FunCo R.Representational R.FTF_T_T R.FTF_T_T (R.Refl unmatchableDataConTy) (R.Refl manyDataConTy) (mkReflCo R.Representational boolTy) (mkReflCo R.Representational boolTy)))
    accept
        "appCoReflRep"
        (castApp (R.AppCo (mkReflCo R.Representational tf) (R.Refl boolTy)))
    -- Malformed sub-coercions with equal endpoints must fail closed.
    reject
        "forAllNomBogusBody"
        (castPoly (R.SubCo (R.ForAllCo a specVis specVis (R.Refl unmatchableDataConTy) R.MRefl (bogusNom (R.mkVisFunTyMany unmatchableDataConTy ta ta)))))
    reject
        "forAllNomBogusKind"
        (castPoly (R.SubCo (R.ForAllCo a specVis specVis (R.Refl unmatchableDataConTy) (R.MCo (bogusNom liftedTypeKind)) (R.Refl (R.mkVisFunTyMany unmatchableDataConTy ta ta)))))
    reject
        "forAllNomBogusMa"
        (castPoly (R.SubCo (R.ForAllCo a specVis specVis (bogusNom unmatchableDataConTy) R.MRefl (R.Refl (R.mkVisFunTyMany unmatchableDataConTy ta ta)))))
    reject
        "forAllRepBogusKind"
        (castPoly (R.ForAllCo a specVis specVis (R.Refl unmatchableDataConTy) (R.MCo (bogusNom liftedTypeKind)) (mkReflCo R.Representational (R.mkVisFunTyMany unmatchableDataConTy ta ta))))
    reject
        "forAllRepBogusBody"
        (castPoly (R.ForAllCo a specVis specVis (R.Refl unmatchableDataConTy) R.MRefl (bogusRep (R.mkVisFunTyMany unmatchableDataConTy ta ta))))
    reject
        "funCoNomBogusMa"
        (castArr (R.SubCo (R.FunCo R.Nominal R.FTF_T_T R.FTF_T_T (bogusNom unmatchableDataConTy) (R.Refl manyDataConTy) (R.Refl boolTy) (R.Refl boolTy))))
    reject
        "funCoNomBogusMultDeps"
        ( Core.Lam
            cv
            ( castArr
                ( R.SubCo
                    ( R.FunCo
                        R.Nominal
                        R.FTF_T_T
                        R.FTF_T_T
                        (R.Refl unmatchableDataConTy)
                        (mkUnivCo R.SubMultProv [R.CoVarCo cv] R.Nominal oneDataConTy manyDataConTy)
                        (R.Refl boolTy)
                        (R.Refl boolTy)
                    )
                )
            )
        )
    reject
        "funCoRepBogusMult"
        ( castArr
            ( R.FunCo
                R.Representational
                R.FTF_T_T
                R.FTF_T_T
                (R.Refl unmatchableDataConTy)
                (mkUnivCo R.SubMultProv [] R.Nominal manyDataConTy oneDataConTy)
                (mkReflCo R.Representational boolTy)
                (mkReflCo R.Representational boolTy)
            )
        )
    let eqArrCo =
            let eqPred = mkNomEqPred boolTy boolTy
                z = local ueq "zEq" (R.FunTy R.FTF_C_T unmatchableDataConTy manyDataConTy eqPred boolTy)
             in Core.Lam
                    z
                    ( Core.Cast
                        (Core.Var z)
                        ( R.SubCo
                            ( R.FunCo
                                R.Nominal
                                R.FTF_C_T
                                R.FTF_C_T
                                (bogusNom unmatchableDataConTy)
                                (R.Refl manyDataConTy)
                                (R.Refl eqPred)
                                (R.Refl boolTy)
                            )
                        )
                    )
    reject "funCoEqConstraintBogusMa" eqArrCo
    reject "appCoRepBogusArg" (castApp (R.AppCo (mkReflCo R.Representational tf) (bogusNom boolTy)))
    reject "appCoRepBogusHead" (castApp (R.AppCo (bogusRep tf) (R.Refl boolTy)))
    reject "appCoRepWrongArgRole" (castApp (R.AppCo (mkReflCo R.Representational tf) (mkReflCo R.Representational boolTy)))
    let fn2 = local ufn "fn2" (R.mkVisFunTyMany unmatchableDataConTy boolTy (R.mkVisFunTyMany unmatchableDataConTy boolTy boolTy))
        termAppBogus =
            let appTy = mkAppTy tp (mkAppTy (R.TermAppTy fn2 (R.TermVarTy x)) (R.TermVarTy x))
                z = local uy "zApp" appTy
                termCo = R.AppCo (R.TermAppCo fn2 (R.Refl (R.TermVarTy x))) (bogusNom (R.TermVarTy x))
             in foldr Core.Lam (Core.Cast (Core.Var z) (R.SubCo (R.AppCo (R.Refl tp) termCo))) [p, fn2, x, z]
    reject "appCoNomTermAppBogusArg" termAppBogus
    let termAppCoBogus =
            let appTy = mkAppTy tp (R.TermAppTy fn (R.TermVarTy x))
                z = local uy "zTermApp" appTy
                termCo = R.TermAppCo fn (bogusNom (R.TermVarTy x))
             in foldr Core.Lam (Core.Cast (Core.Var z) (R.SubCo (R.AppCo (R.Refl tp) termCo))) [p, fn, x, z]
    reject "termAppCoBogusArg" termAppCoBogus
    reject "gReflBogusKind" (Core.Lam x (Core.Cast (Core.Var x) (R.SubCo (R.GRefl R.Nominal boolTy (R.MCo (bogusNom liftedTypeKind))))))
    putStrLn "PASS reflexive shortcut validation for ForAllCo, FunCo, AppCo, and GRefl"
