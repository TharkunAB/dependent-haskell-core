{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Host-side Dependent Haskell (@-XDependentTypes@) pretty-printer for
differential testing against real @dependent-ghc@.

This module lives strictly outside the kernel trusted computing base. It
prints a parsed 'SProgram' as standalone @-XDependentTypes@ Haskell by:

  * erasing explicit Core coercion witnesses (@SECast e _ -> e@,
    @SECastR e _ -> e@, omitting @SECoLam@ / @SECoApp@ and constructor
    coercion arguments),
  * dropping @SEAbsurd@ case alternatives so @dependent-ghc@ with
    @-Werror=incomplete-patterns@ must independently prove unreachability,
  * peeling top-level @SEFix@ and leading lambda binders into idiomatic
    top-level definitions so @dependent-ghc@ synthesizes @SourceTable@s for
    transparent functions,
  * printing @SENewWrap@ / @SENewUnwrap@ via the declared newtype constructor.
-}
module DHCoreHost.SurfaceHs (
    emitHaskellModule,
) where

import DHCore.Dep.Surface (
    Name,
    SAlt (..),
    SAltR (..),
    SCon (..),
    SConArg (..),
    SDecl (..),
    SDef (..),
    SExpr (..),
    SKind (..),
    SParam (..),
    SProgram (..),
    SSlot (..),
    STy (..),
 )
import DHCore.Dep.Syntax (MatchFlag (..), RetVis (..))
import DHCoreHost.Surface (unpackName)
import Data.List (intercalate)
import qualified Data.Map.Strict as Map

-- | Lookup metadata extracted from surface declarations for Haskell printing.
data HsPrintEnv = HsPrintEnv
    { hpeConSlots :: !(Map.Map String [SSlot])
    , hpeConDropParams :: !(Map.Map String [Int])
    , hpeNewCon :: !(Map.Map String String)
    }

-- | Extract GADT return-index equations @p ~ rhs@ matching datatype parameters.
gadtParamEqs :: [SParam] -> [SSlot] -> ([(Int, String, STy)], [SSlot])
gadtParamEqs params slots =
    let paramIndex = zip [0 ..] [emitName pnm | SParam pnm _ <- params]
        findParam nm = [i | (i, pn) <- paramIndex, pn == nm]
        go seen [] = ([], [])
        go seen (s : rest) = case s of
            SSEq _ (STVar p) rhs
                | i : _ <- findParam (emitName p)
                , i `notElem` seen ->
                    let (eqs, kept) = go (i : seen) rest
                     in ((i, emitName p, rhs) : eqs, kept)
            SSEq _ lhs (STVar p)
                | i : _ <- findParam (emitName p)
                , i `notElem` seen ->
                    let (eqs, kept) = go (i : seen) rest
                     in ((i, emitName p, lhs) : eqs, kept)
            _ ->
                let (eqs, kept) = go seen rest
                 in (eqs, s : kept)
     in go [] slots

buildPrintEnv :: [SDecl] -> HsPrintEnv
buildPrintEnv decls =
    HsPrintEnv
        { hpeConSlots = Map.fromList [(unpackName cnm, slots) | SDataDecl _ _ cons <- decls, SCon cnm slots <- cons]
        , hpeConDropParams =
            Map.fromList
                [ (unpackName cnm, [i | (i, _, _) <- fst (gadtParamEqs params slots)])
                | SDataDecl _ params cons <- decls
                , SCon cnm slots <- cons
                ]
        , hpeNewCon =
            Map.fromList $
                concat
                    [ [(unpackName dnm, unpackName cnm), (unpackName cnm, unpackName cnm)]
                    | SNewDecl dnm _ cnm _ <- decls
                    ]
        }

emitName :: Name -> String
emitName = unpackName

emitKind :: HsPrintEnv -> SKind -> String
emitKind _ SKType = "Type"
emitKind env (SKTy ty) = emitTy env ty
emitKind env (SKFun _ nm k1 k2)
    | null (emitName nm) = emitKindAtom env k1 ++ " -> " ++ emitKind env k2
    | otherwise = "foreach (" ++ emitName nm ++ " :: " ++ emitKind env k1 ++ ") -> " ++ emitKind env k2

emitKindAtom :: HsPrintEnv -> SKind -> String
emitKindAtom env k = case k of
    SKType -> "Type"
    SKTy ty -> emitTyAtom env ty
    SKFun{} -> "(" ++ emitKind env k ++ ")"

{- | Collect consecutive leading 'STAll' binders into one Haskell @forall@ block
so @ScopedTypeVariables@ brings every bound type variable into scope.
-}
collectSTAlls :: STy -> ([(Name, SKind)], STy)
collectSTAlls (STAll nm k b) =
    let (bs, body) = collectSTAlls b
     in ((nm, k) : bs, body)
collectSTAlls t = ([], t)

emitTy :: HsPrintEnv -> STy -> String
emitTy env = \case
    STVar nm -> emitName nm
    STMatchability -> "Matchability"
    STCon nm -> emitName nm
    STApp f a -> emitTyApp env f ++ " " ++ emitTyAtom env a
    STArr a b -> emitTyApp env a ++ " -> " ++ emitTy env b
    STArrM a b -> emitTyApp env a ++ " -> " ++ emitTy env b
    t@(STAll _ _ _) ->
        let (bs, body) = collectSTAlls t
            fmt (nm, k) = "(" ++ emitName nm ++ " :: " ++ emitKind env k ++ ")"
         in "forall " ++ unwords (map fmt bs) ++ ". " ++ emitTy env body
    STPi Required nm a b -> "foreach (" ++ emitName nm ++ " :: " ++ emitTy env a ++ ") -> " ++ emitTy env b
    STPi Specified nm a b -> "foreach {" ++ emitName nm ++ " :: " ++ emitTy env a ++ "} -> " ++ emitTy env b
    STPi Inferred nm a b -> "foreach {" ++ emitName nm ++ " :: " ++ emitTy env a ++ "} -> " ++ emitTy env b
    STPi Dictionary nm a b -> "foreach (" ++ emitName nm ++ " :: " ++ emitTy env a ++ ") -> " ++ emitTy env b
    STCoArr _ l r b -> "(" ++ emitTy env l ++ " ~ " ++ emitTy env r ++ ") => " ++ emitTy env b
    STCoArrR _ l r b -> "(" ++ emitTy env l ++ " ~ " ++ emitTy env r ++ ") => " ++ emitTy env b
    STExists _ nm k b -> "forall (" ++ emitName nm ++ " :: " ++ emitKind env k ++ "). " ++ emitTy env b
    STPro cname _ [] -> emitName cname
    STPro cname _ fs -> unwords (emitName cname : map (emitTyAtom env) fs)
    STTm e -> emitExprAtom env e
    STCast t _ -> emitTy env t
    STPrim _ -> "Type"

emitTyApp :: HsPrintEnv -> STy -> String
emitTyApp env t = case t of
    STApp f a -> emitTyApp env f ++ " " ++ emitTyAtom env a
    STPro cname _ [] -> emitName cname
    STPro cname _ fs -> unwords (emitName cname : map (emitTyAtom env) fs)
    STVar{} -> emitTy env t
    STCon{} -> emitTy env t
    STMatchability -> "Matchability"
    STTm{} -> emitTy env t
    STCast inner _ -> emitTyApp env inner
    _ -> "(" ++ emitTy env t ++ ")"

emitTyAtom :: HsPrintEnv -> STy -> String
emitTyAtom env t = case t of
    STVar nm -> emitName nm
    STCon nm -> emitName nm
    STMatchability -> "Matchability"
    STPro cname _ [] -> emitName cname
    STTm e -> emitExprAtom env e
    STCast inner _ -> emitTyAtom env inner
    _ -> "(" ++ emitTy env t ++ ")"

emitParam :: HsPrintEnv -> SParam -> String
emitParam env (SParam nm k) = "(" ++ emitName nm ++ " :: " ++ emitKind env k ++ ")"

emitConSlots :: HsPrintEnv -> String -> [SSlot] -> String
emitConSlots _ retTy [] = retTy
emitConSlots env retTy (slot : rest) = case slot of
    SSEx nm k -> "forall (" ++ emitName nm ++ " :: " ++ emitKind env k ++ "). " ++ emitConSlots env retTy rest
    SSEq _ l r -> "(" ++ emitTy env l ++ " ~ " ++ emitTy env r ++ ") => " ++ emitConSlots env retTy rest
    SSEqR l r -> "(" ++ emitTy env l ++ " ~ " ++ emitTy env r ++ ") => " ++ emitConSlots env retTy rest
    SSField f -> emitTyApp env f ++ " -> " ++ emitConSlots env retTy rest
    SSRField nm f -> "foreach (" ++ emitName nm ++ " :: " ++ emitTy env f ++ ") -> " ++ emitConSlots env retTy rest
    SSPrimField _ -> emitConSlots env retTy rest

emitDecl :: HsPrintEnv -> SDecl -> String
emitDecl env (SDataDecl dnm params cons) =
    let header =
            unwords $
                ["data", emitName dnm] ++ map (emitParam env) params ++ ["where"]
        emitCon (SCon cname slots) =
            let (eqs, keptSlots) = gadtParamEqs params slots
                dropIdxs = [i | (i, _, _) <- eqs]
                eqMap = Map.fromList [(pn, rhs) | (_, pn, rhs) <- eqs]
                keptParams = [p | (i, p) <- zip [0 ..] params, i `notElem` dropIdxs]
                retArgs =
                    [ case Map.lookup (emitName pnm) eqMap of
                        Just rhs -> emitTyAtom env rhs
                        Nothing -> emitName pnm
                    | SParam pnm _ <- params
                    ]
                retTy = unwords (emitName dnm : retArgs)
                paramPrefix = case keptParams of
                    [] -> ""
                    ps -> "forall " ++ unwords (map (emitParam env) ps) ++ ". "
             in "    " ++ emitName cname ++ " :: " ++ paramPrefix ++ emitConSlots env retTy keptSlots
     in unlines (header : map emitCon cons)
emitDecl env (SNewDecl dnm params cname repTy) =
    unwords
        ( ["newtype", emitName dnm]
            ++ map (emitParam env) params
            ++ ["=", emitName cname, emitTyAtom env repTy]
        )
        ++ "\n"

-- | Filter constructor pattern binders to runtime fields (dropping @SSEx@, @SSEq@, @SSEqR@).
filterTermBinders :: [SSlot] -> [Name] -> [String]
filterTermBinders [] _ = []
filterTermBinders (slot : slots) (b : bs) = case slot of
    SSEx{} -> filterTermBinders slots bs
    SSEq{} -> filterTermBinders slots bs
    SSEqR{} -> filterTermBinders slots bs
    SSField{} -> emitName b : filterTermBinders slots bs
    SSRField{} -> emitName b : filterTermBinders slots bs
    SSPrimField{} -> emitName b : filterTermBinders slots bs
filterTermBinders _ [] = []

isAbsurdExpr :: SExpr -> Bool
isAbsurdExpr (SEAbsurd _ _) = True
isAbsurdExpr (SECast e _) = isAbsurdExpr e
isAbsurdExpr (SECastR e _) = isAbsurdExpr e
isAbsurdExpr _ = False

emitConArg :: HsPrintEnv -> SConArg -> Maybe String
emitConArg env = \case
    SArgTy t -> Just ("@" ++ emitTyAtom env t)
    SArgCo _ -> Nothing
    SArgRCo _ -> Nothing
    SArgTm e -> Just (emitExprAtom env e)

emitExpr :: HsPrintEnv -> Int -> SExpr -> String
emitExpr env ind = \case
    SEVar nm -> emitName nm
    SEMatch Matchable -> "Matchable"
    SEMatch Unmatchable -> "Unmatchable"
    SELam nm a b -> "(\\" ++ "(" ++ emitName nm ++ " :: " ++ emitTy env a ++ ") -> " ++ emitExpr env ind b ++ ")"
    SELamR _ nm a b -> "(\\" ++ "(" ++ emitName nm ++ " :: " ++ emitTy env a ++ ") -> " ++ emitExpr env ind b ++ ")"
    SEApp f a -> emitExprApp env ind f ++ " " ++ emitExprAtom env a
    SETLam _ _ b -> emitExpr env ind b
    SETApp e t -> emitExprApp env ind e ++ " @" ++ emitTyAtom env t
    SECoLam _ _ _ b -> emitExpr env ind b
    SECoLamR _ _ _ b -> emitExpr env ind b
    SECoApp e _ -> emitExpr env ind e
    SECoAppR e _ -> emitExpr env ind e
    SECast e _ -> emitExpr env ind e
    SECastR e _ -> emitExpr env ind e
    SECon cname ts args ->
        let dropIdxs = Map.findWithDefault [] (emitName cname) (hpeConDropParams env)
            keptTs = [t | (i, t) <- zip [0 ..] ts, i `notElem` dropIdxs]
            tyParts = map (\t -> "@" ++ emitTyAtom env t) keptTs
            argParts = [s | Just s <- map (emitConArg env) args]
         in unwords (emitName cname : tyParts ++ argParts)
    SENewWrap nm _ e ->
        let conNm = Map.findWithDefault (emitName nm) (emitName nm) (hpeNewCon env)
         in conNm ++ " " ++ emitExprAtom env e
    SENewUnwrap nm _ e ->
        let conNm = Map.findWithDefault (emitName nm) (emitName nm) (hpeNewCon env)
         in "((\\(" ++ conNm ++ " dh_un) -> dh_un) " ++ emitExprAtom env e ++ ")"
    SECase scrut scrutTy resTy alts ->
        let liveAlts = [alt | alt@(SAlt _ _ body) <- alts, not (isAbsurdExpr body)]
            scrutStr = case scrut of
                SEVar nm -> emitName nm
                _ -> "(" ++ emitExpr env ind scrut ++ " :: " ++ emitTy env scrutTy ++ ")"
            resAnn = " :: " ++ emitTy env resTy
         in case liveAlts of
                [] -> "((case " ++ scrutStr ++ " of {})" ++ resAnn ++ ")"
                _ ->
                    let pad = replicate (ind + 4) ' '
                        emitAlt (SAlt cname bs body) =
                            let patBinders = case Map.lookup (emitName cname) (hpeConSlots env) of
                                    Just slots -> filterTermBinders slots bs
                                    Nothing -> map emitName bs
                                pat = unwords (emitName cname : patBinders)
                             in pad ++ pat ++ " -> " ++ emitExpr env (ind + 4) body
                     in "((case " ++ scrutStr ++ " of\n" ++ intercalate "\n" (map emitAlt liveAlts) ++ ")" ++ resAnn ++ ")"
    SECaseR scrut scrutTy _ alts ->
        let liveAlts = [alt | alt@(SAltR _ _ _ body) <- alts, not (isAbsurdExpr body)]
            scrutStr = case scrut of
                SEVar nm -> emitName nm
                _ -> "(" ++ emitExpr env ind scrut ++ " :: " ++ emitTy env scrutTy ++ ")"
         in case liveAlts of
                [] -> "case " ++ scrutStr ++ " of {}"
                _ ->
                    let pad = replicate (ind + 4) ' '
                        emitAltR (SAltR cname bs _ body) =
                            let pat = unwords (emitName cname : map emitName bs)
                             in pad ++ pat ++ " -> " ++ emitExpr env (ind + 4) body
                     in "case " ++ scrutStr ++ " of\n" ++ intercalate "\n" (map emitAltR liveAlts)
    SELet nm a e1 e2 ->
        "(let " ++ emitName nm ++ " :: " ++ emitTy env a ++ "; " ++ emitName nm ++ " = " ++ emitExpr env ind e1 ++ " in " ++ emitExpr env ind e2 ++ ")"
    SEFix nm a b ->
        "(let " ++ emitName nm ++ " :: " ++ emitTy env a ++ "; " ++ emitName nm ++ " = " ++ emitExpr env ind b ++ " in " ++ emitName nm ++ ")"
    SEPack _ _ e -> emitExpr env ind e
    SEUnpack _ xnm _ p _ body ->
        "(let " ++ emitName xnm ++ " = " ++ emitExpr env ind p ++ " in " ++ emitExpr env ind body ++ ")"
    SEAbsurd _ _ -> "case () of {}"
    SELit _ -> "()"

emitExprApp :: HsPrintEnv -> Int -> SExpr -> String
emitExprApp env ind e = case e of
    SEVar nm -> emitName nm
    SEApp f a -> emitExprApp env ind f ++ " " ++ emitExprAtom env a
    SETApp f t -> emitExprApp env ind f ++ " @" ++ emitTyAtom env t
    SECoApp f _ -> emitExprApp env ind f
    SECoAppR f _ -> emitExprApp env ind f
    SECast f _ -> emitExprApp env ind f
    SECastR f _ -> emitExprApp env ind f
    SECon cname [] [] -> emitName cname
    _ -> "(" ++ emitExpr env ind e ++ ")"

emitExprAtom :: HsPrintEnv -> SExpr -> String
emitExprAtom env e = case e of
    SEVar nm -> emitName nm
    SEMatch Matchable -> "Matchable"
    SEMatch Unmatchable -> "Unmatchable"
    SECon cname [] [] -> emitName cname
    SECast inner _ -> emitExprAtom env inner
    SECastR inner _ -> emitExprAtom env inner
    SECoApp inner _ -> emitExprAtom env inner
    SECoAppR inner _ -> emitExprAtom env inner
    _ -> "(" ++ emitExpr env 0 e ++ ")"

-- | Peel top-level @SEFix@, @SETLam@, @SELam@, and @SELamR@ into top-level equation binders.
peelTopBinders :: String -> SExpr -> ([String], SExpr)
peelTopBinders fnName = \case
    SEFix nm _ body | emitName nm == fnName -> peelTopBinders fnName body
    SETLam _ _ body -> peelTopBinders fnName body
    SELam nm _ body ->
        let (bs, rest) = peelTopBinders fnName body
         in (emitName nm : bs, rest)
    SELamR _ nm _ body ->
        let (bs, rest) = peelTopBinders fnName body
         in (emitName nm : bs, rest)
    SECoLam _ _ _ body -> peelTopBinders fnName body
    SECoLamR _ _ _ body -> peelTopBinders fnName body
    other -> ([], other)

emitDef :: HsPrintEnv -> SDef -> String
emitDef env = \case
    SDefOpaque nm ty body -> emitTopBinding env (emitName nm) ty body
    SDefTransparent nm _ ty body -> emitTopBinding env (emitName nm) ty body
    SDefAssumed nm ty ->
        let fn = emitName nm
         in fn ++ " :: " ++ emitTy env ty ++ "\n" ++ fn ++ " = " ++ fn ++ "\n"

emitTopBinding :: HsPrintEnv -> String -> STy -> SExpr -> String
emitTopBinding env fn ty body =
    let (args, rhs) = peelTopBinders fn body
        lhs = unwords (fn : args)
        sigLine = fn ++ " :: " ++ emitTy env ty
        defLine = lhs ++ " = " ++ emitExpr env 4 rhs
     in sigLine ++ "\n" ++ defLine ++ "\n"

-- | Print a parsed 'SProgram' as a standalone @-XDependentTypes@ Haskell module.
emitHaskellModule :: String -> String -> SProgram -> String
emitHaskellModule modName entryName (SProgram decls defs entry) =
    let env = buildPrintEnv decls
        header =
            unlines
                [ "{-# LANGUAGE AllowAmbiguousTypes #-}"
                , "{-# LANGUAGE DependentTypes #-}"
                , "{-# LANGUAGE EmptyCase #-}"
                , "{-# LANGUAGE GADTs #-}"
                , "{-# LANGUAGE ImpredicativeTypes #-}"
                , "{-# LANGUAGE KindSignatures #-}"
                , "{-# LANGUAGE RankNTypes #-}"
                , "{-# LANGUAGE ScopedTypeVariables #-}"
                , "{-# LANGUAGE TypeApplications #-}"
                , "{-# LANGUAGE TypeOperators #-}"
                , "{-# OPTIONS_GHC -Werror=incomplete-patterns #-}"
                , ""
                , "module " ++ modName ++ " where"
                , ""
                , "import Data.Kind (Type)"
                , "import Data.Type.Equality (type (~))"
                , "import Prelude ()"
                ]
        declBlocks = map (emitDecl env) decls
        defBlocks = map (emitDef env) defs
        entryBlock = entryName ++ " = " ++ emitExpr env 4 entry ++ "\n"
     in intercalate "\n" (header : declBlocks ++ defBlocks ++ [entryBlock])
