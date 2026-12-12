{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Host-side Dependent Haskell (@-XDependentTypes@) pretty-printer for
differential testing and native GHC compilation of @.dhs@ files.

This module lives strictly outside the kernel trusted computing base. It
prints a parsed 'ParsedFile' ('SModule' or 'SProgram') as standalone
@-XDependentTypes@ Haskell by:

  * erasing explicit Core coercion witnesses (@SECast e _ -> e@, omitting
    @SECoLam@ / @SECoApp@ and constructor coercion arguments),
  * dropping @SEAbsurd@ case alternatives so @dependent-ghc@ with
    @-Werror=incomplete-patterns@ must independently prove unreachability,
  * peeling top-level @SEFix@ and leading lambda binders into idiomatic
    top-level definitions so @dependent-ghc@ synthesizes @SourceTable@s for
    transparent functions,
  * emitting informative @-- ASSUMED:@ comments and runtime @error@ stubs
    naming the binding, module, and type for every @assume@ declaration,
  * printing @SENewWrap@ / @SENewUnwrap@ (and bare @SRCoNew@ casts) via the
    declared newtype constructor.
-}
module DHCoreHost.SurfaceHs (
    emitHaskellModule,
    emitHaskellFile,
) where

import DHCore.Dep.Family.Pattern (FamilyMode (..))
import DHCore.Dep.Prim (PrimLit (..), PrimTy (..), Signed (..), UnliftedRep (..))
import DHCore.Dep.Prim.Internal (Bits32 (..), Bits64 (..), CodePoint (..))
import DHCore.Dep.Surface (
    Name,
    ParsedFile (..),
    SAlt (..),
    SAltR (..),
    SCon (..),
    SConArg (..),
    SDecl (..),
    SDef (..),
    SExpr (..),
    SFamilyPat (..),
    SFamilyRule (..),
    SKind (..),
    SLitAlt (..),
    SModule (..),
    SParam (..),
    SProgram (..),
    SRCo (..),
    SSlot (..),
    STy (..),
 )
import DHCore.Dep.Syntax (IntWidth (..), MatchFlag (..), RetVis (..))
import DHCoreHost.Surface (binaryToInteger, unpackName)
import Data.Char (chr)
import Data.List (intercalate, isInfixOf, union)
import qualified Data.Map.Strict as Map
import Data.Maybe (maybeToList)
import qualified Data.Set as Set
import GHC.Float (castWord32ToFloat, castWord64ToDouble)

-- | Lookup metadata extracted from surface declarations for Haskell printing.
data HsPrintEnv = HsPrintEnv
    { hpeModName :: !String
    , hpeConSlots :: !(Map.Map String [SSlot])
    , hpeDataCons :: !(Map.Map String [SCon])
    , hpeConDropParams :: !(Map.Map String [Int])
    , hpeConKeptParamCount :: !(Map.Map String Int)
    , hpeNewCon :: !(Map.Map String String)
    }

emitName :: Name -> String
emitName = unpackName

freeInKind :: String -> SKind -> Bool
freeInKind target = \case
    SKType -> False
    SKUnboxed _ -> False
    SKTy ty -> freeInTy target ty
    SKFun _ nm k1 k2 -> freeInKind target k1 || (emitName nm /= target && freeInKind target k2)
    SKFunTy mf nm k1 k2 -> freeInTy target mf || freeInKind target k1 || (emitName nm /= target && freeInKind target k2)
    SKCoFun mnm l r k -> freeInTy target l || freeInTy target r || (fmap emitName mnm /= Just target && freeInKind target k)

freeInTy :: String -> STy -> Bool
freeInTy target = \case
    STVar nm -> emitName nm == target
    STMatchability -> False
    STMultiplicity -> False
    STMultOne -> False
    STMultMany -> False
    STMultMul p q -> freeInTy target p || freeInTy target q
    STCon _ -> False
    STPrim _ -> False
    STSolo field -> freeInTy target field
    STApp f a -> freeInTy target f || freeInTy target a
    STArr a b -> freeInTy target a || freeInTy target b
    STArrM a b -> freeInTy target a || freeInTy target b
    STArrFlag mf a b -> freeInTy target mf || freeInTy target a || freeInTy target b
    STArrMult mp a b -> freeInTy target mp || freeInTy target a || freeInTy target b
    STArrFlagMult mf mp a b -> freeInTy target mf || freeInTy target mp || freeInTy target a || freeInTy target b
    STAll nm k b -> freeInKind target k || (emitName nm /= target && freeInTy target b)
    STAllFlag mf nm k b -> freeInTy target mf || freeInKind target k || (emitName nm /= target && freeInTy target b)
    STPi _ nm a b -> freeInTy target a || (emitName nm /= target && freeInTy target b)
    STPiMult _ mp nm a b -> freeInTy target mp || freeInTy target a || (emitName nm /= target && freeInTy target b)
    STCoArr _ l r b -> freeInTy target l || freeInTy target r || freeInTy target b
    STCoArrR _ l r b -> freeInTy target l || freeInTy target r || freeInTy target b
    STExists _ nm k b -> freeInKind target k || (emitName nm /= target && freeInTy target b)
    STFam _ args -> any (freeInTy target) args
    STHidden _ -> True
    STCApp _ _ -> True
    STPro _ ts fs -> any (freeInTy target) ts || any (freeInTy target) fs
    STTm _ -> True
    STCast t _ -> freeInTy target t

freeInSlots :: String -> [SSlot] -> Bool
freeInSlots _ [] = False
freeInSlots target (slot : rest) = case slot of
    SSEx nm k -> freeInKind target k || (emitName nm /= target && freeInSlots target rest)
    SSEq _ l r -> freeInTy target l || freeInTy target r || freeInSlots target rest
    SSEqR l r -> freeInTy target l || freeInTy target r || freeInSlots target rest
    SSField mp f -> freeInTy target mp || freeInTy target f || freeInSlots target rest
    SSRField mp nm f -> freeInTy target mp || freeInTy target f || (emitName nm /= target && freeInSlots target rest)
    SSPrimField _ -> freeInSlots target rest

paramUsedInLaterParamKinds :: Int -> String -> [SParam] -> Bool
paramUsedInLaterParamKinds idx nm params =
    any (\(SParam _ k) -> freeInKind nm k) (drop (idx + 1) params)

{- | Extract GADT return-index equations @p ~ rhs@ matching datatype parameters
when eliminating @p@ from the constructor's leading @forall@ does not leave @p@
free in @rhs@, later parameter kinds, or other constructor slots.
-}
gadtParamEqs :: [SParam] -> [SSlot] -> ([(Int, String, STy)], [SSlot])
gadtParamEqs params slots =
    let paramIndex = zip [0 ..] [emitName pnm | SParam pnm _ <- params]
        findParam nm = [i | (i, pn) <- paramIndex, pn == nm]
        canDrop i pn rhs priorSlots restSlots =
            not (freeInTy pn rhs)
                && not (paramUsedInLaterParamKinds i pn params)
                && not (freeInSlots pn priorSlots)
                && not (freeInSlots pn restSlots)
        go _ _ [] = ([], [])
        go seen prior (s : rest) = case s of
            SSEq _ (STVar p) rhs
                | let pn = emitName p
                , i : _ <- findParam pn
                , i `notElem` seen
                , canDrop i pn rhs prior rest ->
                    let (eqs, kept) = go (i : seen) prior rest
                     in ((i, pn, rhs) : eqs, kept)
            SSEq _ lhs (STVar p)
                | let pn = emitName p
                , i : _ <- findParam pn
                , i `notElem` seen
                , canDrop i pn lhs prior rest ->
                    let (eqs, kept) = go (i : seen) prior rest
                     in ((i, pn, lhs) : eqs, kept)
            _ ->
                let (eqs, kept) = go seen (prior ++ [s]) rest
                 in (eqs, s : kept)
     in go [] [] slots

buildPrintEnv :: String -> [SDecl] -> HsPrintEnv
buildPrintEnv modName decls =
    HsPrintEnv
        { hpeModName = modName
        , hpeConSlots = Map.fromList [(unpackName cnm, slots) | SDataDecl _ _ cons <- decls, SCon cnm slots <- cons]
        , hpeDataCons = Map.fromList [(unpackName dnm, cons) | SDataDecl dnm _ cons <- decls]
        , hpeConDropParams =
            Map.fromList
                [ (unpackName cnm, [i | (i, _, _) <- fst (gadtParamEqs params slots)])
                | SDataDecl _ params cons <- decls
                , SCon cnm slots <- cons
                ]
        , hpeConKeptParamCount =
            Map.fromList
                [ (unpackName cnm, length params - length (fst (gadtParamEqs params slots)))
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

--------------------------------------------------------------------------------
-- Feature usage scan for minimal pragmas and imports
--------------------------------------------------------------------------------

data UsageFlags = UsageFlags
    { ufAssumed :: !Bool
    , ufPrims :: !Bool
    , ufFamily :: !Bool
    , ufMatchability :: !Bool
    , ufLinear :: !Bool
    , ufIntWidths :: ![IntWidth]
    , ufUnboxedTuples :: !Bool
    }

instance Semigroup UsageFlags where
    UsageFlags a1 p1 f1 m1 l1 w1 s1 <> UsageFlags a2 p2 f2 m2 l2 w2 s2 =
        UsageFlags (a1 || a2) (p1 || p2) (f1 || f2) (m1 || m2) (l1 || l2) (w1 `union` w2) (s1 || s2)

instance Monoid UsageFlags where
    mempty = UsageFlags False False False False False [] False

usePrims, useFamily, useMatchability, useAssumed, useLinear, useUnboxedTuples :: UsageFlags
usePrims = mempty{ufPrims = True}
useFamily = mempty{ufFamily = True}
useMatchability = mempty{ufMatchability = True}
useAssumed = mempty{ufAssumed = True}
useLinear = mempty{ufLinear = True}
useUnboxedTuples = mempty{ufUnboxedTuples = True}

scanMult :: STy -> UsageFlags
scanMult STMultMany = mempty
scanMult mp = useLinear <> scanTy mp

scanKind :: SKind -> UsageFlags
scanKind = \case
    SKType -> mempty
    SKUnboxed _ -> usePrims
    SKTy ty -> scanTy ty
    SKFun _ _ k1 k2 -> scanKind k1 <> scanKind k2
    SKFunTy _ _ k1 k2 -> scanKind k1 <> scanKind k2
    SKCoFun _ l r k -> scanTy l <> scanTy r <> scanKind k

scanSlot :: SSlot -> UsageFlags
scanSlot = \case
    SSEx _ k -> scanKind k
    SSEq _ l r -> scanTy l <> scanTy r
    SSEqR l r -> scanTy l <> scanTy r
    SSField mp f -> scanMult mp <> scanTy f
    SSRField mp _ f -> scanMult mp <> scanTy f
    SSPrimField _ -> usePrims

scanDecl :: SDecl -> UsageFlags
scanDecl = \case
    SDataDecl _ ps cons ->
        foldMap (\(SParam _ k) -> scanKind k) ps
            <> foldMap (\(SCon _ ss) -> foldMap scanSlot ss) cons
    SNewDecl _ ps _ rep ->
        foldMap (\(SParam _ k) -> scanKind k) ps <> scanTy rep
    SFamilyDecl _ ps _ rules ->
        useFamily
            <> foldMap (\(SParam _ k) -> scanKind k) ps
            <> foldMap (\(SFamilyRule bs _ rhs) -> foldMap (\(SParam _ k) -> scanKind k) bs <> scanTy rhs) rules

scanTy :: STy -> UsageFlags
scanTy = \case
    STVar _ -> mempty
    STMatchability -> useMatchability
    STMultiplicity -> useLinear
    STMultOne -> useLinear
    STMultMany -> useLinear
    STMultMul p q -> useLinear <> scanTy p <> scanTy q
    STCon _ -> mempty
    STPrim PUnit -> useUnboxedTuples
    STPrim _ -> usePrims
    STSolo field -> useUnboxedTuples <> scanTy field
    STApp f a -> scanTy f <> scanTy a
    STArr a b -> scanTy a <> scanTy b
    STArrM a b -> scanTy a <> scanTy b
    STArrFlag _ a b -> scanTy a <> scanTy b
    STArrMult mp a b -> scanMult mp <> scanTy a <> scanTy b
    STArrFlagMult _ mp a b -> scanMult mp <> scanTy a <> scanTy b
    STAll _ k b -> scanKind k <> scanTy b
    STAllFlag _ _ k b -> scanKind k <> scanTy b
    STPi _ _ a b -> scanTy a <> scanTy b
    STPiMult _ mp _ a b -> scanMult mp <> scanTy a <> scanTy b
    STCoArr _ l r b -> scanTy l <> scanTy r <> scanTy b
    STCoArrR _ l r b -> scanTy l <> scanTy r <> scanTy b
    STExists _ _ k b -> scanKind k <> scanTy b
    STFam _ args -> useFamily <> foldMap scanTy args
    STHidden e -> scanExpr e
    STCApp f _ -> scanTy f
    STPro _ ts fs -> foldMap scanTy ts <> foldMap scanTy fs
    STTm e -> scanExpr e
    STCast t _ -> scanTy t

scanConArg :: SConArg -> UsageFlags
scanConArg = \case
    SArgTy t -> scanTy t
    SArgCo _ -> mempty
    SArgRCo _ -> mempty
    SArgTm e -> scanExpr e

scanExpr :: SExpr -> UsageFlags
scanExpr = \case
    SEVar _ -> mempty
    SEMatch _ -> useMatchability
    SEMultOne -> useLinear
    SEMultMany -> useLinear
    SEMultMul e1 e2 -> useLinear <> scanExpr e1 <> scanExpr e2
    SELit LUnit -> useUnboxedTuples
    SELit _ -> usePrims
    SELam mp _ a b -> scanMult mp <> scanTy a <> scanExpr b
    SELamR _ mp _ a b -> scanMult mp <> scanTy a <> scanExpr b
    SESolo field -> useUnboxedTuples <> scanExpr field
    SECaseSolo producer arm -> useUnboxedTuples <> scanExpr producer <> scanExpr arm
    SEIntAdd w left right -> usePrims{ufIntWidths = [w]} <> scanExpr left <> scanExpr right
    SEApp f a -> scanExpr f <> scanExpr a
    SETLam _ k b -> scanKind k <> scanExpr b
    SETApp e t -> scanExpr e <> scanTy t
    SECoLam _ l r b -> scanTy l <> scanTy r <> scanExpr b
    SECoLamR _ l r b -> scanTy l <> scanTy r <> scanExpr b
    SECoApp e _ -> scanExpr e
    SECoAppR e _ -> scanExpr e
    SECast e _ -> scanExpr e
    SECastR e _ -> scanExpr e
    SESubMult e _ -> useLinear <> scanExpr e
    SECon _ ts args -> foldMap scanTy ts <> foldMap scanConArg args
    SENewWrap _ ts e -> foldMap scanTy ts <> scanExpr e
    SENewUnwrap _ ts e -> foldMap scanTy ts <> scanExpr e
    SECase q s st rt alts -> scanMult q <> scanExpr s <> scanTy st <> scanTy rt <> foldMap (\(SAlt _ _ b) -> scanExpr b) alts
    SECaseR q s st rt alts -> scanMult q <> scanExpr s <> scanTy st <> scanTy rt <> foldMap (\(SAltR _ _ _ b) -> scanExpr b) alts
    SECaseRaw _ q s rt alts -> scanMult q <> scanExpr s <> scanTy rt <> foldMap scanExpr alts
    SECaseRRaw _ q idx s _ rt alts -> scanMult q <> scanTy idx <> scanExpr s <> scanTy rt <> foldMap scanExpr alts
    SECaseMatch s rt m u -> useMatchability <> scanExpr s <> scanTy rt <> scanExpr m <> scanExpr u
    SECaseLit s rt alts _ d -> usePrims <> scanExpr s <> scanTy rt <> foldMap (\(SLitAlt _ _ b) -> scanExpr b) alts <> scanExpr d
    SELet mp _ a e1 e2 -> scanMult mp <> scanTy a <> scanExpr e1 <> scanExpr e2
    SEFix _ a b -> scanTy a <> scanExpr b
    SEPack sch w e -> scanTy sch <> scanTy w <> scanExpr e
    SEUnpack q _ _ sch p rt b -> scanMult q <> scanTy sch <> scanExpr p <> scanTy rt <> scanExpr b
    SEUnpackPack q _ _ sch w p b -> scanMult q <> scanTy sch <> scanTy w <> scanExpr p <> scanExpr b
    SEUnpackCase _ sch p rt arms -> scanTy sch <> scanExpr p <> scanTy rt <> foldMap scanExpr arms
    SEUnpackNested _ _ sch p rt arms -> scanTy sch <> scanExpr p <> scanTy rt <> foldMap scanExpr arms
    SEPrivateField sch o c -> scanTy sch <> scanExpr o <> scanExpr c
    SEObservedCase _ _ sch o c rt arms -> scanTy sch <> scanExpr o <> scanExpr c <> scanTy rt <> foldMap scanExpr arms
    SEObservedField sch c t -> scanTy sch <> scanExpr c <> scanExpr t
    SEAbsurd r _ -> scanTy r

scanDef :: SDef -> UsageFlags
scanDef = \case
    SDefOpaque _ ty b -> scanTy ty <> scanExpr b
    SDefTransparent _ _ ty b -> scanTy ty <> scanExpr b
    SDefAssumed _ ty -> useAssumed <> scanTy ty

--------------------------------------------------------------------------------
-- Primitive, kind, type, and declaration printers
--------------------------------------------------------------------------------

emitRep :: UnliftedRep -> String
emitRep = \case
    IntRep -> "'IntRep"
    WordRep -> "'WordRep"
    FloatRep -> "'FloatRep"
    DoubleRep -> "'DoubleRep"
    BoxedUnliftedRep -> "'BoxedRep 'Unlifted"
    LiftedSoloRep -> "'TupleRep '[ 'BoxedRep 'Lifted]"
    ZeroBitRep -> "'TupleRep '[]"

emitPrimTy :: PrimTy -> String
emitPrimTy = \case
    PInt -> "Int#"
    PChar -> "Char#"
    PWord -> "Word#"
    PFloat -> "Float#"
    PDouble -> "Double#"
    PByteArray -> "ByteArray#"
    PUnit -> "(# #)"

emitPrimLit :: PrimLit -> String
emitPrimLit = \case
    LInt (Nonnegative b) -> show (binaryToInteger b) ++ "#"
    LInt (Negative b) -> "(" ++ show (-(binaryToInteger b + 1)) ++ "#)"
    LWord b -> show (binaryToInteger b) ++ "##"
    LChar (CodePoint b) -> show (chr (fromIntegral (binaryToInteger b))) ++ "#"
    LFloat (Bits32 b) -> show (castWord32ToFloat (fromIntegral (binaryToInteger b))) ++ "#"
    LDouble (Bits64 b) -> show (castWord64ToDouble (fromIntegral (binaryToInteger b))) ++ "##"
    LBigNat b -> "error \"BigNat# literal " ++ show (binaryToInteger b) ++ "\""
    LUnit -> "(# #)"

emitKind :: HsPrintEnv -> SKind -> String
emitKind _ SKType = "Type"
emitKind _ (SKUnboxed rep) = "TYPE (" ++ emitRep rep ++ ")"
emitKind env (SKTy ty) = emitTy env ty
emitKind env (SKFun _ nm k1 k2)
    | null (emitName nm) || emitName nm == "_" = emitKindAtom env k1 ++ " -> " ++ emitKind env k2
    | otherwise = "foreach (" ++ emitName nm ++ " :: " ++ emitKind env k1 ++ ") -> " ++ emitKind env k2
emitKind env (SKFunTy _ nm k1 k2)
    | null (emitName nm) || emitName nm == "_" = emitKindAtom env k1 ++ " -> " ++ emitKind env k2
    | otherwise = "foreach (" ++ emitName nm ++ " :: " ++ emitKind env k1 ++ ") -> " ++ emitKind env k2
emitKind env (SKCoFun _ l r k) = "(" ++ emitTy env l ++ " ~ " ++ emitTy env r ++ ") => " ++ emitKind env k

emitKindAtom :: HsPrintEnv -> SKind -> String
emitKindAtom env k = case k of
    SKType -> "Type"
    SKUnboxed rep -> "(TYPE (" ++ emitRep rep ++ "))"
    SKTy ty -> emitTyAtom env ty
    SKFun{} -> "(" ++ emitKind env k ++ ")"
    SKFunTy{} -> "(" ++ emitKind env k ++ ")"
    SKCoFun{} -> "(" ++ emitKind env k ++ ")"

{- | Collect consecutive leading 'STAll' / 'STAllFlag' binders into one Haskell
@forall@ block so @ScopedTypeVariables@ brings every bound type variable into scope.
-}
collectSTAlls :: STy -> ([(Name, SKind)], STy)
collectSTAlls (STAll nm k b) =
    let (bs, body) = collectSTAlls b
     in ((nm, k) : bs, body)
collectSTAlls (STAllFlag _ nm k b) =
    let (bs, body) = collectSTAlls b
     in ((nm, k) : bs, body)
collectSTAlls t = ([], t)

emitMultSuffix :: HsPrintEnv -> STy -> String
emitMultSuffix _ STMultMany = ""
emitMultSuffix _ STMultOne = " %1"
emitMultSuffix env mp = " %" ++ emitTyAtom env mp

emitTy :: HsPrintEnv -> STy -> String
emitTy env = \case
    STVar nm -> emitName nm
    STMatchability -> "Matchability"
    STMultiplicity -> "Multiplicity"
    STMultOne -> "'One"
    STMultMany -> "'Many"
    STMultMul p q -> "MultMul " ++ emitTyAtom env p ++ " " ++ emitTyAtom env q
    STCon nm -> emitName nm
    STPrim p -> emitPrimTy p
    STSolo field -> "(# " ++ emitTy env field ++ " #)"
    STApp f a -> emitTyApp env f ++ " " ++ emitTyAtom env a
    STArr a b -> emitTyApp env a ++ " -> " ++ emitTy env b
    STArrM a b -> emitTyApp env a ++ " -> " ++ emitTy env b
    STArrFlag _ a b -> emitTyApp env a ++ " -> " ++ emitTy env b
    STArrMult mp a b -> emitTyApp env a ++ emitMultSuffix env mp ++ " -> " ++ emitTy env b
    STArrFlagMult _ mp a b -> emitTyApp env a ++ emitMultSuffix env mp ++ " -> " ++ emitTy env b
    t@(STAll _ _ _) -> emitForall env t
    t@(STAllFlag _ _ _ _) -> emitForall env t
    STPi Required nm a b -> "foreach (" ++ emitName nm ++ " :: " ++ emitTy env a ++ ") -> " ++ emitTy env b
    STPi Specified nm a b -> "foreach {" ++ emitName nm ++ " :: " ++ emitTy env a ++ "} -> " ++ emitTy env b
    STPi Inferred nm a b -> "foreach {" ++ emitName nm ++ " :: " ++ emitTy env a ++ "} -> " ++ emitTy env b
    STPi Dictionary nm a b -> "foreach (" ++ emitName nm ++ " :: " ++ emitTy env a ++ ") -> " ++ emitTy env b
    STPiMult Required _ nm a b -> "foreach (" ++ emitName nm ++ " :: " ++ emitTy env a ++ ") -> " ++ emitTy env b
    STPiMult Specified _ nm a b -> "foreach {" ++ emitName nm ++ " :: " ++ emitTy env a ++ "} -> " ++ emitTy env b
    STPiMult Inferred _ nm a b -> "foreach {" ++ emitName nm ++ " :: " ++ emitTy env a ++ "} -> " ++ emitTy env b
    STPiMult Dictionary _ nm a b -> "foreach (" ++ emitName nm ++ " :: " ++ emitTy env a ++ ") -> " ++ emitTy env b
    STCoArr _ l r b -> "(" ++ emitTy env l ++ " ~ " ++ emitTy env r ++ ") => " ++ emitTy env b
    STCoArrR _ l r b -> "(" ++ emitTy env l ++ " ~ " ++ emitTy env r ++ ") => " ++ emitTy env b
    STExists _ nm k b -> "forall (" ++ emitName nm ++ " :: " ++ emitKind env k ++ "). " ++ emitTy env b
    STFam fname [] -> emitName fname
    STFam fname args -> unwords (emitName fname : map (emitTyAtom env) args)
    STHidden e -> emitExprAtom env e
    STCApp f _ -> emitTy env f
    STPro cname _ [] -> emitName cname
    STPro cname _ fs -> unwords (emitName cname : map (emitTyAtom env) fs)
    STTm e -> emitExprAtom env e
    STCast t _ -> emitTy env t
  where
    emitForall e t =
        let (bs, body) = collectSTAlls t
            fmt (nm, k) = "(" ++ emitName nm ++ " :: " ++ emitKind e k ++ ")"
         in "forall " ++ unwords (map fmt bs) ++ ". " ++ emitTy e body

emitTyApp :: HsPrintEnv -> STy -> String
emitTyApp env t = case t of
    STApp f a -> emitTyApp env f ++ " " ++ emitTyAtom env a
    STPro cname _ [] -> emitName cname
    STPro cname _ fs -> unwords (emitName cname : map (emitTyAtom env) fs)
    STFam fname [] -> emitName fname
    STFam fname args -> unwords (emitName fname : map (emitTyAtom env) args)
    STVar{} -> emitTy env t
    STCon{} -> emitTy env t
    STPrim p -> emitPrimTy p
    STMatchability -> "Matchability"
    STMultiplicity -> "Multiplicity"
    STMultOne -> "'One"
    STMultMany -> "'Many"
    STTm{} -> emitTy env t
    STHidden{} -> emitTy env t
    STCast inner _ -> emitTyApp env inner
    _ -> "(" ++ emitTy env t ++ ")"

emitTyAtom :: HsPrintEnv -> STy -> String
emitTyAtom env t = case t of
    STVar nm -> emitName nm
    STCon nm -> emitName nm
    STPrim p -> emitPrimTy p
    STMatchability -> "Matchability"
    STMultiplicity -> "Multiplicity"
    STMultOne -> "'One"
    STMultMany -> "'Many"
    STPro cname _ [] -> emitName cname
    STFam fname [] -> emitName fname
    STTm e -> emitExprAtom env e
    STHidden e -> emitExprAtom env e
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
    SSField mp f -> emitTyApp env f ++ emitMultSuffix env mp ++ " -> " ++ emitConSlots env retTy rest
    SSRField _ nm f -> "foreach (" ++ emitName nm ++ " :: " ++ emitTy env f ++ ") -> " ++ emitConSlots env retTy rest
    SSPrimField p -> emitPrimTy p ++ " -> " ++ emitConSlots env retTy rest

-- | Fill capture placeholders in pattern order with the rule's binder names.
emitFamilyPats :: [String] -> [SFamilyPat] -> ([String], [String])
emitFamilyPats names [] = ([], names)
emitFamilyPats names (p : ps) =
    let (s, names1) = emitOnePat names p
        (ss, names2) = emitFamilyPats names1 ps
     in (s : ss, names2)
  where
    emitOnePat (n : ns) SFCapture = (n, ns)
    emitOnePat [] SFCapture = ("_", [])
    emitOnePat ns (SFCon cname subpats) = emitHead ns (emitName cname) subpats
    emitOnePat ns (SFPromoted cname subpats) = emitHead ns ("'" ++ emitName cname) subpats
    emitHead ns name [] = (name, ns)
    emitHead ns name subpats =
        let (subStrs, ns') = emitFamilyPats ns subpats
         in ("(" ++ unwords (name : subStrs) ++ ")", ns')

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
emitDecl env (SFamilyDecl fname params mode rules) =
    let header =
            unwords $
                ["type", "family", emitName fname]
                    ++ map (emitParam env) params
                    ++ ["::", "Type"]
        emitRule prefix (SFamilyRule binds pats rhs) =
            let capNames = [emitName nm | SParam nm _ <- binds]
                (patStrs, _) = emitFamilyPats capNames pats
             in prefix ++ unwords (emitName fname : patStrs) ++ " = " ++ emitTy env rhs
     in case mode of
            OpenEquations ->
                unlines (header : map (emitRule "type instance ") rules)
            ClosedEquations ->
                unlines ((header ++ " where") : map (emitRule "    ") rules)

--------------------------------------------------------------------------------
-- Expression and case-arm printers
--------------------------------------------------------------------------------

-- | Substitute one free surface variable name in a 'SKind', stopping at shadowing binders.
renameFreeSKind :: String -> Name -> SKind -> SKind
renameFreeSKind old new = \case
    SKType -> SKType
    SKUnboxed rep -> SKUnboxed rep
    SKTy ty -> SKTy (renameFreeSTy old new ty)
    SKFun mf nm k1 k2 ->
        SKFun mf nm (renameFreeSKind old new k1) (if emitName nm == old then k2 else renameFreeSKind old new k2)
    SKFunTy mf nm k1 k2 ->
        SKFunTy
            (renameFreeSTy old new mf)
            nm
            (renameFreeSKind old new k1)
            (if emitName nm == old then k2 else renameFreeSKind old new k2)
    SKCoFun mnm l r k ->
        SKCoFun
            mnm
            (renameFreeSTy old new l)
            (renameFreeSTy old new r)
            (if fmap emitName mnm == Just old then k else renameFreeSKind old new k)

-- | Substitute one free surface variable name in a 'STy', stopping at shadowing binders.
renameFreeSTy :: String -> Name -> STy -> STy
renameFreeSTy old new = \case
    STVar nm
        | emitName nm == old -> STVar new
        | otherwise -> STVar nm
    STMatchability -> STMatchability
    STMultiplicity -> STMultiplicity
    STMultOne -> STMultOne
    STMultMany -> STMultMany
    STMultMul p q -> STMultMul (renameFreeSTy old new p) (renameFreeSTy old new q)
    STCon nm -> STCon nm
    STPrim p -> STPrim p
    STSolo field -> STSolo (renameFreeSTy old new field)
    STApp f a -> STApp (renameFreeSTy old new f) (renameFreeSTy old new a)
    STArr a b -> STArr (renameFreeSTy old new a) (renameFreeSTy old new b)
    STArrM a b -> STArrM (renameFreeSTy old new a) (renameFreeSTy old new b)
    STArrFlag mf a b -> STArrFlag (renameFreeSTy old new mf) (renameFreeSTy old new a) (renameFreeSTy old new b)
    STArrMult mp a b -> STArrMult (renameFreeSTy old new mp) (renameFreeSTy old new a) (renameFreeSTy old new b)
    STArrFlagMult mf mp a b -> STArrFlagMult (renameFreeSTy old new mf) (renameFreeSTy old new mp) (renameFreeSTy old new a) (renameFreeSTy old new b)
    STAll nm k b ->
        STAll nm (renameFreeSKind old new k) (if emitName nm == old then b else renameFreeSTy old new b)
    STAllFlag mf nm k b ->
        STAllFlag
            (renameFreeSTy old new mf)
            nm
            (renameFreeSKind old new k)
            (if emitName nm == old then b else renameFreeSTy old new b)
    STPi vis nm a b ->
        STPi vis nm (renameFreeSTy old new a) (if emitName nm == old then b else renameFreeSTy old new b)
    STPiMult vis mp nm a b ->
        STPiMult vis (renameFreeSTy old new mp) nm (renameFreeSTy old new a) (if emitName nm == old then b else renameFreeSTy old new b)
    STCoArr mnm l r b ->
        STCoArr
            mnm
            (renameFreeSTy old new l)
            (renameFreeSTy old new r)
            (if fmap emitName mnm == Just old then b else renameFreeSTy old new b)
    STCoArrR mnm l r b ->
        STCoArrR
            mnm
            (renameFreeSTy old new l)
            (renameFreeSTy old new r)
            (if fmap emitName mnm == Just old then b else renameFreeSTy old new b)
    STExists fl nm k b ->
        STExists fl nm (renameFreeSKind old new k) (if emitName nm == old then b else renameFreeSTy old new b)
    STFam fnm args -> STFam fnm (map (renameFreeSTy old new) args)
    STHidden e -> STHidden (renameFreeSExpr old new e)
    STCApp f c -> STCApp (renameFreeSTy old new f) c
    STPro cnm ts fs -> STPro cnm (map (renameFreeSTy old new) ts) (map (renameFreeSTy old new) fs)
    STTm e -> STTm (renameFreeSExpr old new e)
    STCast t r -> STCast (renameFreeSTy old new t) r

-- | Substitute one free surface variable name in a 'SExpr', stopping at shadowing binders.
renameFreeSExpr :: String -> Name -> SExpr -> SExpr
renameFreeSExpr old new = \case
    SEVar nm
        | emitName nm == old -> SEVar new
        | otherwise -> SEVar nm
    SEMatch mf -> SEMatch mf
    SEMultOne -> SEMultOne
    SEMultMany -> SEMultMany
    SEMultMul e1 e2 -> SEMultMul (renameFreeSExpr old new e1) (renameFreeSExpr old new e2)
    SELit lit -> SELit lit
    SELam mp nm a b ->
        SELam (renameFreeSTy old new mp) nm (renameFreeSTy old new a) (if emitName nm == old then b else renameFreeSExpr old new b)
    SELamR vis mp nm a b ->
        SELamR vis (renameFreeSTy old new mp) nm (renameFreeSTy old new a) (if emitName nm == old then b else renameFreeSExpr old new b)
    SESolo field -> SESolo (renameFreeSExpr old new field)
    SECaseSolo producer arm -> SECaseSolo (renameFreeSExpr old new producer) (renameFreeSExpr old new arm)
    SEIntAdd w left right -> SEIntAdd w (renameFreeSExpr old new left) (renameFreeSExpr old new right)
    SEApp f a -> SEApp (renameFreeSExpr old new f) (renameFreeSExpr old new a)
    SETLam nm k b ->
        SETLam nm (renameFreeSKind old new k) (if emitName nm == old then b else renameFreeSExpr old new b)
    SETApp e t -> SETApp (renameFreeSExpr old new e) (renameFreeSTy old new t)
    SECoLam mnm l r b ->
        SECoLam
            mnm
            (renameFreeSTy old new l)
            (renameFreeSTy old new r)
            (if fmap emitName mnm == Just old then b else renameFreeSExpr old new b)
    SECoLamR mnm l r b ->
        SECoLamR
            mnm
            (renameFreeSTy old new l)
            (renameFreeSTy old new r)
            (if fmap emitName mnm == Just old then b else renameFreeSExpr old new b)
    SECoApp e c -> SECoApp (renameFreeSExpr old new e) c
    SECoAppR e r -> SECoAppR (renameFreeSExpr old new e) r
    SECast e c -> SECast (renameFreeSExpr old new e) c
    SECastR e r -> SECastR (renameFreeSExpr old new e) r
    SESubMult e sc -> SESubMult (renameFreeSExpr old new e) sc
    SECon cnm ts args -> SECon cnm (map (renameFreeSTy old new) ts) (map rnArg args)
      where
        rnArg (SArgTy t) = SArgTy (renameFreeSTy old new t)
        rnArg (SArgCo c) = SArgCo c
        rnArg (SArgRCo r) = SArgRCo r
        rnArg (SArgTm e) = SArgTm (renameFreeSExpr old new e)
    SENewWrap nm ts e -> SENewWrap nm (map (renameFreeSTy old new) ts) (renameFreeSExpr old new e)
    SENewUnwrap nm ts e -> SENewUnwrap nm (map (renameFreeSTy old new) ts) (renameFreeSExpr old new e)
    SECase q s st rt alts ->
        SECase
            (renameFreeSTy old new q)
            (renameFreeSExpr old new s)
            (renameFreeSTy old new st)
            (renameFreeSTy old new rt)
            [ SAlt c bs (if old `elem` map emitName bs then b else renameFreeSExpr old new b)
            | SAlt c bs b <- alts
            ]
    SECaseR q s st rt alts ->
        SECaseR
            (renameFreeSTy old new q)
            (renameFreeSExpr old new s)
            (renameFreeSTy old new st)
            (renameFreeSTy old new rt)
            [ SAltR c bs eqb (if old `elem` (emitName eqb : map emitName bs) then b else renameFreeSExpr old new b)
            | SAltR c bs eqb b <- alts
            ]
    SECaseRaw h q s rt alts ->
        SECaseRaw h (renameFreeSTy old new q) (renameFreeSExpr old new s) (renameFreeSTy old new rt) (map (renameFreeSExpr old new) alts)
    SECaseRRaw h q idx s co rt alts ->
        SECaseRRaw
            h
            (renameFreeSTy old new q)
            (renameFreeSTy old new idx)
            (renameFreeSExpr old new s)
            co
            (renameFreeSTy old new rt)
            (map (renameFreeSExpr old new) alts)
    SECaseMatch s rt m u ->
        SECaseMatch
            (renameFreeSExpr old new s)
            (renameFreeSTy old new rt)
            (renameFreeSExpr old new m)
            (renameFreeSExpr old new u)
    SECaseLit s rt alts dnm db ->
        SECaseLit
            (renameFreeSExpr old new s)
            (renameFreeSTy old new rt)
            [ SLitAlt lit nm (if emitName nm == old then b else renameFreeSExpr old new b)
            | SLitAlt lit nm b <- alts
            ]
            dnm
            (if emitName dnm == old then db else renameFreeSExpr old new db)
    SELet mp nm a e1 e2 ->
        SELet
            (renameFreeSTy old new mp)
            nm
            (renameFreeSTy old new a)
            (renameFreeSExpr old new e1)
            (if emitName nm == old then e2 else renameFreeSExpr old new e2)
    SEFix nm a b ->
        SEFix nm (renameFreeSTy old new a) (if emitName nm == old then b else renameFreeSExpr old new b)
    SEPack sch w e -> SEPack (renameFreeSTy old new sch) (renameFreeSTy old new w) (renameFreeSExpr old new e)
    SEUnpack q wnm xnm sch p rt b ->
        SEUnpack
            (renameFreeSTy old new q)
            wnm
            xnm
            (renameFreeSTy old new sch)
            (renameFreeSExpr old new p)
            (renameFreeSTy old new rt)
            (if old == emitName wnm || old == emitName xnm then b else renameFreeSExpr old new b)
    SEUnpackPack q wnm xnm sch w p b ->
        SEUnpackPack
            (renameFreeSTy old new q)
            wnm
            xnm
            (renameFreeSTy old new sch)
            (renameFreeSTy old new w)
            (renameFreeSExpr old new p)
            (if old == emitName wnm || old == emitName xnm then b else renameFreeSExpr old new b)
    SEUnpackCase wnm sch p rt arms ->
        SEUnpackCase
            wnm
            (renameFreeSTy old new sch)
            (renameFreeSExpr old new p)
            (renameFreeSTy old new rt)
            (if old == emitName wnm then arms else map (renameFreeSExpr old new) arms)
    SEUnpackNested w1 w2 sch p rt arms ->
        SEUnpackNested
            w1
            w2
            (renameFreeSTy old new sch)
            (renameFreeSExpr old new p)
            (renameFreeSTy old new rt)
            (if old == emitName w1 || old == emitName w2 then arms else map (renameFreeSExpr old new) arms)
    SEPrivateField sch o c ->
        SEPrivateField (renameFreeSTy old new sch) (renameFreeSExpr old new o) (renameFreeSExpr old new c)
    SEObservedCase wnm onm sch o c rt arms ->
        SEObservedCase
            wnm
            onm
            (renameFreeSTy old new sch)
            (renameFreeSExpr old new o)
            (renameFreeSExpr old new c)
            (renameFreeSTy old new rt)
            (if old == emitName wnm || old == emitName onm then arms else map (renameFreeSExpr old new) arms)
    SEObservedField sch c t ->
        SEObservedField (renameFreeSTy old new sch) (renameFreeSExpr old new c) (renameFreeSExpr old new t)
    SEAbsurd r c -> SEAbsurd (renameFreeSTy old new r) c

{- | Filter constructor pattern binders to existential @\@tv@ and runtime fields
(dropping @SSEq@ and @SSEqR@), recording any @SSPrimField@ wrappers needed to
turn GHC's raw unboxed pattern variable into DHCore's @Matchability -> PrimTy@
lifted thunk.
-}
filterTermBinders :: Int -> Int -> [SSlot] -> [Name] -> ([String], [(String, String)])
filterTermBinders keptUniversals k0 slots0 bs0 =
    let (ps, ws) = go k0 slots0 bs0
        hasEx = any (\case SSEx{} -> True; _ -> False) slots0
        uniPats = if hasEx then replicate keptUniversals "@_" else []
     in (uniPats ++ ps, ws)
  where
    go _ [] _ = ([], [])
    go k (slot : slots) (b : bs) = case slot of
        SSEx{} ->
            let (ps, ws) = go k slots bs
             in (("@" ++ emitName b) : ps, ws)
        SSEq{} -> go k slots bs
        SSEqR{} -> go k slots bs
        SSField{} ->
            let (ps, ws) = go k slots bs
             in (emitName b : ps, ws)
        SSRField{} ->
            let (ps, ws) = go k slots bs
             in (emitName b : ps, ws)
        SSPrimField{} ->
            let rawNm = "dh_prim_" ++ show k
                (ps, ws) = go (k + 1) slots bs
             in (rawNm : ps, (emitName b, rawNm) : ws)
    go _ _ [] = ([], [])

wrapPrimBindings :: [(String, String)] -> String -> String
wrapPrimBindings [] body = body
wrapPrimBindings ((fnNm, rawNm) : rest) body =
    "(let " ++ fnNm ++ " _ = " ++ rawNm ++ " in " ++ wrapPrimBindings rest body ++ ")"

isAbsurdExpr :: SExpr -> Bool
isAbsurdExpr (SEAbsurd _ _) = True
isAbsurdExpr (SECast e _) = isAbsurdExpr e
isAbsurdExpr (SECastR e _) = isAbsurdExpr e
isAbsurdExpr (SESubMult e _) = isAbsurdExpr e
isAbsurdExpr _ = False

emitConArg :: HsPrintEnv -> SConArg -> Maybe String
emitConArg env = \case
    SArgTy t -> Just ("@" ++ emitTyAtom env t)
    SArgCo _ -> Nothing
    SArgRCo _ -> Nothing
    SArgTm e -> Just (emitExprAtom env e)

-- | Emit one arm of a raw @caseRaw@ expression against a constructor's slots.
emitRawArm :: HsPrintEnv -> Int -> SCon -> SExpr -> Maybe String
emitRawArm env ind (SCon cname slots) arm0 =
    let (pats, primWraps, extraApps, body) = go 0 slots arm0
        hasEx = any (\case SSEx{} -> True; _ -> False) slots
        keptUnis = Map.findWithDefault 0 (emitName cname) (hpeConKeptParamCount env)
        uniPats = if hasEx then replicate keptUnis "@_" else []
     in if isAbsurdExpr body && null extraApps
            then Nothing
            else
                let pad = replicate (ind + 4) ' '
                    pat = unwords (emitName cname : uniPats ++ pats)
                    baseBody = emitExpr env (ind + 4) body
                    appliedBody =
                        if null extraApps
                            then baseBody
                            else "(" ++ baseBody ++ " " ++ unwords extraApps ++ ")"
                 in Just (pad ++ pat ++ " -> " ++ wrapPrimBindings primWraps appliedBody)
  where
    go :: Int -> [SSlot] -> SExpr -> ([String], [(String, String)], [String], SExpr)
    go _ [] expr = ([], [], [], expr)
    go k (slot : rest) expr = case (slot, expr) of
        (SSEx{}, SETLam nm _ inner) ->
            let (ps, ws, apps, body) = go k rest inner
             in (("@" ++ emitName nm) : ps, ws, apps, body)
        (SSEq{}, SECoLam _ _ _ inner) -> go k rest inner
        (SSEqR{}, SECoLamR _ _ _ inner) -> go k rest inner
        (SSField{}, SELam _ nm _ inner) ->
            let (ps, ws, apps, body) = go k rest inner
             in (emitName nm : ps, ws, apps, body)
        (SSField{}, SELamR _ _ nm _ inner) ->
            let (ps, ws, apps, body) = go k rest inner
             in (emitName nm : ps, ws, apps, body)
        (SSRField{}, SELamR _ _ nm _ inner) ->
            let (ps, ws, apps, body) = go k rest inner
             in (emitName nm : ps, ws, apps, body)
        (SSRField{}, SELam _ nm _ inner) ->
            let (ps, ws, apps, body) = go k rest inner
             in (emitName nm : ps, ws, apps, body)
        (SSPrimField{}, SELam _ nm _ inner) ->
            let rawNm = "dh_prim_" ++ show k
                (ps, ws, apps, body) = go (k + 1) rest inner
             in (rawNm : ps, (emitName nm, rawNm) : ws, apps, body)
        (SSEx{}, _) -> go k rest expr
        (SSEq{}, _) -> go k rest expr
        (SSEqR{}, _) -> go k rest expr
        (SSPrimField{}, _) ->
            let rawNm = "dh_prim_" ++ show k
                fnNm = "dh_pfn_" ++ show k
                (ps, ws, apps, body) = go (k + 1) rest expr
             in (rawNm : ps, (fnNm, rawNm) : ws, fnNm : apps, body)
        (SSField{}, _) ->
            let vNm = "dh_arg_" ++ show k
                (ps, ws, apps, body) = go (k + 1) rest expr
             in (vNm : ps, ws, vNm : apps, body)
        (SSRField{}, _) ->
            let vNm = "dh_arg_" ++ show k
                (ps, ws, apps, body) = go (k + 1) rest expr
             in (vNm : ps, ws, vNm : apps, body)

emitRawRArm :: HsPrintEnv -> Int -> SCon -> SExpr -> Maybe String
emitRawRArm env ind (SCon cname slots) arm0 =
    let (pats, extraApps, body) = go 0 slots arm0
     in if isAbsurdExpr body && null extraApps
            then Nothing
            else
                let pad = replicate (ind + 4) ' '
                    pat = unwords (emitName cname : pats)
                    baseBody = emitExpr env (ind + 4) body
                    appliedBody =
                        if null extraApps
                            then baseBody
                            else "(" ++ baseBody ++ " " ++ unwords extraApps ++ ")"
                 in Just (pad ++ pat ++ " -> " ++ appliedBody)
  where
    peelRefEq (SECoLam _ _ _ inner) = inner
    peelRefEq e = e
    go :: Int -> [SSlot] -> SExpr -> ([String], [String], SExpr)
    go _ [] expr = ([], [], peelRefEq expr)
    go k (_ : rest) (SELamR _ _ nm _ inner) =
        let (ps, apps, body) = go k rest inner
         in (emitName nm : ps, apps, body)
    go k (_ : rest) (SELam _ nm _ inner) =
        let (ps, apps, body) = go k rest inner
         in (emitName nm : ps, apps, body)
    go k (_ : rest) expr =
        let vNm = "dh_arg_" ++ show k
            (ps, apps, body) = go (k + 1) rest expr
         in (vNm : ps, vNm : apps, body)

-- | True when a type contains no free variables or embedded expressions (safe in Quick Look annotations).
isSimpleClosedTy :: STy -> Bool
isSimpleClosedTy = \case
    STCon _ -> True
    STMatchability -> True
    STMultiplicity -> True
    STMultOne -> True
    STMultMany -> True
    STMultMul p q -> isSimpleClosedTy p && isSimpleClosedTy q
    STPrim _ -> True
    STApp f a -> isSimpleClosedTy f && isSimpleClosedTy a
    STArr a b -> isSimpleClosedTy a && isSimpleClosedTy b
    STArrM a b -> isSimpleClosedTy a && isSimpleClosedTy b
    STArrFlag _ a b -> isSimpleClosedTy a && isSimpleClosedTy b
    STArrMult mp a b -> isSimpleClosedTy mp && isSimpleClosedTy a && isSimpleClosedTy b
    STArrFlagMult _ mp a b -> isSimpleClosedTy mp && isSimpleClosedTy a && isSimpleClosedTy b
    STPro _ ts fs -> all isSimpleClosedTy ts && all isSimpleClosedTy fs
    STCast t _ -> isSimpleClosedTy t
    _ -> False

emitExpr :: HsPrintEnv -> Int -> SExpr -> String
emitExpr env ind = \case
    SEVar nm -> emitName nm
    SEMatch Matchable -> "Matchable"
    SEMatch Unmatchable -> "Unmatchable"
    SEMultOne -> "One"
    SEMultMany -> "Many"
    SEMultMul _ _ -> "error \"MultMul\""
    SELit lit -> emitPrimLit lit
    SELam _ nm a b -> "(\\" ++ "(" ++ emitName nm ++ " :: " ++ emitTy env a ++ ") -> " ++ emitExpr env ind b ++ ")"
    SELamR _ _ nm a b -> "(\\" ++ "(" ++ emitName nm ++ " :: " ++ emitTy env a ++ ") -> " ++ emitExpr env ind b ++ ")"
    SESolo field -> "(# " ++ emitExpr env ind field ++ " #)"
    SECaseSolo producer (SELam _ nm _ body) ->
        "(case " ++ emitExpr env ind producer ++ " of { (# " ++ emitName nm ++ " #) -> " ++ emitExpr env ind body ++ " })"
    SECaseSolo producer arm ->
        let printedArm = emitExprApp env ind arm
            fresh nm
                | nm `isInfixOf` printedArm = fresh ('_' : nm)
                | otherwise = nm
            name = fresh "dhcore_solo_field"
         in "(case " ++ emitExpr env ind producer ++ " of { (# " ++ name ++ " #) -> " ++ printedArm ++ " " ++ name ++ " })"
    SEIntAdd _ left right ->
        let printedRight = emitExpr env ind right
            -- The left binder scopes over the right scrutinee.
            leftBinder = fresh "dhcore_add_left#"
            fresh name
                | name `isInfixOf` printedRight = fresh ('_' : name)
                | otherwise = name
         in "(case " ++ emitExpr env ind left ++ " of { " ++ leftBinder
                ++ " -> case " ++ printedRight ++ " of { dhcore_add_right# -> (+#) "
                ++ leftBinder ++ " dhcore_add_right# } })"
    SEApp f a -> emitExprApp env ind f ++ " " ++ emitExprAtom env a
    SETLam nm _ b -> "(\\" ++ "@" ++ emitName nm ++ " -> " ++ emitExpr env ind b ++ ")"
    SETApp e t -> emitExprApp env ind e ++ " @" ++ emitTyAtom env t
    SECoLam _ _ _ b -> emitExpr env ind b
    SECoLamR _ _ _ b -> emitExpr env ind b
    SECoApp e _ -> emitExpr env ind e
    SECoAppR e _ -> emitExpr env ind e
    SECast e _ -> emitExpr env ind e
    SECastR e (SRCoSym (SRCoNew nm _)) ->
        let conNm = Map.findWithDefault (emitName nm) (emitName nm) (hpeNewCon env)
         in conNm ++ " " ++ emitExprAtom env e
    SECastR e (SRCoNew nm _) ->
        let conNm = Map.findWithDefault (emitName nm) (emitName nm) (hpeNewCon env)
         in "((\\(" ++ conNm ++ " dh_un) -> dh_un) " ++ emitExprAtom env e ++ ")"
    SECastR e _ -> emitExpr env ind e
    SESubMult e _ -> emitExpr env ind e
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
    SECase _ scrut _ resTy alts ->
        let liveAlts = [alt | alt@(SAlt _ _ body) <- alts, not (isAbsurdExpr body)]
            scrutStr = emitExpr env ind scrut
            resAnn = " :: " ++ emitTy env resTy
         in case liveAlts of
                [] -> "((case " ++ scrutStr ++ " of {})" ++ resAnn ++ ")"
                _ ->
                    let emitAlt (SAlt cname bs body) =
                            let keptUnis = Map.findWithDefault 0 (emitName cname) (hpeConKeptParamCount env)
                                (patBinders, primWraps) = case Map.lookup (emitName cname) (hpeConSlots env) of
                                    Just slots -> filterTermBinders keptUnis 0 slots bs
                                    Nothing -> (map emitName bs, [])
                                pat = unwords (emitName cname : patBinders)
                             in pat ++ " -> " ++ wrapPrimBindings primWraps (emitExpr env (ind + 4) body)
                        core = "(case " ++ scrutStr ++ " of { " ++ intercalate "; " (map emitAlt liveAlts) ++ " })"
                     in if isSimpleClosedTy resTy then "(" ++ core ++ resAnn ++ ")" else core
    SECaseR _ scrut _ _ alts ->
        let liveAlts = [alt | alt@(SAltR _ _ _ body) <- alts, not (isAbsurdExpr body)]
            scrutStr = emitExpr env ind scrut
         in case liveAlts of
                [] -> "(case " ++ scrutStr ++ " of {})"
                _ ->
                    let emitAltR (SAltR cname bs _ body) =
                            let pat = unwords (emitName cname : map emitName bs)
                             in pat ++ " -> " ++ emitExpr env (ind + 4) body
                     in "(case " ++ scrutStr ++ " of { " ++ intercalate "; " (map emitAltR liveAlts) ++ " })"
    SECaseRaw mHint _ scrut resTy arms ->
        let scrutStr = emitExpr env ind scrut
            resAnn = " :: " ++ emitTy env resTy
         in case mHint >>= (\h -> Map.lookup (emitName h) (hpeDataCons env)) of
                Just cons
                    | length cons == length arms ->
                        let liveLines = [dropWhile (== ' ') s | Just s <- zipWith (emitRawArm env ind) cons arms]
                         in case liveLines of
                                [] -> "((case " ++ scrutStr ++ " of {})" ++ resAnn ++ ")"
                                _ -> "(case " ++ scrutStr ++ " of { " ++ intercalate "; " liveLines ++ " })"
                _ -> "((case " ++ scrutStr ++ " of {})" ++ resAnn ++ ")"
    SECaseRRaw mHint _ _ scrut _ resTy arms ->
        let scrutStr = emitExpr env ind scrut
            resAnn = " :: " ++ emitTy env resTy
         in case mHint >>= (\h -> Map.lookup (emitName h) (hpeDataCons env)) of
                Just cons
                    | length cons == length arms ->
                        let liveLines = [dropWhile (== ' ') s | Just s <- zipWith (emitRawRArm env ind) cons arms]
                         in case liveLines of
                                [] -> "((case " ++ scrutStr ++ " of {})" ++ resAnn ++ ")"
                                _ -> "(case " ++ scrutStr ++ " of { " ++ intercalate "; " liveLines ++ " })"
                _ -> "((case " ++ scrutStr ++ " of {})" ++ resAnn ++ ")"
    SECaseMatch scrut resTy mArm uArm ->
        let resAnn = " :: " ++ emitTy env resTy
         in "((case "
                ++ emitExpr env ind scrut
                ++ " of { Matchable -> "
                ++ emitExpr env (ind + 4) mArm
                ++ "; Unmatchable -> "
                ++ emitExpr env (ind + 4) uArm
                ++ " })"
                ++ resAnn
                ++ ")"
    SECaseLit scrut resTy alts defNm defBody ->
        let resAnn = " :: " ++ emitTy env resTy
            emitLitAlt (SLitAlt lit nm body) =
                let ls = emitPrimLit lit
                 in ls ++ " -> (let { " ++ emitName nm ++ " = " ++ ls ++ " } in " ++ emitExpr env (ind + 4) body ++ ")"
            defLine = emitName defNm ++ " -> " ++ emitExpr env (ind + 4) defBody
         in "((case "
                ++ emitExpr env ind scrut
                ++ " of { "
                ++ intercalate "; " (map emitLitAlt alts ++ [defLine])
                ++ " })"
                ++ resAnn
                ++ ")"
    SELet _ nm a e1 e2 ->
        "(let { " ++ emitName nm ++ " :: " ++ emitTy env a ++ "; " ++ emitName nm ++ " = " ++ emitExpr env ind e1 ++ " } in " ++ emitExpr env ind e2 ++ ")"
    SEFix nm a b ->
        let (args, rhs) = peelTopBinders nm b
            lhs = unwords (emitName nm : args)
         in "(let { " ++ emitName nm ++ " :: " ++ emitTy env a ++ "; " ++ lhs ++ " = " ++ emitExpr env ind rhs ++ " } in " ++ emitName nm ++ ")"
    SEPack _ _ e -> emitExpr env ind e
    SEUnpack _ _ xnm _ p _ body ->
        "(let { " ++ emitName xnm ++ " = " ++ emitExpr env ind p ++ " } in " ++ emitExpr env ind body ++ ")"
    SEUnpackPack _ _ xnm _ _ payload body ->
        "(let { " ++ emitName xnm ++ " = " ++ emitExpr env ind payload ++ " } in " ++ emitExpr env ind body ++ ")"
    SEUnpackCase _ _ pkg resTy _ ->
        "((case " ++ emitExpr env ind pkg ++ " of {}) :: " ++ emitTy env resTy ++ ")"
    SEUnpackNested _ _ _ pkg resTy _ ->
        "((case " ++ emitExpr env ind pkg ++ " of {}) :: " ++ emitTy env resTy ++ ")"
    SEPrivateField _ _ cur -> emitExpr env ind cur
    SEObservedCase _ _ _ _ cur resTy _ ->
        "((case " ++ emitExpr env ind cur ++ " of {}) :: " ++ emitTy env resTy ++ ")"
    SEObservedField _ _ term -> emitExpr env ind term
    SEAbsurd _ _ -> "case () of {}"

emitExprApp :: HsPrintEnv -> Int -> SExpr -> String
emitExprApp env ind e = case e of
    SEVar nm -> emitName nm
    SEApp f a -> emitExprApp env ind f ++ " " ++ emitExprAtom env a
    SETApp f t -> emitExprApp env ind f ++ " @" ++ emitTyAtom env t
    SECoApp f _ -> emitExprApp env ind f
    SECoAppR f _ -> emitExprApp env ind f
    SECast f _ -> emitExprApp env ind f
    SECastR _ (SRCoNew _ _) -> "(" ++ emitExpr env ind e ++ ")"
    SECastR _ (SRCoSym (SRCoNew _ _)) -> "(" ++ emitExpr env ind e ++ ")"
    SECastR f _ -> emitExprApp env ind f
    SESubMult f _ -> emitExprApp env ind f
    SECon cname [] [] -> emitName cname
    _ -> "(" ++ emitExpr env ind e ++ ")"

emitExprAtom :: HsPrintEnv -> SExpr -> String
emitExprAtom env e = case e of
    SEVar nm -> emitName nm
    SEMatch Matchable -> "Matchable"
    SEMatch Unmatchable -> "Unmatchable"
    SEMultOne -> "One"
    SEMultMany -> "Many"
    SELit lit@(LInt (Nonnegative _)) -> emitPrimLit lit
    SELit lit@(LWord _) -> emitPrimLit lit
    SELit lit@(LChar _) -> emitPrimLit lit
    SECon cname [] [] -> emitName cname
    SECast inner _ -> emitExprAtom env inner
    SECastR _ (SRCoNew _ _) -> "(" ++ emitExpr env 0 e ++ ")"
    SECastR _ (SRCoSym (SRCoNew _ _)) -> "(" ++ emitExpr env 0 e ++ ")"
    SECastR inner _ -> emitExprAtom env inner
    SESubMult inner _ -> emitExprAtom env inner
    SECoApp inner _ -> emitExprAtom env inner
    SECoAppR inner _ -> emitExprAtom env inner
    _ -> "(" ++ emitExpr env 0 e ++ ")"

-- | Peel top-level @SEFix@, @SETLam@, @SELam@, and @SELamR@ into top-level equation binders.
peelTopBinders :: Name -> SExpr -> ([String], SExpr)
peelTopBinders fnNm = \case
    SEFix nm _ body ->
        let body' = if emitName nm == emitName fnNm then body else renameFreeSExpr (emitName nm) fnNm body
         in peelTopBinders fnNm body'
    SETLam nm _ body ->
        let (bs, rest) = peelTopBinders fnNm body
         in (("@" ++ emitName nm) : bs, rest)
    SELam _ nm _ body ->
        let (bs, rest) = peelTopBinders fnNm body
         in (emitName nm : bs, rest)
    SELamR _ _ nm _ body ->
        let (bs, rest) = peelTopBinders fnNm body
         in (emitName nm : bs, rest)
    SECoLam _ _ _ body -> peelTopBinders fnNm body
    SECoLamR _ _ _ body -> peelTopBinders fnNm body
    other -> ([], other)

emitDef :: HsPrintEnv -> SDef -> String
emitDef env = \case
    SDefOpaque nm ty body -> emitTopBinding env nm ty body
    SDefTransparent nm _ ty body -> emitTopBinding env nm ty body
    SDefAssumed nm ty ->
        let fn = emitName nm
            tyStr = emitTy env ty
            qual = hpeModName env ++ "." ++ fn
            msg = "dhcore-surface: assumed binding " ++ qual ++ " :: " ++ tyStr ++ " has no body in this standalone artifact"
         in "-- ASSUMED: "
                ++ qual
                ++ " :: "
                ++ tyStr
                ++ "\n"
                ++ fn
                ++ " :: "
                ++ tyStr
                ++ "\n"
                ++ fn
                ++ " = error "
                ++ show msg
                ++ "\n"

emitTopBinding :: HsPrintEnv -> Name -> STy -> SExpr -> String
emitTopBinding env fnNm ty body =
    let fn = emitName fnNm
        (args, rhs) = peelTopBinders fnNm body
        lhs = unwords (fn : args)
        sigLine = fn ++ " :: " ++ emitTy env ty
        defLine = lhs ++ " = " ++ emitExpr env 4 rhs
     in sigLine ++ "\n" ++ defLine ++ "\n"

-- | Check the compiler target where the emitted module will run.
machineWidthGuard :: IntWidth -> [String]
machineWidthGuard width =
    let bits = case width of
            Int32Bits -> "32"
            Int64Bits -> "64"
     in [ "#include \"MachDeps.h\""
        , "#if !defined(WORD_SIZE_IN_BITS) || WORD_SIZE_IN_BITS != " ++ bits
        , "#error dhcore-surface requires a " ++ bits ++ "-bit target"
        , "#endif"
        ]

emitHaskellCore :: Maybe IntWidth -> String -> [SDecl] -> [SDef] -> Maybe (String, SExpr) -> Either String String
emitHaskellCore declaredWidth modName decls defs mEntry =
    let env = buildPrintEnv modName decls
        flags =
            foldMap scanDecl decls
                <> foldMap scanDef defs
                <> maybe mempty (scanExpr . snd) mEntry
        widths = maybeToList declaredWidth `union` ufIntWidths flags
        basePragmas =
            [ "{-# LANGUAGE AllowAmbiguousTypes #-}"
            , "{-# LANGUAGE DependentTypes #-}"
            , "{-# LANGUAGE EmptyCase #-}"
            , "{-# LANGUAGE GADTs #-}"
            , "{-# LANGUAGE ImpredicativeTypes #-}"
            , "{-# LANGUAGE KindSignatures #-}"
            , "{-# LANGUAGE RankNTypes #-}"
            , "{-# LANGUAGE ScopedTypeVariables #-}"
            , "{-# LANGUAGE TypeAbstractions #-}"
            , "{-# LANGUAGE TypeApplications #-}"
            , "{-# LANGUAGE TypeOperators #-}"
            ]
        extraPragmas =
            (if ufFamily flags then ["{-# LANGUAGE DataKinds #-}", "{-# LANGUAGE PolyKinds #-}", "{-# LANGUAGE TypeFamilies #-}", "{-# LANGUAGE UndecidableInstances #-}"] else [])
                ++ (if ufPrims flags then ["{-# LANGUAGE DataKinds #-}", "{-# LANGUAGE MagicHash #-}", "{-# LANGUAGE PolyKinds #-}"] else [])
                ++ (if ufLinear flags then ["{-# LANGUAGE DataKinds #-}", "{-# LANGUAGE LinearTypes #-}"] else [])
                ++ ["{-# LANGUAGE CPP #-}" | not (null widths)]
                ++ ["{-# LANGUAGE UnboxedTuples #-}" | ufUnboxedTuples flags]
        pragmas = Set.toAscList (Set.fromList (basePragmas ++ extraPragmas))
        imports =
            [ "import Data.Kind (Type)"
            , "import Data.Type.Equality (type (~))"
            ]
                ++ (if ufPrims flags then ["import GHC.Exts (ByteArray#, Char#, Double#, Float#, Int#, Levity (..), RuntimeRep (..), TYPE, Word#)"] else [])
                ++ ["import GHC.Exts ((+#))" | not (null (ufIntWidths flags))]
                ++ (if ufLinear flags then ["import GHC.Types (Multiplicity (..), MultMul)"] else [])
                ++ [if ufAssumed flags || ufPrims flags || ufLinear flags then "import Prelude (error)" else "import Prelude ()"]
        header targetGuard =
            unlines $
                pragmas
                    ++ ["{-# OPTIONS_GHC -Werror=incomplete-patterns #-}", ""]
                    ++ targetGuard
                    ++ ["module " ++ modName ++ " where", ""]
                    ++ imports
        matchDecl =
            if ufMatchability flags
                then ["data Matchability = Matchable | Unmatchable\n"]
                else []
        declBlocks = map (emitDecl env) decls
        defBlocks = map (emitDef env) defs
        entryBlocks = case mEntry of
            Nothing -> []
            Just (entryName, entry) -> [entryName ++ " = " ++ emitExpr env 4 entry ++ "\n"]
        render guard = intercalate "\n" (header guard : matchDecl ++ declBlocks ++ defBlocks ++ entryBlocks)
     in case widths of
            [] -> Right (render [])
            [width] -> Right (render (machineWidthGuard width))
            _ -> Left "--emit-hs requires one machine width for the target and all IntAdd expressions"

-- | Print a parsed 'SProgram' as a standalone @-XDependentTypes@ Haskell module.
emitHaskellModule :: String -> String -> SProgram -> Either String String
emitHaskellModule modName entryName (SProgram decls defs entry) =
    emitHaskellCore Nothing modName decls defs (Just (entryName, entry))

-- | Print either a parsed 'SModule' or 'SProgram' as standalone @-XDependentTypes@ Haskell.
emitHaskellFile :: String -> String -> ParsedFile -> Either String String
emitHaskellFile modName _ (ParsedModule (SModule decls defs)) =
    emitHaskellCore Nothing modName decls defs Nothing
emitHaskellFile modName entryName (ParsedProgram prog) =
    emitHaskellModule modName entryName prog
emitHaskellFile modName _ (ParsedTargetModule width (SModule decls defs)) =
    emitHaskellCore (Just width) modName decls defs Nothing
emitHaskellFile modName entryName (ParsedTargetProgram width (SProgram decls defs entry)) =
    emitHaskellCore (Just width) modName decls defs (Just (entryName, entry))
