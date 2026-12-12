{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | GHC-free lossless @.ohs -> .dhs@ renderer for Surface Dependent Haskell.

Converts any standalone or bundled @.ohs@ v9 artifact ('OhsModule') into
explicit-delimiter @.dhs@ source text that parses inside the 100%-total kernel
parser ("DHCore.Dep.Surface.Parse") and elaborates back to an equivalent
verified @.ohs@ artifact.

Top-level declaration and binding names are preserved where valid and unique;
constructor and local de Bruijn binders receive deterministic collision-free
names. Ordinary and retained matches use idiomatic @case@ / @caseR@ syntax
whenever the scrutinee type and branch telescope match the surface shorthands
bit-for-bit, and fall back losslessly to @caseRaw@ / @caseRRaw@ with an
optional @\@D@ datatype hint otherwise.

Never links @-package ghc@.
-}
module DHCoreHost.SurfaceDhs (
    renderOhsToDhs,
) where

import DHCore.Dep.Family.Equation (FamilyRule (..))
import DHCore.Dep.Family.Pattern (FamilyMode (..), FamilyPat (..))
import DHCore.Dep.Fresh (freshFlagTy)
import DHCore.Dep.Prim (PrimLit (..), PrimTy (..), Signed (..), UnliftedRep (..))
import DHCore.Dep.Prim.Internal (Bits32 (..), Bits64 (..), CodePoint (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Slot (..), caseFieldMult, galtTy)
import DHCore.Dep.Syntax (
    Arg (..),
    Co (..),
    ConSpine (..),
    ExistsFlag (..),
    Expr (..),
    IntWidth (..),
    KCo (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    RetVis (..),
    SlotTag (..),
    SubMultCo (..),
    TermMode (..),
    Ty (..),
    reflect,
    revTys,
    shiftArgs,
    shiftTy,
    shiftTys,
    substParamsD,
    substParamsKindD,
    substTy,
    tConApp,
    tConSpine,
    termRepl,
    tyArgs,
    typeRepl,
 )
import DHCoreHost.OHS (
    DeclKey (..),
    OhsBinding (..),
    OhsDeclEntry (..),
    OhsModule (..),
    OhsStatus (..),
 )
import DHCoreHost.Surface (binaryToInteger)
import DHCoreHost.Traverse (CollectIntSet (..), traverseVarsKind, traverseVarsTy)
import Data.Char (isAsciiLower, isAsciiUpper, isDigit, toLower)
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import Data.List (intercalate)
import Data.Nat.Dependent (Nat (..), natToInt)
import qualified Data.Set as Set

--------------------------------------------------------------------------------
-- Reserved keyword sets and collision-free identifier sanitization
--------------------------------------------------------------------------------

reservedUpper :: Set.Set String
reservedUpper =
    Set.fromList
        [ "Type"
        , "Unboxed"
        , "KTy"
        , "KCoFun"
        , "Matchability"
        , "Matchable"
        , "Unmatchable"
        , "Multiplicity"
        , "One"
        , "Many"
        , "MultMul"
        , "IntRep"
        , "WordRep"
        , "FloatRep"
        , "DoubleRep"
        , "BoxedUnliftedRep"
        , "Solo#"
        , "LiftedSoloRep"
        ]

reservedLower :: Set.Set String
reservedLower =
    Set.fromList
        [ -- .dhs keywords
          "data"
        , "newtype"
        , "family"
        , "where"
        , "def"
        , "fun"
        , "transparent"
        , "assume"
        , "main"
        , "entry"
        , "forall"
        , "foreach"
        , "exists"
        , "fam"
        , "hidden"
        , "tcapp"
        , "lit"
        , "case"
        , "caseR"
        , "caseRaw"
        , "caseRRaw"
        , "caseMatch"
        , "caseLit"
        , "returning"
        , "of"
        , "let"
        , "in"
        , "fix"
        , "pack"
        , "unpack"
        , "unpackPack"
        , "unpackCase"
        , "unpackNested"
        , "privateField"
        , "observedCase"
        , "observedField"
        , "absurd"
        , "cast"
        , "castR"
        , "submult"
        , "wrap"
        , "unwrap"
        , -- Haskell keywords / Prelude error (for clean --emit-hs)
          "module"
        , "import"
        , "class"
        , "instance"
        , "deriving"
        , "do"
        , "then"
        , "else"
        , "if"
        , "infix"
        , "infixl"
        , "infixr"
        , "type"
        , "default"
        , "foreign"
        , "hiding"
        , "qualified"
        , "as"
        , "error"
        ]

coKeywords :: Set.Set String
coKeywords =
    Set.fromList
        [ "var"
        , "refl"
        , "sym"
        , "trans"
        , "con"
        , "pro"
        , "app"
        , "capp"
        , "appL"
        , "appR"
        , "nth"
        , "step"
        , "call"
        , "funext"
        , "unfold"
        , "eval"
        , "dom"
        , "cod"
        , "piDom"
        , "inst"
        , "instR"
        , "coInst"
        , "grefl"
        , "arr"
        , "sub"
        , "new"
        , "nom"
        , "rep"
        , "phant"
        , "arrFlag"
        , "all"
        , "allFlag"
        , "allD"
        , "pi"
        , "piD"
        , "coArr"
        , "familyCong"
        , "caseCo"
        , "caseRCo"
        , "fieldR"
        , "field"
        , "coArrL"
        , "coArrR"
        , "kindDom"
        , "greflFun"
        , "lamCo"
        , "lamRCo"
        , "tlamCo"
        , "coLamCo"
        , "fixCo"
        , "letCo"
        , "absurdCo"
        , "krefl"
        , "ksym"
        , "ktrans"
        , "kty"
        , "kfun"
        , "kcoFun"
        , "kallDom"
        , "packPush"
        , "replay"
        , "instK"
        , "instArr"
        , "funDom"
        , "funInst"
        , "rcoArrL"
        , "rcoArrR"
        , "rcoInst"
        , "multMul"
        , "selMult"
        , "selMultR"
        , "arrMult"
        , "arrFlagMult"
        , "piMult"
        , "piDMult"
        , "caseMultCo"
        , "caseRMultCo"
        , "lamMultCo"
        , "lamRMultCo"
        , "letMultCo"
        , "smRefl"
        , "smOne"
        , "smArr"
        , "smAll"
        , "smPi"
        , "smTrans"
        , "open"
        , "closed"
        , "explicit"
        , "implicit"
        , "req"
        , "spec"
        , "inf"
        , "inferred"
        , "dict"
        ]

isIdentChar :: Char -> Bool
isIdentChar c = isAsciiUpper c || isAsciiLower c || isDigit c || c == '_'

cleanBody :: String -> String
cleanBody = collapseUnder . map (\c -> if isIdentChar c then c else '_')
  where
    collapseUnder [] = []
    collapseUnder ('_' : '_' : rest) = collapseUnder ('_' : rest)
    collapseUnder (c : rest) = c : collapseUnder rest

trimUnder :: String -> String
trimUnder = reverse . dropWhile (== '_') . reverse . dropWhile (== '_')

specialUpper :: String -> Maybe String
specialUpper = \case
    ":~:" -> Just "EqT"
    "(:~:)" -> Just "EqT"
    "~~" -> Just "HEqT"
    "(~~)" -> Just "HEqT"
    "[]" -> Just "List"
    "()" -> Just "Unit"
    "(,)" -> Just "Pair"
    "(,,)" -> Just "Triple"
    "(,,,)" -> Just "Tuple4"
    "(,,,,)" -> Just "Tuple5"
    _ -> Nothing

sanitizeUpper :: String -> String
sanitizeUpper raw =
    let base = case specialUpper raw of
            Just nice -> nice
            Nothing -> trimUnder (cleanBody raw)
        prefixed = case base of
            (c : _) | isAsciiUpper c -> base
            "" -> "T"
            _ -> "T_" ++ base
     in if prefixed `Set.member` reservedUpper then prefixed ++ "_T" else prefixed

sanitizeLower :: String -> String
sanitizeLower raw =
    let cleaned = trimUnder (cleanBody raw)
        prefixed = case cleaned of
            (c : cs) | isAsciiLower c -> c : cs
            (c : cs) | isAsciiUpper c -> toLower c : cs
            "" -> "v"
            _ -> "v_" ++ cleaned
     in if prefixed `Set.member` reservedLower || prefixed `Set.member` coKeywords
            then "v_" ++ prefixed
            else prefixed

allocUnique :: Set.Set String -> String -> (String, Set.Set String)
allocUnique used base
    | base `Set.notMember` used = (base, Set.insert base used)
    | otherwise = go (1 :: Int)
  where
    go k =
        let cand = base ++ "_" ++ show k
         in if cand `Set.notMember` used
                then (cand, Set.insert cand used)
                else go (k + 1)

declKeyBaseName :: DeclKey -> (Maybe String, String)
declKeyBaseName = \case
    DKTyCon modNm occ _ -> (Just modNm, sanitizeUpper occ)
    DKGroup modNm occs -> (Just modNm, sanitizeUpper ("Group_" ++ intercalate "_" occs))
    DKSynth modNm tag -> (Just modNm, sanitizeUpper ("Synth_" ++ tag))
    DKProxy -> (Nothing, "Proxy")

allocDeclName :: Set.Set String -> DeclKey -> (String, Set.Set String)
allocDeclName used key =
    let (mMod, base) = declKeyBaseName key
     in if base `Set.notMember` used
            then (base, Set.insert base used)
            else case mMod of
                Just modNm ->
                    let qual = sanitizeUpper (modNm ++ "_" ++ base)
                     in allocUnique used qual
                Nothing -> allocUnique used base

--------------------------------------------------------------------------------
-- Render environment and lightweight type inference for idiomatic case hints
--------------------------------------------------------------------------------

data DeclInfo = DeclInfo
    { diName :: !String
    , diDecl :: !Decl
    , diCons :: ![String]
    }

data RenderEnv = RenderEnv
    { reDecls :: !(IntMap.IntMap DeclInfo)
    , reSig :: ![Decl]
    , reInDecl :: !Bool
    }

-- | Local scope entry: surface name and optional known type (at that binding's own depth).
data LocalEntry = LocalEntry
    { leName :: !String
    , leType :: !(Maybe Ty)
    }

type Scope = [LocalEntry]

scopeNames :: Scope -> [String]
scopeNames = map leName

freshLocal :: String -> Scope -> String
freshLocal prefix sc =
    let taken = Set.fromList (scopeNames sc)
        go k =
            let cand = prefix ++ show k
             in if cand `Set.notMember` taken && cand `Set.notMember` reservedLower && cand `Set.notMember` coKeywords
                    then cand
                    else go (k + 1)
     in go (length sc)

pushLocal :: String -> Maybe Ty -> Scope -> Scope
pushLocal nm mty sc = LocalEntry nm mty : sc

lookupScope :: Scope -> Nat -> Either String String
lookupScope sc n =
    let i = natToInt n
     in if i < length sc
            then Right (leName (sc !! i))
            else Left ("de Bruijn variable #" ++ show i ++ " out of scope (depth " ++ show (length sc) ++ ")")

lookupDeclInfo :: RenderEnv -> Nat -> Either String DeclInfo
lookupDeclInfo env d =
    case IntMap.lookup (natToInt d) (reDecls env) of
        Just info -> Right info
        Nothing -> Left ("declaration index " ++ show (natToInt d) ++ " out of range")

lookupConName :: RenderEnv -> Nat -> Nat -> Either String String
lookupConName env d j = do
    info <- lookupDeclInfo env d
    let idx = natToInt j
    if idx < length (diCons info)
        then Right (diCons info !! idx)
        else Left ("constructor index " ++ show idx ++ " out of range for " ++ diName info)

shiftTyN :: Int -> Ty -> Ty
shiftTyN k t
    | k <= 0 = t
    | otherwise = shiftTyN (k - 1) (shiftTy Zero t)

-- | Lightweight type inference for @ECase@ / @ECaseR@ scrutinees so @\@D@ hints stay accurate.
inferExprTy :: RenderEnv -> Scope -> Expr -> Maybe Ty
inferExprTy env sc = \case
    EVar n ->
        let i = natToInt n
         in if i < length sc
                then fmap (shiftTyN (i + 1)) (leType (sc !! i))
                else Nothing
    EMatch _ -> Just TMatchability
    EMultOne -> Just TMultiplicity
    EMultMany -> Just TMultiplicity
    EMultMul _ _ -> Just TMultiplicity
    ELit lit -> Just (TPrim (litPrimTy lit))
    ECon d _ ts _ _ _ _ -> Just (tConApp d ts)
    EApp f a -> case inferExprTy env sc f of
        Just (TArr _ _ _ _ cod) -> Just cod
        Just (TPi _ _ _ _ cod) -> Just (substTy Zero (termRepl a) cod)
        _ -> Nothing
    ETApp f t -> case inferExprTy env sc f of
        Just (TAll _ _ _ body) -> Just (substTy Zero (typeRepl t) body)
        _ -> Nothing
    ECoApp f _ -> case inferExprTy env sc f of
        Just (TCoArr _ _ cod) -> Just (shiftTyMinus1 cod)
        _ -> Nothing
    ECoAppR f _ -> case inferExprTy env sc f of
        Just (TCoArrR _ _ cod) -> Just (shiftTyMinus1 cod)
        _ -> Nothing
    ECase _ _ resTy _ -> Just resTy
    ECaseR _ _ _ _ resTy _ -> Just resTy
    ECaseMatch _ resTy _ _ -> Just resTy
    ESolo field -> TSolo <$> inferExprTy env sc field
    ECaseSolo _ arm -> case inferExprTy env sc arm of
        Just (TArr _ _ _ _ cod) -> Just cod
        _ -> Nothing
    EIntAdd _ _ _ -> Just (TPrim PInt)
    ECaseLit _ resTy _ _ _ -> Just resTy
    EUnpack _ _ _ resTy _ -> Just resTy
    EUnpackCase _ _ resTy _ -> Just resTy
    EUnpackNested _ _ resTy _ -> Just resTy
    EObservedCase _ _ _ resTy _ -> Just resTy
    EAbsurd resTy _ -> Just resTy
    EPack schema _ _ -> Just schema
    ELet _ a _ body ->
        fmap shiftTyMinus1 (inferExprTy env (pushLocal "_" (Just a) sc) body)
    EFix a _ -> Just a
    ECast _ co -> inferCoRhs env sc co
    ECastR e rco -> inferRCoRhs env sc e rco
    ESubMult _ sc' -> inferSubMultCoRhs sc'
    ELam tm mp a body ->
        fmap (TArr tm (TTm (EMatch Unmatchable)) mp a . shiftTyMinus1) (inferExprTy env (pushLocal "_" (Just a) sc) body)
    ELamR tm vis mp a body ->
        fmap (TPi tm vis mp a) (inferExprTy env (pushLocal "_" (Just a) sc) body)
    ETLam tm k body ->
        fmap (TAll tm (TTm (EMatch Unmatchable)) k) (inferExprTy env (pushLocal "_" Nothing sc) body)
    ECoLam l r body ->
        fmap (TCoArr l r) (inferExprTy env (pushLocal "_" Nothing sc) body)
    ECoLamR l r body ->
        fmap (TCoArrR l r) (inferExprTy env (pushLocal "_" Nothing sc) body)
    EUnpackPack{} -> Nothing
    EPrivateField{} -> Nothing
    EObservedField{} -> Nothing
    ESize0 -> Just TSize
    ESizeUp _ -> Just TSize
    ESizeMax _ _ -> Just TSize
    ESizeFin _ -> Just TExtSize
    ESizeInfty -> Just TExtSize
    ESizeOrdLam p body -> fmap (TSizeArr p) (inferExprTy env (pushLocal "_" (Just p) sc) body)
    ESizeSubLam a b body -> fmap (TSizeArr (TSizeSub a b)) (inferExprTy env (pushLocal "_" (Just (TSizeSub a b)) sc) body)
    ESizeOrdApp f _ -> case inferExprTy env sc f of
        Just (TSizeArr _ cod) -> Just (shiftTyMinus1 cod)
        _ -> Nothing
    ESizeSubApp f _ -> case inferExprTy env sc f of
        Just (TSizeArr _ cod) -> Just (shiftTyMinus1 cod)
        _ -> Nothing
    EDelay s i fn _ -> Just (TDelayed s i fn)
    EForce j _ x -> case inferExprTy env sc x of
        Just (TDelayed _ _ fn) -> Just (TApp fn j)
        _ -> Nothing
    ECoerceSize _ _ -> Nothing
    ETy _ -> Nothing

litPrimTy :: PrimLit -> PrimTy
litPrimTy = \case
    LInt _ -> PInt
    LChar _ -> PChar
    LWord _ -> PWord
    LFloat _ -> PFloat
    LDouble _ -> PDouble
    LBigNat _ -> PByteArray
    LUnit -> PUnit

shiftTyMinus1 :: Ty -> Ty
shiftTyMinus1 = substTy Zero (typeRepl TMatchability)

inferCoRhs :: RenderEnv -> Scope -> Co -> Maybe Ty
inferCoRhs env sc = \case
    CoRefl t -> Just t
    CoCon d cs -> Just (tConApp d (map (fromMaybeDummy . inferCoRhs env sc) cs))
      where
        fromMaybeDummy = maybe TMatchability id
    CoApp c1 c2 -> TApp <$> inferCoRhs env sc c1 <*> inferCoRhs env sc c2
    CoCApp c0 _ c2 -> TCApp <$> inferCoRhs env sc c0 <*> pure c2
    CoTrans _ c2 -> inferCoRhs env sc c2
    _ -> Nothing

inferRCoRhs :: RenderEnv -> Scope -> Expr -> RCo -> Maybe Ty
inferRCoRhs env sc e = \case
    RCoRefl t -> Just t
    RCoSub c -> inferCoRhs env sc c
    RCoSym (RCoNew d ts) -> Just (tConApp d ts)
    RCoNew d ts -> case IntMap.lookup (natToInt d) (reDecls env) of
        Just info -> case diDecl info of
            MkNewDecl _ rep -> Just (substParamsD Zero (tyArgs (revTys ts)) rep)
            _ -> Nothing
        Nothing -> Nothing
    RCoCon d rargs -> Just (tConApp d (map rargRhs rargs))
      where
        rargRhs = \case
            RANom c -> maybe TMatchability id (inferCoRhs env sc c)
            RARep r -> maybe TMatchability id (inferRCoRhs env sc e r)
            RAPhant _ t2 -> t2
            RASizeOrd _ -> TMatchability
            RASizeSub _ -> TMatchability
    RCoTrans _ r2 -> inferRCoRhs env sc e r2
    _ -> Nothing

inferSubMultCoLhs :: SubMultCo -> Maybe Ty
inferSubMultCoLhs = \case
    SMCoRefl t -> Just t
    SMCoOne tm mf _ a b -> Just (TArr tm mf TMultOne a b)
    SMCoArr tm mf mp sc1 sc2 -> TArr tm mf mp <$> inferSubMultCoRhs sc1 <*> inferSubMultCoLhs sc2
    SMCoAll tm mf k sc -> TAll tm mf k <$> inferSubMultCoLhs sc
    SMCoPi tm vis mp a sc -> TPi tm vis mp a <$> inferSubMultCoLhs sc
    SMCoTrans sc1 _ -> inferSubMultCoLhs sc1

inferSubMultCoRhs :: SubMultCo -> Maybe Ty
inferSubMultCoRhs = \case
    SMCoRefl t -> Just t
    SMCoOne tm mf w a b -> Just (TArr tm mf w a b)
    SMCoArr tm mf mp sc1 sc2 -> TArr tm mf mp <$> inferSubMultCoLhs sc1 <*> inferSubMultCoRhs sc2
    SMCoAll tm mf k sc -> TAll tm mf k <$> inferSubMultCoRhs sc
    SMCoPi tm vis mp a sc -> TPi tm vis mp a <$> inferSubMultCoRhs sc
    SMCoTrans _ sc2 -> inferSubMultCoRhs sc2

--------------------------------------------------------------------------------
-- Free-variable helpers (using DHCoreHost.Traverse)
--------------------------------------------------------------------------------

varFreeInKind :: Int -> Kind -> Bool
varFreeInKind target k =
    let CollectIntSet f = traverseVarsKind (\d v -> CollectIntSet (IntSet.insert (natToInt v - d))) 0 k
     in target `IntSet.member` f IntSet.empty

varFreeInTy :: Int -> Ty -> Bool
varFreeInTy target t =
    let CollectIntSet f = traverseVarsTy (\d v -> CollectIntSet (IntSet.insert (natToInt v - d))) 0 t
     in target `IntSet.member` f IntSet.empty

varFreeInSlots :: Int -> [Slot] -> Bool
varFreeInSlots _ [] = False
varFreeInSlots target (slot : rest) = case slot of
    SEx k -> varFreeInKind target k || varFreeInSlots (target + 1) rest
    SEq (MkEqn l r) -> varFreeInTy target l || varFreeInTy target r || varFreeInSlots (target + 1) rest
    SEqR (MkEqn l r) -> varFreeInTy target l || varFreeInTy target r || varFreeInSlots target rest
    SField mp f -> varFreeInTy target mp || varFreeInTy target f || varFreeInSlots (target + 1) rest
    SPrimField _ -> varFreeInSlots target rest
    SSizeOrd _ _ l r -> varFreeInTy target l || varFreeInTy target r || varFreeInSlots (target + 1) rest

--------------------------------------------------------------------------------
-- Rendering primitives, flags, kinds, types, coercions, and expressions
--------------------------------------------------------------------------------

renderRep :: UnliftedRep -> String
renderRep = \case
    IntRep -> "IntRep"
    WordRep -> "WordRep"
    FloatRep -> "FloatRep"
    DoubleRep -> "DoubleRep"
    BoxedUnliftedRep -> "BoxedUnliftedRep"
    LiftedSoloRep -> "LiftedSoloRep"
    ZeroBitRep -> "ZeroBitRep"

renderPrimTy :: PrimTy -> String
renderPrimTy = \case
    PInt -> "Int#"
    PChar -> "Char#"
    PWord -> "Word#"
    PFloat -> "Float#"
    PDouble -> "Double#"
    PByteArray -> "ByteArray#"
    PUnit -> "Unit#"

renderPrimLit :: PrimLit -> String
renderPrimLit = \case
    LInt (Nonnegative b) -> "lit int " ++ show (binaryToInteger b)
    LInt (Negative b) -> "lit neg " ++ show (binaryToInteger b + 1)
    LChar (CodePoint b) -> "lit char " ++ show (binaryToInteger b)
    LWord b -> "lit word " ++ show (binaryToInteger b)
    LFloat (Bits32 b) -> "lit float " ++ show (binaryToInteger b)
    LDouble (Bits64 b) -> "lit double " ++ show (binaryToInteger b)
    LBigNat b -> "lit bignat " ++ show (binaryToInteger b)
    LUnit -> "lit unit"

renderRetVis :: RetVis -> String
renderRetVis = \case
    Required -> "req"
    Specified -> "spec"
    Inferred -> "inf"
    Dictionary -> "dict"

renderExistsFlag :: ExistsFlag -> String
renderExistsFlag = \case
    ExplicitExists -> "explicit"
    ImplicitExists -> "implicit"

renderFamilyMode :: FamilyMode -> String
renderFamilyMode = \case
    OpenEquations -> "open"
    ClosedEquations -> "closed"

isMatchableTy :: Ty -> Bool
isMatchableTy (TTm (EMatch Matchable)) = True
isMatchableTy _ = False

isUnmatchableTy :: Ty -> Bool
isUnmatchableTy (TTm (EMatch Unmatchable)) = True
isUnmatchableTy _ = False

isManyTy :: Ty -> Bool
isManyTy TMultMany = True
isManyTy _ = False

renderMultSuffix :: RenderEnv -> Scope -> Ty -> Either String String
renderMultSuffix _ _ TMultMany = Right ""
renderMultSuffix _ _ TMultOne = Right " %1"
renderMultSuffix env sc mp = (" %" ++) <$> renderTyAtom env sc mp

renderOptMultPrefix :: RenderEnv -> Scope -> Ty -> Either String String
renderOptMultPrefix _ _ TMultMany = Right ""
renderOptMultPrefix _ _ TMultOne = Right "%1 "
renderOptMultPrefix env sc mp = (\s -> "%" ++ s ++ " ") <$> renderTyAtom env sc mp

-- | True when a type renders cleanly as an unparenthesized kind-position type.
isSimpleKindTy :: Ty -> Bool
isSimpleKindTy = \case
    TVar _ -> True
    TCon _ -> True
    TMatchability -> True
    TMultiplicity -> True
    TMultOne -> True
    TMultMany -> True
    TApp f a -> isSimpleKindTy f && isSimpleKindAtom a
    _ -> False

isSimpleKindAtom :: Ty -> Bool
isSimpleKindAtom = \case
    TVar _ -> True
    TCon _ -> True
    TMatchability -> True
    TMultiplicity -> True
    TMultOne -> True
    TMultMany -> True
    _ -> False

renderKind :: RenderEnv -> Scope -> Kind -> Either String String
renderKind env sc = \case
    KType -> Right "Type"
    KUnboxed rep -> Right ("Unboxed " ++ renderRep rep)
    KTy t
        | isSimpleKindTy t -> renderTy env sc t
        | otherwise -> do
            ts <- renderTy env sc t
            Right ("KTy (" ++ ts ++ ")")
    KFun mf k1 k2
        | isMatchableTy mf && not (varFreeInKind 0 k2) -> do
            s1 <- renderKindArrowLhs env sc k1
            s2 <- renderKind env (pushLocal "_" Nothing sc) k2
            Right (s1 ++ " -> " ++ s2)
        | isMatchableTy mf -> do
            let nm = freshLocal "k" sc
            s1 <- renderKind env sc k1
            s2 <- renderKind env (pushLocal nm Nothing sc) k2
            Right ("foreach (" ++ nm ++ " :: " ++ s1 ++ ") -> " ++ s2)
        | otherwise -> do
            let nm = freshLocal "k" sc
            smf <- renderTy env sc mf
            s1 <- renderKind env sc k1
            s2 <- renderKind env (pushLocal nm Nothing sc) k2
            Right ("foreach [" ++ smf ++ "] (" ++ nm ++ " :: " ++ s1 ++ ") -> " ++ s2)
    KCoFun t1 t2 k -> do
        let nm = if varFreeInKind 0 k then freshLocal "c" sc else "_"
        s1 <- renderTy env sc t1
        s2 <- renderTy env sc t2
        sk <- renderKind env (pushLocal nm Nothing sc) k
        Right ("KCoFun (" ++ nm ++ " :: " ++ s1 ++ " ~ " ++ s2 ++ ") => " ++ sk)

-- | Render a kind on the left-hand side of @->@ so 'isKindParenPrefix' stays true.
renderKindArrowLhs :: RenderEnv -> Scope -> Kind -> Either String String
renderKindArrowLhs env sc = \case
    KType -> Right "Type"
    KUnboxed rep -> Right ("Unboxed " ++ renderRep rep)
    KTy t
        | isSimpleKindTy t -> renderTy env sc t
        | otherwise -> do
            ts <- renderTy env sc t
            Right ("KTy (" ++ ts ++ ")")
    KFun mf k1 k2
        | isMatchableTy mf -> do
            let nm = freshLocal "k" sc
            s1 <- renderKind env sc k1
            s2 <- renderKind env (pushLocal nm Nothing sc) k2
            Right ("(foreach (" ++ nm ++ " :: " ++ s1 ++ ") -> " ++ s2 ++ ")")
        | otherwise -> do
            let nm = freshLocal "k" sc
            smf <- renderTy env sc mf
            s1 <- renderKind env sc k1
            s2 <- renderKind env (pushLocal nm Nothing sc) k2
            Right ("(foreach [" ++ smf ++ "] (" ++ nm ++ " :: " ++ s1 ++ ") -> " ++ s2 ++ ")")
    k@KCoFun{} -> do
        ks <- renderKind env sc k
        Right ("(" ++ ks ++ ")")

renderKindAtom :: RenderEnv -> Scope -> Kind -> Either String String
renderKindAtom env sc k = case k of
    KType -> Right "Type"
    KUnboxed rep -> Right ("Unboxed " ++ renderRep rep)
    KTy t -> do
        ts <- renderTyAtom env sc t
        Right ("KTy " ++ ts)
    KFun{} -> do
        ks <- renderKind env sc k
        Right ("(" ++ ks ++ ")")
    KCoFun{} -> do
        ks <- renderKind env sc k
        Right ("(" ++ ks ++ ")")

renderTy :: RenderEnv -> Scope -> Ty -> Either String String
renderTy env sc = \case
    TSolo field -> ("Solo# " ++) <$> renderTyAtom env sc field
    TVar n -> lookupScope sc n
    TMatchability -> Right "Matchability"
    TMultiplicity -> Right "Multiplicity"
    TMultOne -> Right "One"
    TMultMany -> Right "Many"
    TMultMul p q -> do
        sp <- renderTyAtom env sc p
        sq <- renderTyAtom env sc q
        Right ("MultMul " ++ sp ++ " " ++ sq)
    TPrim p -> Right (renderPrimTy p)
    TCon d -> diName <$> lookupDeclInfo env d
    TApp f a -> do
        fs <- renderTyApp env sc f
        as <- renderTyAtom env sc a
        Right (fs ++ " " ++ as)
    TArr ModeL _ _ _ _ -> Left "logical-mode (%L) arrows are not yet supported in .dhs surface syntax (Merge #25b)"
    TArr ModeP mf mp a b -> do
        sa <- renderTyApp env sc a
        sb <- renderTy env sc b
        if isManyTy mp
            then
                if isUnmatchableTy mf
                    then Right (sa ++ " -> " ++ sb)
                    else
                        if isMatchableTy mf
                            then Right (sa ++ " ->M " ++ sb)
                            else do
                                smf <- renderTyAtom env sc mf
                                Right (sa ++ " ->@ " ++ smf ++ " " ++ sb)
            else do
                ms <- renderMultSuffix env sc mp
                if isUnmatchableTy mf
                    then Right (sa ++ ms ++ " -> " ++ sb)
                    else do
                        smf <- renderTyAtom env sc mf
                        Right (sa ++ ms ++ " ->@ " ++ smf ++ " " ++ sb)
    TAll ModeL _ _ _ -> Left "logical-mode (%L) foralls are not yet supported in .dhs surface syntax (Merge #25b)"
    TAll ModeP mf k b -> do
        let nm = freshLocal "a" sc
        sk <- renderKind env sc k
        sb <- renderTy env (pushLocal nm Nothing sc) b
        if isUnmatchableTy mf
            then Right ("forall (" ++ nm ++ " :: " ++ sk ++ "). " ++ sb)
            else do
                smf <- renderTy env sc mf
                Right ("forall [" ++ smf ++ "] (" ++ nm ++ " :: " ++ sk ++ "). " ++ sb)
    TPi ModeL _ _ _ _ -> Left "logical-mode (%L) dependent arrows are not yet supported in .dhs surface syntax (Merge #25b)"
    TPi ModeP vis mp a b -> do
        let nm = freshLocal "x" sc
        ms <- renderMultSuffix env sc mp
        sa <- renderTy env sc a
        sb <- renderTy env (pushLocal nm (Just a) sc) b
        case vis of
            Required -> Right ("foreach (" ++ nm ++ ms ++ " :: " ++ sa ++ ") -> " ++ sb)
            Specified -> Right ("foreach {" ++ nm ++ ms ++ " :: " ++ sa ++ "} -> " ++ sb)
            _ -> Right ("foreach [" ++ renderRetVis vis ++ "] (" ++ nm ++ ms ++ " :: " ++ sa ++ ") -> " ++ sb)
    TCoArr l r b -> do
        let nm = if varFreeInTy 0 b then freshLocal "c" sc else "_"
        sl <- renderTy env sc l
        sr <- renderTy env sc r
        sb <- renderTy env (pushLocal nm Nothing sc) b
        Right ("(" ++ nm ++ " :: " ++ sl ++ " ~ " ++ sr ++ ") => " ++ sb)
    TCoArrR l r b -> do
        let nm = if varFreeInTy 0 b then freshLocal "c" sc else "_"
        sl <- renderTy env sc l
        sr <- renderTy env sc r
        sb <- renderTy env (pushLocal nm Nothing sc) b
        Right ("(" ++ nm ++ " :: " ++ sl ++ " ~R " ++ sr ++ ") => " ++ sb)
    TExists fl k b -> do
        let nm = freshLocal "w" sc
        sk <- renderKind env sc k
        sb <- renderTy env (pushLocal nm Nothing sc) b
        case fl of
            ExplicitExists -> Right ("exists (" ++ nm ++ " :: " ++ sk ++ "). " ++ sb)
            ImplicitExists -> Right ("exists [implicit] (" ++ nm ++ " :: " ++ sk ++ "). " ++ sb)
    TFam f args -> do
        fnm <- diName <$> lookupDeclInfo env f
        sargs <- traverse (renderTyAtom env sc) args
        Right (unwords ("fam" : fnm : sargs))
    THidden e -> do
        se <- renderExprAtom env sc e
        Right ("hidden " ++ se)
    TCApp f c -> do
        fs <- renderTyAtom env sc f
        cs <- renderCoAtom env sc c
        Right ("tcapp " ++ fs ++ " " ++ cs)
    TPro d j ts fs -> do
        cname <- lookupConName env d j
        sts <- traverse (\t -> ("@" ++) <$> renderTyAtom env sc t) ts
        sfs <- traverse (renderTyAtom env sc) fs
        Right (unwords (("'" ++ cname) : sts ++ sfs))
    TTm e -> do
        se <- renderExpr env sc e
        Right ("[" ++ se ++ "]")
    TCast t kco -> do
        st <- renderTyApp env sc t
        sk <- renderKCoAtom env sc kco
        Right (st ++ " |>K " ++ sk)
    TSize -> Left "sized types are not yet supported in .dhs surface syntax (Merge #25b)"
    TExtSize -> Left "sized types are not yet supported in .dhs surface syntax (Merge #25b)"
    TSize0 -> Left "sized types are not yet supported in .dhs surface syntax (Merge #25b)"
    TSizeUp{} -> Left "sized types are not yet supported in .dhs surface syntax (Merge #25b)"
    TSizeMax{} -> Left "sized types are not yet supported in .dhs surface syntax (Merge #25b)"
    TSizeFin{} -> Left "sized types are not yet supported in .dhs surface syntax (Merge #25b)"
    TSizeInfty -> Left "sized types are not yet supported in .dhs surface syntax (Merge #25b)"
    TSizeLt{} -> Left "sized types are not yet supported in .dhs surface syntax (Merge #25b)"
    TSizeLe{} -> Left "sized types are not yet supported in .dhs surface syntax (Merge #25b)"
    TSizeSub{} -> Left "sized types are not yet supported in .dhs surface syntax (Merge #25b)"
    TDelayed{} -> Left "sized types are not yet supported in .dhs surface syntax (Merge #25b)"
    TSizeArr{} -> Left "sized types are not yet supported in .dhs surface syntax (Merge #25b)"

renderTyApp :: RenderEnv -> Scope -> Ty -> Either String String
renderTyApp env sc t = case t of
    TVar{} -> renderTy env sc t
    TMatchability -> Right "Matchability"
    TMultiplicity -> Right "Multiplicity"
    TMultOne -> Right "One"
    TMultMany -> Right "Many"
    TPrim p -> Right (renderPrimTy p)
    TCon{} -> renderTy env sc t
    TApp{} -> renderTy env sc t
    TTm{} -> renderTy env sc t
    _ -> do
        s <- renderTy env sc t
        Right ("(" ++ s ++ ")")

renderTyAtom :: RenderEnv -> Scope -> Ty -> Either String String
renderTyAtom env sc t = case t of
    TVar{} -> renderTy env sc t
    TMatchability -> Right "Matchability"
    TMultiplicity -> Right "Multiplicity"
    TMultOne -> Right "One"
    TMultMany -> Right "Many"
    TPrim p -> Right (renderPrimTy p)
    TCon{} -> renderTy env sc t
    TPro d j [] [] -> ("'" ++) <$> lookupConName env d j
    TFam f [] -> ("fam " ++) . diName <$> lookupDeclInfo env f
    TTm{} -> renderTy env sc t
    _ -> do
        s <- renderTy env sc t
        Right ("(" ++ s ++ ")")

renderBraceList :: [String] -> String
renderBraceList [] = "{ }"
renderBraceList xs = "{ " ++ intercalate "; " xs ++ " }"

renderCoVar :: String -> String
renderCoVar nm
    | nm `Set.member` coKeywords = "var " ++ nm
    | otherwise = nm

renderKCo :: RenderEnv -> Scope -> KCo -> Either String String
renderKCo env sc = \case
    KCoRefl k -> ("krefl " ++) <$> renderKindAtom env sc k
    KCoSym k -> ("ksym " ++) <$> renderKCoAtom env sc k
    KCoTrans k1 k2 -> do
        s1 <- renderKCoAtom env sc k1
        s2 <- renderKCoAtom env sc k2
        Right ("ktrans " ++ s1 ++ " " ++ s2)
    KCoTy c -> ("kty " ++) <$> renderCoAtom env sc c
    KCoFunK cm k1 k2 -> do
        let nm = freshLocal "k" sc
        scm <- renderCoAtom env sc cm
        s1 <- renderKCo env sc k1
        s2 <- renderKCoAtom env (pushLocal nm Nothing sc) k2
        Right ("kfun " ++ scm ++ " (" ++ nm ++ " :: " ++ s1 ++ ") " ++ s2)
    KCoCoFun e1 e2 kb -> do
        let nm = freshLocal "c" sc
        s1 <- renderCo env sc e1
        s2 <- renderCo env sc e2
        skb <- renderKCoAtom env (pushLocal nm Nothing sc) kb
        Right ("kcoFun (" ++ nm ++ " :: " ++ s1 ++ " ~ " ++ s2 ++ ") " ++ skb)
    KCoAllDom r -> ("kallDom " ++) <$> renderRCoAtom env sc r

renderKCoAtom :: RenderEnv -> Scope -> KCo -> Either String String
renderKCoAtom env sc kco = do
    s <- renderKCo env sc kco
    Right ("(" ++ s ++ ")")

renderCo :: RenderEnv -> Scope -> Co -> Either String String
renderCo env sc = \case
    CoVar n -> renderCoVar <$> lookupScope sc n
    CoRefl t -> ("refl " ++) <$> renderTyAtom env sc t
    CoSym c -> ("sym " ++) <$> renderCoAtom env sc c
    CoTrans c1 c2 -> do
        s1 <- renderCoAtom env sc c1
        s2 <- renderCoAtom env sc c2
        Right ("trans " ++ s1 ++ " " ++ s2)
    CoCon d cs -> do
        dnm <- diName <$> lookupDeclInfo env d
        scs <- traverse (renderCoAtom env sc) cs
        Right (unwords ("con" : dnm : scs))
    CoFamily f idx ts lhs -> do
        fnm <- diName <$> lookupDeclInfo env f
        sts <- traverse (renderTy env sc) ts
        slhs <- traverse (renderTy env sc) lhs
        Right ("family " ++ fnm ++ " " ++ show (natToInt idx) ++ " " ++ renderBraceList sts ++ " " ++ renderBraceList slhs)
    CoFamilyCong f cs -> do
        fnm <- diName <$> lookupDeclInfo env f
        scs <- traverse (renderCoAtom env sc) cs
        Right (unwords ("familyCong" : fnm : scs))
    CoPro d j ts cs -> do
        cname <- lookupConName env d j
        sts <- traverse (\t -> ("@" ++) <$> renderTyAtom env sc t) ts
        scs <- traverse (renderCoAtom env sc) cs
        Right (unwords ("pro" : cname : sts ++ scs))
    CoApp c1 c2 -> do
        s1 <- renderCoAtom env sc c1
        s2 <- renderCoAtom env sc c2
        Right ("app " ++ s1 ++ " " ++ s2)
    CoCApp c0 c1 c2 -> do
        s0 <- renderCoAtom env sc c0
        s1 <- renderCoAtom env sc c1
        s2 <- renderCoAtom env sc c2
        Right ("capp " ++ s0 ++ " " ++ s1 ++ " " ++ s2)
    CoAppL c -> ("appL " ++) <$> renderCoAtom env sc c
    CoAppR c -> ("appR " ++) <$> renderCoAtom env sc c
    CoNth k c -> do
        sc' <- renderCoAtom env sc c
        Right ("nth " ++ show (natToInt k) ++ " " ++ sc')
    CoStep e1 e2 -> do
        s1 <- renderExprAtom env sc e1
        s2 <- renderExprAtom env sc e2
        Right ("step " ++ s1 ++ " " ++ s2)
    CoCall fn cs -> do
        sfn <- renderExprAtom env sc fn
        scs <- traverse (renderCoAtom env sc) cs
        Right (unwords ("call" : sfn : scs))
    CoFunExt d f g p -> do
        dnm <- diName <$> lookupDeclInfo env d
        sf <- renderTyAtom env sc f
        sg <- renderTyAtom env sc g
        sp <- renderExprAtom env sc p
        Right (unwords ["funext", dnm, sf, sg, sp])
    CoCase q cr cs cks -> do
        sr <- renderCoAtom env sc cr
        ss <- renderCoAtom env sc cs
        sks <- traverse (renderCo env sc) cks
        if isManyTy q
            then Right ("caseCo " ++ sr ++ " " ++ ss ++ " " ++ renderBraceList sks)
            else do
                sq <- renderTyAtom env sc q
                Right ("caseMultCo " ++ sq ++ " " ++ sr ++ " " ++ ss ++ " " ++ renderBraceList sks)
    CoCaseR q ci ck1 ck2 cr cs cks -> do
        si <- renderCoAtom env sc ci
        sk1 <- renderCoAtom env sc ck1
        sk2 <- renderCoAtom env sc ck2
        sr <- renderCoAtom env sc cr
        ss <- renderCoAtom env sc cs
        sks <- traverse (renderCo env sc) cks
        if isManyTy q
            then Right ("caseRCo " ++ unwords [si, sk1, sk2, sr, ss, renderBraceList sks])
            else do
                sq <- renderTyAtom env sc q
                Right ("caseRMultCo " ++ unwords [sq, si, sk1, sk2, sr, ss, renderBraceList sks])
    CoFieldR j k xs kos es rco -> do
        sxs <- traverse (renderTy env sc) xs
        skos <- traverse (renderRArg env sc) kos
        ses <- traverse (renderExpr env sc) es
        sr <- renderRCoAtom env sc rco
        Right
            ( "fieldR "
                ++ show (natToInt j)
                ++ " "
                ++ show (natToInt k)
                ++ " "
                ++ renderBraceList sxs
                ++ " "
                ++ renderBraceList skos
                ++ " "
                ++ renderBraceList ses
                ++ " "
                ++ sr
            )
    CoCoArrL r -> ("coArrL " ++) <$> renderRCoAtom env sc r
    CoCoArrR r -> ("coArrR " ++) <$> renderRCoAtom env sc r
    CoKindDom k -> ("kindDom " ++) <$> renderKCoAtom env sc k
    CoMultMul c1 c2 -> do
        s1 <- renderCoAtom env sc c1
        s2 <- renderCoAtom env sc c2
        Right ("multMul " ++ s1 ++ " " ++ s2)
    CoSelMult c -> ("selMult " ++) <$> renderCoAtom env sc c
    CoSelMultR r -> ("selMultR " ++) <$> renderRCoAtom env sc r
    CoArr _ mf cpi c1 c2 -> do
        s1 <- renderCoAtom env sc c1
        s2 <- renderCoAtom env sc c2
        if cpi == CoRefl TMultMany
            then
                if isUnmatchableTy mf
                    then Right ("arr " ++ s1 ++ " " ++ s2)
                    else do
                        smf <- renderTyAtom env sc mf
                        Right ("arrFlag " ++ smf ++ " " ++ s1 ++ " " ++ s2)
            else do
                spi <- renderCoAtom env sc cpi
                if isUnmatchableTy mf
                    then Right ("arrMult " ++ spi ++ " " ++ s1 ++ " " ++ s2)
                    else do
                        smf <- renderTyAtom env sc mf
                        Right ("arrFlagMult " ++ smf ++ " " ++ spi ++ " " ++ s1 ++ " " ++ s2)
    CoAll _ mf k c -> do
        let nm = freshLocal "a" sc
        sk <- renderKind env sc k
        sc' <- renderCoAtom env (pushLocal nm Nothing sc) c
        if isUnmatchableTy mf
            then Right ("all (" ++ nm ++ " :: " ++ sk ++ ") " ++ sc')
            else do
                smf <- renderTyAtom env sc mf
                Right ("allFlag " ++ smf ++ " (" ++ nm ++ " :: " ++ sk ++ ") " ++ sc')
    CoAllD _ cm kco c -> do
        let nm = freshLocal "a" sc
        scm <- renderCoAtom env sc cm
        sk <- renderKCo env sc kco
        sc' <- renderCoAtom env (pushLocal nm Nothing sc) c
        Right ("allD " ++ scm ++ " (" ++ nm ++ " :: " ++ sk ++ ") " ++ sc')
    CoExists fl c -> do
        sc' <- renderCoAtom env sc c
        Right ("exists " ++ renderExistsFlag fl ++ " " ++ sc')
    CoPi _ vl vr mp a c -> do
        let nm = freshLocal "x" sc
        sa <- renderTy env sc a
        sc' <- renderCoAtom env (pushLocal nm (Just a) sc) c
        if isManyTy mp
            then Right ("pi " ++ renderRetVis vl ++ " " ++ renderRetVis vr ++ " (" ++ nm ++ " :: " ++ sa ++ ") " ++ sc')
            else do
                smp <- renderTyAtom env sc mp
                Right ("piMult " ++ renderRetVis vl ++ " " ++ renderRetVis vr ++ " " ++ smp ++ " (" ++ nm ++ " :: " ++ sa ++ ") " ++ sc')
    CoPiD _ vl vr cpi c1 c2 -> do
        let nm = freshLocal "x" sc
        s1 <- renderCo env sc c1
        s2 <- renderCoAtom env (pushLocal nm Nothing sc) c2
        if cpi == CoRefl TMultMany
            then Right ("piD " ++ renderRetVis vl ++ " " ++ renderRetVis vr ++ " (" ++ nm ++ " :: " ++ s1 ++ ") " ++ s2)
            else do
                spi <- renderCoAtom env sc cpi
                Right ("piDMult " ++ renderRetVis vl ++ " " ++ renderRetVis vr ++ " " ++ spi ++ " (" ++ nm ++ " :: " ++ s1 ++ ") " ++ s2)
    CoCoArr e1 e2 b -> do
        let nm = freshLocal "c" sc
        s1 <- renderCo env sc e1
        s2 <- renderCo env sc e2
        sb <- renderCoAtom env (pushLocal nm Nothing sc) b
        Right ("coArr (" ++ nm ++ " :: " ++ s1 ++ " ~ " ++ s2 ++ ") " ++ sb)
    CoPiDom c -> ("piDom " ++) <$> renderCoAtom env sc c
    CoDom c -> ("dom " ++) <$> renderCoAtom env sc c
    CoCod c -> ("cod " ++) <$> renderCoAtom env sc c
    CoInst c1 c2 -> do
        s1 <- renderCoAtom env sc c1
        s2 <- renderCoAtom env sc c2
        Right ("inst " ++ s1 ++ " " ++ s2)
    CoInstR c1 c2 -> do
        s1 <- renderCoAtom env sc c1
        s2 <- renderCoAtom env sc c2
        Right ("instR " ++ s1 ++ " " ++ s2)
    CoCoInst c1 c2 c3 -> do
        s1 <- renderCoAtom env sc c1
        s2 <- renderCoAtom env sc c2
        s3 <- renderCoAtom env sc c3
        Right ("coInst " ++ s1 ++ " " ++ s2 ++ " " ++ s3)
    CoGRefl t c -> do
        st <- renderTyAtom env sc t
        sc' <- renderCoAtom env sc c
        Right ("grefl " ++ st ++ " " ++ sc')
    CoGReflFun t kco -> do
        st <- renderTyAtom env sc t
        sk <- renderKCoAtom env sc kco
        Right ("greflFun " ++ st ++ " " ++ sk)
    CoLam _ mp ca cb -> do
        let nm = freshLocal "x" sc
        sa <- renderCo env sc ca
        sb <- renderCoAtom env (pushLocal nm Nothing sc) cb
        if isManyTy mp
            then Right ("lamCo (" ++ nm ++ " :: " ++ sa ++ ") " ++ sb)
            else do
                smp <- renderTyAtom env sc mp
                Right ("lamMultCo " ++ smp ++ " (" ++ nm ++ " :: " ++ sa ++ ") " ++ sb)
    CoLamR _ vl vr mp ca cb -> do
        let nm = freshLocal "x" sc
        sa <- renderCo env sc ca
        sb <- renderCoAtom env (pushLocal nm Nothing sc) cb
        if isManyTy mp
            then Right ("lamRCo " ++ renderRetVis vl ++ " " ++ renderRetVis vr ++ " (" ++ nm ++ " :: " ++ sa ++ ") " ++ sb)
            else do
                smp <- renderTyAtom env sc mp
                Right ("lamRMultCo " ++ renderRetVis vl ++ " " ++ renderRetVis vr ++ " " ++ smp ++ " (" ++ nm ++ " :: " ++ sa ++ ") " ++ sb)
    CoTLam _ kco cb -> do
        let nm = freshLocal "a" sc
        sk <- renderKCo env sc kco
        sb <- renderCoAtom env (pushLocal nm Nothing sc) cb
        Right ("tlamCo (" ++ nm ++ " :: " ++ sk ++ ") " ++ sb)
    CoCoLam e1 e2 cb -> do
        let nm = freshLocal "c" sc
        s1 <- renderCo env sc e1
        s2 <- renderCo env sc e2
        sb <- renderCoAtom env (pushLocal nm Nothing sc) cb
        Right ("coLamCo (" ++ nm ++ " :: " ++ s1 ++ " ~ " ++ s2 ++ ") " ++ sb)
    CoFix ca cb -> do
        let nm = freshLocal "f" sc
        sa <- renderCo env sc ca
        sb <- renderCoAtom env (pushLocal nm Nothing sc) cb
        Right ("fixCo (" ++ nm ++ " :: " ++ sa ++ ") " ++ sb)
    CoLet mp ca ce cb -> do
        let nm = freshLocal "x" sc
        sa <- renderCo env sc ca
        se <- renderCoAtom env sc ce
        sb <- renderCoAtom env (pushLocal nm Nothing sc) cb
        if isManyTy mp
            then Right ("letCo (" ++ nm ++ " :: " ++ sa ++ ") " ++ se ++ " " ++ sb)
            else do
                smp <- renderTyAtom env sc mp
                Right ("letMultCo " ++ smp ++ " (" ++ nm ++ " :: " ++ sa ++ ") " ++ se ++ " " ++ sb)
    CoAbsurd dr c1 c2 -> do
        sr <- renderCoAtom env sc dr
        s1 <- renderCoAtom env sc c1
        s2 <- renderCoAtom env sc c2
        Right ("absurdCo " ++ sr ++ " " ++ s1 ++ " " ++ s2)
    CoSizeUp{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    CoSizeUpDom{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    CoSizeMax{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    CoSizeFin{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    CoSizeFinDom{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    CoSizeLt{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    CoSizeLe{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    CoSizeOrdL{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    CoSizeOrdR{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    CoSizeSub{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    CoSizeSubL{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    CoSizeSubR{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    CoDelayed{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    CoDelayedSize{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    CoDelayedFn{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    CoSizeArr{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    CoSizeArrDom{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    CoSizeArrCod{} -> Left "sized coercions are not yet supported in .dhs surface syntax (Merge #25b)"

renderCoAtom :: RenderEnv -> Scope -> Co -> Either String String
renderCoAtom env sc = \case
    CoVar n -> lookupScope sc n
    other -> do
        s <- renderCo env sc other
        Right ("(" ++ s ++ ")")

renderRArg :: RenderEnv -> Scope -> RArg -> Either String String
renderRArg env sc = \case
    RANom c -> do
        sc' <- renderCo env sc c
        Right ("(nom " ++ sc' ++ ")")
    RARep r -> do
        sr <- renderRCo env sc r
        Right ("(rep " ++ sr ++ ")")
    RAPhant t1 t2 -> do
        s1 <- renderTyAtom env sc t1
        s2 <- renderTyAtom env sc t2
        Right ("(phant " ++ s1 ++ " " ++ s2 ++ ")")
    RASizeOrd{} -> Left "sized representational arguments are not yet supported in .dhs surface syntax (Merge #25b)"
    RASizeSub{} -> Left "sized representational arguments are not yet supported in .dhs surface syntax (Merge #25b)"

renderRCo :: RenderEnv -> Scope -> RCo -> Either String String
renderRCo env sc = \case
    RCoVar n -> renderCoVar <$> lookupScope sc n
    RCoRefl t -> ("refl " ++) <$> renderTyAtom env sc t
    RCoPackPush tl tr e r -> do
        stl <- renderTyAtom env sc tl
        str <- renderTyAtom env sc tr
        se <- renderExprAtom env sc e
        sr <- renderRCoAtom env sc r
        Right ("packPush " ++ unwords [stl, str, se, sr])
    RCoReplay tl tr e1 e2 -> do
        stl <- renderTyAtom env sc tl
        str <- renderTyAtom env sc tr
        se1 <- renderExprAtom env sc e1
        se2 <- renderExprAtom env sc e2
        Right ("replay " ++ unwords [stl, str, se1, se2])
    RCoSym r -> ("sym " ++) <$> renderRCoAtom env sc r
    RCoTrans r1 r2 -> do
        s1 <- renderRCoAtom env sc r1
        s2 <- renderRCoAtom env sc r2
        Right ("trans " ++ s1 ++ " " ++ s2)
    RCoSub c -> ("sub " ++) <$> renderCoAtom env sc c
    RCoNew d ts -> do
        dnm <- diName <$> lookupDeclInfo env d
        sts <- traverse (\t -> ("@" ++) <$> renderTyAtom env sc t) ts
        Right (unwords ("new" : dnm : sts))
    RCoCon d rargs -> do
        dnm <- diName <$> lookupDeclInfo env d
        sas <- traverse (renderRArg env sc) rargs
        Right (unwords ("con" : dnm : sas))
    RCoApp r c -> do
        sr <- renderRCoAtom env sc r
        sc' <- renderCoAtom env sc c
        Right ("app " ++ sr ++ " " ++ sc')
    RCoArr _ mf cpi r1 r2 -> do
        s1 <- renderRCoAtom env sc r1
        s2 <- renderRCoAtom env sc r2
        if cpi == CoRefl TMultMany
            then
                if isUnmatchableTy mf
                    then Right ("arr " ++ s1 ++ " " ++ s2)
                    else do
                        smf <- renderTyAtom env sc mf
                        Right ("arrFlag " ++ smf ++ " " ++ s1 ++ " " ++ s2)
            else do
                spi <- renderCoAtom env sc cpi
                if isUnmatchableTy mf
                    then Right ("arrMult " ++ spi ++ " " ++ s1 ++ " " ++ s2)
                    else do
                        smf <- renderTyAtom env sc mf
                        Right ("arrFlagMult " ++ smf ++ " " ++ spi ++ " " ++ s1 ++ " " ++ s2)
    RCoAll _ mf k r -> do
        let nm = freshLocal "a" sc
        sk <- renderKind env sc k
        sr <- renderRCoAtom env (pushLocal nm Nothing sc) r
        if isUnmatchableTy mf
            then Right ("all (" ++ nm ++ " :: " ++ sk ++ ") " ++ sr)
            else do
                smf <- renderTyAtom env sc mf
                Right ("allFlag " ++ smf ++ " (" ++ nm ++ " :: " ++ sk ++ ") " ++ sr)
    RCoAllD _ cm kco r -> do
        let nm = freshLocal "a" sc
        scm <- renderCoAtom env sc cm
        sk <- renderKCo env sc kco
        sr <- renderRCoAtom env (pushLocal nm Nothing sc) r
        Right ("allD " ++ scm ++ " (" ++ nm ++ " :: " ++ sk ++ ") " ++ sr)
    RCoExists fl r -> do
        sr <- renderRCoAtom env sc r
        Right ("exists " ++ renderExistsFlag fl ++ " " ++ sr)
    RCoPi _ vl vr mp a r -> do
        let nm = freshLocal "x" sc
        sa <- renderTy env sc a
        sr <- renderRCoAtom env (pushLocal nm (Just a) sc) r
        if isManyTy mp
            then Right ("pi " ++ renderRetVis vl ++ " " ++ renderRetVis vr ++ " (" ++ nm ++ " :: " ++ sa ++ ") " ++ sr)
            else do
                smp <- renderTyAtom env sc mp
                Right ("piMult " ++ renderRetVis vl ++ " " ++ renderRetVis vr ++ " " ++ smp ++ " (" ++ nm ++ " :: " ++ sa ++ ") " ++ sr)
    RCoPiD _ vl vr cpi c r -> do
        let nm = freshLocal "x" sc
        sc' <- renderCo env sc c
        sr <- renderRCoAtom env (pushLocal nm Nothing sc) r
        if cpi == CoRefl TMultMany
            then Right ("piD " ++ renderRetVis vl ++ " " ++ renderRetVis vr ++ " (" ++ nm ++ " :: " ++ sc' ++ ") " ++ sr)
            else do
                spi <- renderCoAtom env sc cpi
                Right ("piDMult " ++ renderRetVis vl ++ " " ++ renderRetVis vr ++ " " ++ spi ++ " (" ++ nm ++ " :: " ++ sc' ++ ") " ++ sr)
    RCoDom r -> ("dom " ++) <$> renderRCoAtom env sc r
    RCoCod r -> ("cod " ++) <$> renderRCoAtom env sc r
    RCoInst r t -> do
        sr <- renderRCoAtom env sc r
        st <- renderTyAtom env sc t
        Right ("inst " ++ sr ++ " " ++ st)
    RCoInstK r t -> do
        sr <- renderRCoAtom env sc r
        st <- renderTyAtom env sc t
        Right ("instK " ++ sr ++ " " ++ st)
    RCoInstArr r t -> do
        sr <- renderRCoAtom env sc r
        st <- renderTyAtom env sc t
        Right ("instArr " ++ sr ++ " " ++ st)
    RCoPiDom r -> ("piDom " ++) <$> renderRCoAtom env sc r
    RCoFunDom r -> ("funDom " ++) <$> renderRCoAtom env sc r
    RCoFunInst r e -> do
        sr <- renderRCoAtom env sc r
        se <- renderExprAtom env sc e
        Right ("funInst " ++ sr ++ " " ++ se)
    RCoInstR r e -> do
        sr <- renderRCoAtom env sc r
        se <- renderExprAtom env sc e
        Right ("instR " ++ sr ++ " " ++ se)
    RCoCoInst r c -> do
        sr <- renderRCoAtom env sc r
        sc' <- renderCoAtom env sc c
        Right ("coInst " ++ sr ++ " " ++ sc')
    RCoRCoArrL r -> ("rcoArrL " ++) <$> renderRCoAtom env sc r
    RCoRCoArrR r -> ("rcoArrR " ++) <$> renderRCoAtom env sc r
    RCoRCoInst r1 r2 -> do
        s1 <- renderRCoAtom env sc r1
        s2 <- renderRCoAtom env sc r2
        Right ("rcoInst " ++ s1 ++ " " ++ s2)
    RCoField j k xs kos es rco -> do
        sxs <- traverse (renderTy env sc) xs
        skos <- traverse (renderRArg env sc) kos
        ses <- traverse (renderExpr env sc) es
        sr <- renderRCoAtom env sc rco
        Right
            ( "field "
                ++ show (natToInt j)
                ++ " "
                ++ show (natToInt k)
                ++ " "
                ++ renderBraceList sxs
                ++ " "
                ++ renderBraceList skos
                ++ " "
                ++ renderBraceList ses
                ++ " "
                ++ sr
            )
    RCoSizeArr{} -> Left "sized representational coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    RCoSizeArrCod{} -> Left "sized representational coercions are not yet supported in .dhs surface syntax (Merge #25b)"
    RCoSoloField r -> ("soloField " ++) <$> renderRCoAtom env sc r

renderRCoAtom :: RenderEnv -> Scope -> RCo -> Either String String
renderRCoAtom env sc = \case
    RCoVar n -> lookupScope sc n
    other -> do
        s <- renderRCo env sc other
        Right ("(" ++ s ++ ")")

renderSubMultCo :: RenderEnv -> Scope -> SubMultCo -> Either String String
renderSubMultCo env sc = \case
    SMCoRefl t -> ("smRefl " ++) <$> renderTyAtom env sc t
    SMCoOne _ mf w a b -> do
        smf <- renderTyAtom env sc mf
        sw <- renderTyAtom env sc w
        sa <- renderTyAtom env sc a
        sb <- renderTyAtom env sc b
        Right ("smOne " ++ unwords [smf, sw, sa, sb])
    SMCoArr _ mf mp sc1 sc2 -> do
        smf <- renderTyAtom env sc mf
        smp <- renderTyAtom env sc mp
        s1 <- renderSubMultCoAtom env sc sc1
        s2 <- renderSubMultCoAtom env sc sc2
        Right ("smArr " ++ unwords [smf, smp, s1, s2])
    SMCoAll _ mf k body -> do
        let nm = freshLocal "a" sc
        smf <- renderTyAtom env sc mf
        sk <- renderKind env sc k
        sb <- renderSubMultCoAtom env (pushLocal nm Nothing sc) body
        Right ("smAll " ++ smf ++ " (" ++ nm ++ " :: " ++ sk ++ ") " ++ sb)
    SMCoPi _ vis mp a body -> do
        let nm = freshLocal "x" sc
        smp <- renderTyAtom env sc mp
        sa <- renderTy env sc a
        sb <- renderSubMultCoAtom env (pushLocal nm (Just a) sc) body
        Right ("smPi " ++ renderRetVis vis ++ " " ++ smp ++ " (" ++ nm ++ " :: " ++ sa ++ ") " ++ sb)
    SMCoTrans sc1 sc2 -> do
        s1 <- renderSubMultCoAtom env sc sc1
        s2 <- renderSubMultCoAtom env sc sc2
        Right ("smTrans " ++ s1 ++ " " ++ s2)

renderSubMultCoAtom :: RenderEnv -> Scope -> SubMultCo -> Either String String
renderSubMultCoAtom env sc smc = do
    s <- renderSubMultCo env sc smc
    Right ("(" ++ s ++ ")")

--------------------------------------------------------------------------------
-- Idiomatic case / caseR peeling (exact-match verification before unwrapping)
--------------------------------------------------------------------------------

slotFieldPis :: Ty -> [Slot] -> [Arg] -> [Ty]
slotFieldPis _ [] _ = []
slotFieldPis q (SEx _ : slots) argEnv =
    slotFieldPis (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero argEnv)
slotFieldPis q (SEq _ : slots) argEnv =
    slotFieldPis (shiftTy Zero q) slots (ArgCo (CoVar Zero) : shiftArgs Zero argEnv)
slotFieldPis q (SEqR _ : slots) argEnv =
    slotFieldPis (shiftTy Zero q) slots (shiftArgs Zero argEnv)
slotFieldPis q (SPrimField _ : slots) argEnv =
    slotFieldPis q slots argEnv
slotFieldPis q (SSizeOrd _ _ _ _ : slots) argEnv =
    slotFieldPis (shiftTy Zero q) slots (shiftArgs Zero argEnv)
slotFieldPis q (SField fieldPi _ : slots) argEnv =
    caseFieldMult q (substParamsD Zero argEnv fieldPi)
        : slotFieldPis (shiftTy Zero q) slots (ArgTy (TVar Zero) : shiftArgs Zero argEnv)

peelCaseAlt :: Ty -> [Slot] -> [Arg] -> Ty -> Scope -> Expr -> Maybe ([String], Scope, Expr)
peelCaseAlt _ [] _ _ sc body = Just ([], sc, body)
peelCaseAlt q (SEx k : slots) argEnv r sc (ETLam _ kGot inner)
    | kGot == substParamsKindD Zero argEnv k =
        let nm = freshLocal "e" sc
            argEnv' = ArgTy (TVar Zero) : shiftArgs Zero argEnv
         in do
                (nms, sc', body) <- peelCaseAlt (shiftTy Zero q) slots argEnv' (shiftTy Zero r) (pushLocal nm Nothing sc) inner
                Just (nm : nms, sc', body)
peelCaseAlt q (SEq (MkEqn l rt) : slots) argEnv r sc (ECoLam lGot rtGot inner)
    | lGot == substParamsD Zero argEnv l && rtGot == substParamsD Zero argEnv rt =
        let nm = freshLocal "c" sc
            argEnv' = ArgCo (CoVar Zero) : shiftArgs Zero argEnv
         in do
                (nms, sc', body) <- peelCaseAlt (shiftTy Zero q) slots argEnv' (shiftTy Zero r) (pushLocal nm Nothing sc) inner
                Just (nm : nms, sc', body)
peelCaseAlt q (SEqR (MkEqn l rt) : slots) argEnv r sc (ECoLamR lGot rtGot inner)
    | lGot == substParamsD Zero argEnv l && rtGot == substParamsD Zero argEnv rt =
        let nm = freshLocal "c" sc
            argEnv' = shiftArgs Zero argEnv
         in do
                (nms, sc', body) <- peelCaseAlt (shiftTy Zero q) slots argEnv' (shiftTy Zero r) (pushLocal nm Nothing sc) inner
                Just (nm : nms, sc', body)
peelCaseAlt q (SPrimField p : slots) argEnv r sc (ELam ModeP mpGot argTyGot inner)
    | mpGot == TMultMany && argTyGot == TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TMatchability (TPrim p) =
        let nm = freshLocal "p" sc
            argEnv' = shiftArgs Zero argEnv
         in do
                (nms, sc', body) <- peelCaseAlt (shiftTy Zero q) slots argEnv' (shiftTy Zero r) (pushLocal nm (Just argTyGot) sc) inner
                Just (nm : nms, sc', body)
peelCaseAlt q (SField fieldPi f : slots) argEnv r sc alt =
    let mp' = caseFieldMult q (substParamsD Zero argEnv fieldPi)
        f' = substParamsD Zero argEnv f
        argEnv' = ArgTy (TVar Zero) : shiftArgs Zero argEnv
        q' = shiftTy Zero q
        r' = shiftTy Zero r
        bodyTy = galtTy slots (slotFieldPis q' slots argEnv') argEnv' r'
        wantOrdinary = freshFlagTy Zero bodyTy
        nm = freshLocal "x" sc
     in case (wantOrdinary, alt) of
            (True, ELam _ mpGot fGot inner)
                | mpGot == mp' && fGot == f' -> do
                    (nms, sc', body) <- peelCaseAlt q' slots argEnv' r' (pushLocal nm (Just f') sc) inner
                    Just (nm : nms, sc', body)
            (False, ELamR _ Required mpGot fGot inner)
                | mpGot == mp' && fGot == f' -> do
                    (nms, sc', body) <- peelCaseAlt q' slots argEnv' r' (pushLocal nm (Just f') sc) inner
                    Just (nm : nms, sc', body)
            _ -> Nothing
peelCaseAlt _ _ _ _ _ _ = Nothing

extractVanilla :: [Slot] -> Maybe [(Ty, Ty)]
extractVanilla [] = Just []
extractVanilla (SField mp f : rest) = ((mp, f) :) <$> extractVanilla rest
extractVanilla _ = Nothing

peelCaseRAlt :: Ty -> Nat -> Nat -> [(Ty, Ty)] -> [Arg] -> Ty -> [Ty] -> [Ty] -> Scope -> Expr -> Maybe ([String], String, Scope, Expr)
peelCaseRAlt _ d j [] _ idxTy ts acc sc (ECoLam lGot rGot body)
    | lGot == idxTy && rGot == TPro d j ts (revTys acc) =
        let eqNm = freshLocal "eq" sc
         in Just ([], eqNm, pushLocal eqNm Nothing sc, body)
peelCaseRAlt q d j ((fieldPi, f) : fs) argEnv idxTy ts acc sc (ELamR _ Required mpGot fGot inner)
    | mpGot == caseFieldMult q (substParamsD Zero argEnv fieldPi) && fGot == substParamsD Zero argEnv f =
        let nm = freshLocal "x" sc
            argEnv' = ArgTy (TVar Zero) : shiftArgs Zero argEnv
         in do
                (nms, eqNm, sc', body) <-
                    peelCaseRAlt
                        (shiftTy Zero q)
                        d
                        j
                        fs
                        argEnv'
                        (shiftTy Zero idxTy)
                        (shiftTys Zero ts)
                        (TVar Zero : shiftTys Zero acc)
                        (pushLocal nm (Just fGot) sc)
                        inner
                Just (nm : nms, eqNm, sc', body)
peelCaseRAlt _ _ _ _ _ _ _ _ _ _ = Nothing

tryIdiomaticCase :: RenderEnv -> Scope -> Ty -> Expr -> Ty -> [Expr] -> Maybe (Either String String)
tryIdiomaticCase env sc q scrut resTy alts = do
    scrutTy <- inferExprTy env sc scrut
    (d, ts) <- case tConSpine scrutTy of
        IsConSpine d ts -> Just (d, ts)
        _ -> Nothing
    info <- IntMap.lookup (natToInt d) (reDecls env)
    cons <- case diDecl info of
        MkDecl _ cs -> Just cs
        _ -> Nothing
    if length cons /= length alts || length (diCons info) /= length alts
        then Nothing
        else do
            let argEnv = tyArgs (revTys ts)
            peeled <-
                traverse
                    (\(cname, MkCon slots, alt) -> (\r -> (cname, r)) <$> peelCaseAlt q slots argEnv resTy sc alt)
                    (zip3 (diCons info) cons alts)
            Just $ do
                mq <- renderOptMultPrefix env sc q
                sScrut <- renderExpr env sc scrut
                sScrutTy <- renderTy env sc scrutTy
                sResTy <- renderTy env sc resTy
                armStrs <-
                    traverse
                        ( \(cname, (bs, sc', body)) -> do
                            sBody <- renderExpr env sc' body
                            Right (unwords (cname : bs) ++ " -> " ++ sBody)
                        )
                        peeled
                Right ("case " ++ mq ++ "(" ++ sScrut ++ " :: " ++ sScrutTy ++ ") returning " ++ sResTy ++ " of " ++ renderBraceList armStrs)

tryIdiomaticCaseR :: RenderEnv -> Scope -> Ty -> Ty -> Expr -> Co -> Ty -> [Expr] -> Maybe (Either String String)
tryIdiomaticCaseR env sc q idx scrut co resTy alts
    | idx /= reflect scrut || co /= CoRefl (reflect scrut) = Nothing
    | otherwise = do
        scrutTy <- inferExprTy env sc scrut
        (d, ts) <- case tConSpine scrutTy of
            IsConSpine d ts -> Just (d, ts)
            _ -> Nothing
        info <- IntMap.lookup (natToInt d) (reDecls env)
        cons <- case diDecl info of
            MkDecl _ cs -> Just cs
            _ -> Nothing
        if length cons /= length alts || length (diCons info) /= length alts
            then Nothing
            else do
                let argEnv = tyArgs (revTys ts)
                peeled <-
                    traverse
                        ( \(j, cname, MkCon slots, alt) -> do
                            fts <- extractVanilla slots
                            r <- peelCaseRAlt q d (toNat j) fts argEnv idx ts [] sc alt
                            Just (cname, r)
                        )
                        (zip4 [0 :: Int ..] (diCons info) cons alts)
                Just $ do
                    mq <- renderOptMultPrefix env sc q
                    sScrut <- renderExpr env sc scrut
                    sScrutTy <- renderTy env sc scrutTy
                    sResTy <- renderTy env sc resTy
                    armStrs <-
                        traverse
                            ( \(cname, (bs, eqNm, sc', body)) -> do
                                sBody <- renderExpr env sc' body
                                Right (unwords (cname : bs ++ ["[" ++ eqNm ++ "]"]) ++ " -> " ++ sBody)
                            )
                            peeled
                    Right ("caseR " ++ mq ++ "(" ++ sScrut ++ " :: " ++ sScrutTy ++ ") returning " ++ sResTy ++ " of " ++ renderBraceList armStrs)
  where
    zip4 (a : as) (b : bs) (c : cs) (d' : ds) = (a, b, c, d') : zip4 as bs cs ds
    zip4 _ _ _ _ = []
    toNat :: Int -> Nat
    toNat n
        | n <= 0 = Zero
        | otherwise = Succ (toNat (n - 1))

inferCaseHint :: RenderEnv -> Scope -> Expr -> Maybe String
inferCaseHint env sc scrut = do
    scrutTy <- inferExprTy env sc scrut
    d <- case tConSpine scrutTy of
        IsConSpine d _ -> Just d
        _ -> Nothing
    diName <$> IntMap.lookup (natToInt d) (reDecls env)

--------------------------------------------------------------------------------
-- Expression rendering
--------------------------------------------------------------------------------

renderConArgs :: RenderEnv -> Scope -> [SlotTag] -> [Ty] -> [RArg] -> [Expr] -> Either String [String]
renderConArgs _ _ [] [] [] [] = Right []
renderConArgs env sc (tag : tags) xs kos es = case tag of
    TagTy -> popTy tags xs kos es
    TagTyK -> popTy tags xs kos es
    TagTyArr -> popTy tags xs kos es
    TagCo -> case kos of
        (RANom c : kos') -> do
            sc' <- renderCo env sc c
            more <- renderConArgs env sc tags xs kos' es
            Right (("{~ " ++ sc' ++ "}") : more)
        (RARep r : kos') -> do
            sr <- renderRCo env sc r
            more <- renderConArgs env sc tags xs kos' es
            Right (("{~R " ++ sr ++ "}") : more)
        _ -> Left "malformed ECon coercion argument list"
    TagTm -> popTm tags xs kos es
    TagPrim -> popTm tags xs kos es
  where
    popTy tgs (x : xs') ks' es' = do
        sx <- renderTy env sc x
        more <- renderConArgs env sc tgs xs' ks' es'
        Right (("{@" ++ sx ++ "}") : more)
    popTy _ [] _ _ = Left "malformed ECon existential type argument list"
    popTm tgs xs' ks' (e : es') = do
        se <- renderExprAtom env sc e
        more <- renderConArgs env sc tgs xs' ks' es'
        Right (se : more)
    popTm _ _ _ [] = Left "malformed ECon field expression argument list"
renderConArgs _ _ _ _ _ _ = Left "mismatched ECon slot tags and argument lists"

renderExpr :: RenderEnv -> Scope -> Expr -> Either String String
renderExpr env sc = \case
    EVar n -> lookupScope sc n
    EMatch Matchable -> Right "Matchable"
    EMatch Unmatchable -> Right "Unmatchable"
    EMultOne -> Right "One"
    EMultMany -> Right "Many"
    EMultMul e1 e2 -> do
        s1 <- renderExprAtom env sc e1
        s2 <- renderExprAtom env sc e2
        Right ("MultMul " ++ s1 ++ " " ++ s2)
    ELit lit -> Right (renderPrimLit lit)
    ELam ModeL _ _ _ -> Left "logical-mode (%L) lambdas are not yet supported in .dhs surface syntax (Merge #25b)"
    ELam ModeP mp a b -> do
        let nm = freshLocal "x" sc
        ms <- renderMultSuffix env sc mp
        sa <- renderTy env sc a
        sb <- renderExpr env (pushLocal nm (Just a) sc) b
        Right ("\\(" ++ nm ++ ms ++ " :: " ++ sa ++ ") -> " ++ sb)
    ELamR ModeL _ _ _ _ -> Left "logical-mode (%L) retained lambdas are not yet supported in .dhs surface syntax (Merge #25b)"
    ELamR ModeP vis mp a b -> do
        let nm = freshLocal "x" sc
        ms <- renderMultSuffix env sc mp
        sa <- renderTy env sc a
        sb <- renderExpr env (pushLocal nm (Just a) sc) b
        case vis of
            Required -> Right ("\\foreach (" ++ nm ++ ms ++ " :: " ++ sa ++ ") -> " ++ sb)
            Specified -> Right ("\\foreach {" ++ nm ++ ms ++ " :: " ++ sa ++ "} -> " ++ sb)
            _ -> Right ("\\foreach [" ++ renderRetVis vis ++ "] (" ++ nm ++ ms ++ " :: " ++ sa ++ ") -> " ++ sb)
    ETLam ModeL _ _ -> Left "logical-mode (%L) type lambdas are not yet supported in .dhs surface syntax (Merge #25b)"
    ETLam ModeP k b -> do
        let nm = freshLocal "a" sc
        sk <- renderKind env sc k
        sb <- renderExpr env (pushLocal nm Nothing sc) b
        Right ("/\\(" ++ nm ++ " :: " ++ sk ++ ") -> " ++ sb)
    ECoLam l r b -> do
        let nm = freshLocal "c" sc
        sl <- renderTy env sc l
        sr <- renderTy env sc r
        sb <- renderExpr env (pushLocal nm Nothing sc) b
        Right ("\\~(" ++ nm ++ " :: " ++ sl ++ " ~ " ++ sr ++ ") -> " ++ sb)
    ECoLamR l r b -> do
        let nm = freshLocal "c" sc
        sl <- renderTy env sc l
        sr <- renderTy env sc r
        sb <- renderExpr env (pushLocal nm Nothing sc) b
        Right ("\\~R(" ++ nm ++ " :: " ++ sl ++ " ~R " ++ sr ++ ") -> " ++ sb)
    EApp f a -> do
        sf <- renderExprApp env sc f
        sa <- renderExprAtom env sc a
        Right (sf ++ " " ++ sa)
    ETApp f t -> do
        sf <- renderExprApp env sc f
        st <- renderTyAtom env sc t
        Right (sf ++ " @" ++ st)
    ECoApp f c -> do
        sf <- renderExprApp env sc f
        sc' <- renderCo env sc c
        Right (sf ++ " {~ " ++ sc' ++ "}")
    ECoAppR f r -> do
        sf <- renderExprApp env sc f
        sr <- renderRCo env sc r
        Right (sf ++ " {~R " ++ sr ++ "}")
    ECast e c -> do
        se <- renderExprAtom env sc e
        sc' <- renderCoAtom env sc c
        Right ("cast " ++ se ++ " " ++ sc')
    ECastR e (RCoSym (RCoNew d ts)) -> do
        dnm <- diName <$> lookupDeclInfo env d
        sts <- traverse (\t -> ("@" ++) <$> renderTyAtom env sc t) ts
        se <- renderExprAtom env sc e
        Right (unwords ("wrap" : dnm : sts ++ [se]))
    ECastR e (RCoNew d ts) -> do
        dnm <- diName <$> lookupDeclInfo env d
        sts <- traverse (\t -> ("@" ++) <$> renderTyAtom env sc t) ts
        se <- renderExprAtom env sc e
        Right (unwords ("unwrap" : dnm : sts ++ [se]))
    ECastR e r -> do
        se <- renderExprAtom env sc e
        sr <- renderRCoAtom env sc r
        Right ("castR " ++ se ++ " " ++ sr)
    ESubMult e smc -> do
        se <- renderExprAtom env sc e
        ssc <- renderSubMultCoAtom env sc smc
        Right ("submult " ++ se ++ " " ++ ssc)
    ECon d j ts ord xs kos es -> do
        cname <- lookupConName env d j
        sts <- traverse (\t -> ("@" ++) <$> renderTyAtom env sc t) ts
        sargs <- renderConArgs env sc ord xs kos es
        Right (unwords (cname : sts ++ sargs))
    ECase q scrut resTy alts ->
        case if reInDecl env then Nothing else tryIdiomaticCase env sc q scrut resTy alts of
            Just res -> res
            Nothing -> do
                mq <- renderOptMultPrefix env sc q
                sScrut <- renderExpr env sc scrut
                sRes <- renderTy env sc resTy
                sAlts <- traverse (renderExpr env sc) alts
                let hint = maybe "" (\dnm -> "@" ++ dnm ++ " ") (inferCaseHint env sc scrut)
                Right ("caseRaw " ++ hint ++ mq ++ sScrut ++ " returning " ++ sRes ++ " of " ++ renderBraceList sAlts)
    ECaseR q idx scrut co resTy alts ->
        case if reInDecl env then Nothing else tryIdiomaticCaseR env sc q idx scrut co resTy alts of
            Just res -> res
            Nothing -> do
                mq <- renderOptMultPrefix env sc q
                sIdx <- renderTyAtom env sc idx
                sScrut <- renderExprAtom env sc scrut
                sCo <- renderCoAtom env sc co
                sRes <- renderTy env sc resTy
                sAlts <- traverse (renderExpr env sc) alts
                let hint = maybe "" (\dnm -> "@" ++ dnm ++ " ") (inferCaseHint env sc scrut)
                Right ("caseRRaw " ++ hint ++ mq ++ sIdx ++ " " ++ sScrut ++ " " ++ sCo ++ " returning " ++ sRes ++ " of " ++ renderBraceList sAlts)
    ECaseMatch scrut resTy mArm uArm -> do
        sScrut <- renderExpr env sc scrut
        sRes <- renderTy env sc resTy
        sM <- renderExpr env sc mArm
        sU <- renderExpr env sc uArm
        Right ("caseMatch " ++ sScrut ++ " returning " ++ sRes ++ " of { Matchable -> " ++ sM ++ "; Unmatchable -> " ++ sU ++ " }")
    ESolo field -> ("@solo " ++) <$> renderExprAtom env sc field
    ECaseSolo producer arm -> do
        p <- renderExprAtom env sc producer
        a <- renderExprAtom env sc arm
        pure ("@caseSolo " ++ p ++ " " ++ a)
    EIntAdd width left right -> do
        sLeft <- renderExprAtom env sc left
        sRight <- renderExprAtom env sc right
        Right ("@intAdd " ++ renderWidth width ++ " " ++ sLeft ++ " " ++ sRight)
    ECaseLit scrut resTy lits alts defAlt -> do
        if length lits /= length alts
            then Left "mismatched ECaseLit keys and branches"
            else do
                sScrut <- renderExpr env sc scrut
                sRes <- renderTy env sc resTy
                let renderLitArm (lit, body) = do
                        let nm = freshLocal "l" sc
                        sBody <- renderExpr env (pushLocal nm (Just (TPrim (litPrimTy lit))) sc) body
                        Right (renderPrimLit lit ++ " " ++ nm ++ " -> " ++ sBody)
                sAlts <- traverse renderLitArm (zip lits alts)
                let defNm = freshLocal "l" sc
                sDef <- renderExpr env (pushLocal defNm Nothing sc) defAlt
                Right ("caseLit " ++ sScrut ++ " returning " ++ sRes ++ " of " ++ renderBraceList (sAlts ++ ["_ " ++ defNm ++ " -> " ++ sDef]))
    ELet mp a e1 e2 -> do
        let nm = freshLocal "x" sc
        ms <- renderMultSuffix env sc mp
        sa <- renderTy env sc a
        s1 <- renderExpr env sc e1
        s2 <- renderExpr env (pushLocal nm (Just a) sc) e2
        Right ("let (" ++ nm ++ ms ++ " :: " ++ sa ++ ") = " ++ s1 ++ " in " ++ s2)
    EFix a b -> do
        let nm = freshLocal "f" sc
        sa <- renderTy env sc a
        sb <- renderExpr env (pushLocal nm (Just a) sc) b
        Right ("fix (" ++ nm ++ " :: " ++ sa ++ ") -> " ++ sb)
    EPack schema w payload -> do
        sSch <- renderTyAtom env sc schema
        sW <- renderTyAtom env sc w
        sP <- renderExprAtom env sc payload
        Right ("pack " ++ sSch ++ " @" ++ sW ++ " " ++ sP)
    EUnpack q schema pkg resTy body -> do
        let wnm = freshLocal "w" sc
            sc1 = pushLocal wnm Nothing sc
            xnm = freshLocal "x" sc1
            sc2 = pushLocal xnm Nothing sc1
        mq <- renderOptMultPrefix env sc q
        sPkg <- renderExpr env sc pkg
        sSch <- renderTy env sc schema
        sRes <- renderTy env sc resTy
        sBody <- renderExpr env sc2 body
        Right ("unpack " ++ mq ++ "(" ++ wnm ++ ", " ++ xnm ++ ") = (" ++ sPkg ++ " :: " ++ sSch ++ ") returning " ++ sRes ++ " in " ++ sBody)
    EUnpackPack q schema w payload body -> do
        let wnm = freshLocal "w" sc
            sc1 = pushLocal wnm Nothing sc
            xnm = freshLocal "x" sc1
            sc2 = pushLocal xnm Nothing sc1
        mq <- renderOptMultPrefix env sc q
        sSch <- renderTyAtom env sc schema
        sW <- renderTyAtom env sc w
        sP <- renderExpr env sc payload
        sBody <- renderExpr env sc2 body
        Right ("unpackPack " ++ mq ++ "(" ++ wnm ++ ", " ++ xnm ++ ") = (" ++ sSch ++ " @" ++ sW ++ " " ++ sP ++ ") in " ++ sBody)
    EUnpackCase schema pkg resTy arms -> do
        let wnm = freshLocal "w" sc
            sc1 = pushLocal wnm Nothing sc
        sPkg <- renderExpr env sc pkg
        sSch <- renderTy env sc schema
        sRes <- renderTy env sc resTy
        sArms <- traverse (renderExpr env sc1) arms
        Right ("unpackCase " ++ wnm ++ " = (" ++ sPkg ++ " :: " ++ sSch ++ ") returning " ++ sRes ++ " of " ++ renderBraceList sArms)
    EUnpackNested schema pkg resTy arms -> do
        let w1 = freshLocal "w" sc
            sc1 = pushLocal w1 Nothing sc
            w2 = freshLocal "w" sc1
            sc2 = pushLocal w2 Nothing sc1
        sPkg <- renderExpr env sc pkg
        sSch <- renderTy env sc schema
        sRes <- renderTy env sc resTy
        sArms <- traverse (renderExpr env sc2) arms
        Right ("unpackNested (" ++ w1 ++ ", " ++ w2 ++ ") = (" ++ sPkg ++ " :: " ++ sSch ++ ") returning " ++ sRes ++ " of " ++ renderBraceList sArms)
    EPrivateField schema orig cur -> do
        sSch <- renderTyAtom env sc schema
        sO <- renderExprAtom env sc orig
        sC <- renderExprAtom env sc cur
        Right ("privateField " ++ sSch ++ " " ++ sO ++ " " ++ sC)
    EObservedCase schema orig cur resTy arms -> do
        let wnm = freshLocal "w" sc
            sc1 = pushLocal wnm Nothing sc
            onm = freshLocal "o" sc1
            sc2 = pushLocal onm Nothing sc1
        sO <- renderExpr env sc orig
        sC <- renderExpr env sc cur
        sSch <- renderTy env sc schema
        sRes <- renderTy env sc resTy
        sArms <- traverse (renderExpr env sc2) arms
        Right ("observedCase (" ++ wnm ++ ", " ++ onm ++ ") = (" ++ sO ++ ", " ++ sC ++ " :: " ++ sSch ++ ") returning " ++ sRes ++ " of " ++ renderBraceList sArms)
    EObservedField schema cur term -> do
        sSch <- renderTyAtom env sc schema
        sC <- renderExprAtom env sc cur
        sT <- renderExprAtom env sc term
        Right ("observedField " ++ sSch ++ " " ++ sC ++ " " ++ sT)
    EAbsurd r c -> do
        sr <- renderTyAtom env sc r
        sc' <- renderCoAtom env sc c
        Right ("absurd " ++ sr ++ " " ++ sc')
    ETy _ -> Left "unexpected ETy in .ohs expression"
    ESize0 -> Left "sized expressions are not yet supported in .dhs surface syntax (Merge #25b)"
    ESizeUp{} -> Left "sized expressions are not yet supported in .dhs surface syntax (Merge #25b)"
    ESizeMax{} -> Left "sized expressions are not yet supported in .dhs surface syntax (Merge #25b)"
    ESizeFin{} -> Left "sized expressions are not yet supported in .dhs surface syntax (Merge #25b)"
    ESizeInfty -> Left "sized expressions are not yet supported in .dhs surface syntax (Merge #25b)"
    ESizeOrdLam{} -> Left "sized expressions are not yet supported in .dhs surface syntax (Merge #25b)"
    ESizeSubLam{} -> Left "sized expressions are not yet supported in .dhs surface syntax (Merge #25b)"
    ESizeOrdApp{} -> Left "sized expressions are not yet supported in .dhs surface syntax (Merge #25b)"
    ESizeSubApp{} -> Left "sized expressions are not yet supported in .dhs surface syntax (Merge #25b)"
    EDelay{} -> Left "sized expressions are not yet supported in .dhs surface syntax (Merge #25b)"
    EForce{} -> Left "sized expressions are not yet supported in .dhs surface syntax (Merge #25b)"
    ECoerceSize{} -> Left "sized expressions are not yet supported in .dhs surface syntax (Merge #25b)"

renderExprApp :: RenderEnv -> Scope -> Expr -> Either String String
renderExprApp env sc e = case e of
    EVar{} -> renderExpr env sc e
    EApp{} -> renderExpr env sc e
    ETApp{} -> renderExpr env sc e
    ECoApp{} -> renderExpr env sc e
    ECoAppR{} -> renderExpr env sc e
    _ -> do
        s <- renderExpr env sc e
        Right ("(" ++ s ++ ")")

renderExprAtom :: RenderEnv -> Scope -> Expr -> Either String String
renderExprAtom env sc e = case e of
    EVar{} -> renderExpr env sc e
    EMatch Matchable -> Right "Matchable"
    EMatch Unmatchable -> Right "Unmatchable"
    EMultOne -> Right "One"
    EMultMany -> Right "Many"
    ELit lit -> Right (renderPrimLit lit)
    ECon d j [] [] [] [] [] -> lookupConName env d j
    _ -> do
        s <- renderExpr env sc e
        Right ("(" ++ s ++ ")")

--------------------------------------------------------------------------------
-- Declaration and module telescope rendering
--------------------------------------------------------------------------------

renderParams :: RenderEnv -> String -> Scope -> [Kind] -> Either String ([String], [String], Scope)
renderParams _ _ sc [] = Right ([], [], sc)
renderParams env prefix sc (k : ks) = do
    let nm = freshLocal prefix sc
    sk <- renderKind env sc k
    (nms, strs, sc') <- renderParams env prefix (pushLocal nm Nothing sc) ks
    Right (nm : nms, ("(" ++ nm ++ " :: " ++ sk ++ ")") : strs, sc')

renderConSlots :: RenderEnv -> Scope -> String -> [Slot] -> Either String String
renderConSlots _ _ retStr [] = Right retStr
renderConSlots env sc retStr (slot : rest) = case slot of
    SEx k -> do
        let nm = freshLocal "e" sc
        sk <- renderKind env sc k
        tailStr <- renderConSlots env (pushLocal nm Nothing sc) retStr rest
        Right ("forall (" ++ nm ++ " :: " ++ sk ++ "). " ++ tailStr)
    SEq (MkEqn l r) -> do
        let nm = if varFreeInSlots 0 rest then freshLocal "c" sc else "_"
        sl <- renderTy env sc l
        sr <- renderTy env sc r
        tailStr <- renderConSlots env (pushLocal nm Nothing sc) retStr rest
        Right ("(" ++ nm ++ " :: " ++ sl ++ " ~ " ++ sr ++ ") => " ++ tailStr)
    SEqR (MkEqn l r) -> do
        sl <- renderTy env sc l
        sr <- renderTy env sc r
        tailStr <- renderConSlots env sc retStr rest
        Right ("(_ :: " ++ sl ++ " ~R " ++ sr ++ ") => " ++ tailStr)
    SField mp f -> do
        let usedLater = varFreeInSlots 0 rest
        ms <- renderMultSuffix env sc mp
        if usedLater
            then do
                let nm = freshLocal "x" sc
                sf <- renderTy env sc f
                tailStr <- renderConSlots env (pushLocal nm (Just f) sc) retStr rest
                Right ("foreach (" ++ nm ++ ms ++ " :: " ++ sf ++ ") -> " ++ tailStr)
            else do
                sf <- renderSlotFieldTy env sc f
                tailStr <- renderConSlots env (pushLocal "_" (Just f) sc) retStr rest
                Right (sf ++ ms ++ " -> " ++ tailStr)
    SPrimField p -> do
        tailStr <- renderConSlots env sc retStr rest
        Right (renderPrimTy p ++ " -> " ++ tailStr)
    SSizeOrd{} -> Left "sized constructor slots are not yet supported in .dhs surface syntax (Merge #25b)"

-- | Render an ordinary 'SSField' type so @parseConSlots@ never confuses it with @SSEq@, @SSRField@, or @SSPrimField@.
renderSlotFieldTy :: RenderEnv -> Scope -> Ty -> Either String String
renderSlotFieldTy env sc t = case t of
    TVar{} -> renderTy env sc t
    TMatchability -> Right "Matchability"
    TMultiplicity -> Right "Multiplicity"
    TMultOne -> Right "One"
    TMultMany -> Right "Many"
    TCon{} -> renderTy env sc t
    TApp{} -> renderTy env sc t
    TTm{} -> renderTy env sc t
    _ -> do
        s <- renderTy env sc t
        Right ("(" ++ s ++ ")")

renderFamilyPat :: RenderEnv -> FamilyPat -> Either String String
renderFamilyPat _ Capture = Right "_"
renderFamilyPat env (Constructor d []) = diName <$> lookupDeclInfo env d
renderFamilyPat env (Constructor d ps) = do
    dnm <- diName <$> lookupDeclInfo env d
    sps <- traverse (renderFamilyPat env) ps
    Right ("(" ++ unwords (dnm : sps) ++ ")")
renderFamilyPat env (Promoted d j []) = ("'" ++) <$> lookupConName env d j
renderFamilyPat env (Promoted d j ps) = do
    cnm <- lookupConName env d j
    sps <- traverse (renderFamilyPat env) ps
    Right ("(" ++ unwords (("'" ++ cnm) : sps) ++ ")")

renderFamilyRule :: RenderEnv -> String -> FamilyRule -> Either String String
renderFamilyRule env fname (MkFamilyRule bks pats rhs) = do
    (_, pStrs, ruleScope) <- renderParams env "b" [] bks
    sPats <- traverse (renderFamilyPat env) pats
    sRhs <- renderTy env ruleScope rhs
    let prefix = if null pStrs then "" else "forall " ++ unwords pStrs ++ ". "
    Right (prefix ++ unwords (fname : sPats) ++ " = " ++ sRhs)

renderDecl :: RenderEnv -> DeclInfo -> Either String String
renderDecl env info = case diDecl info of
    MkDecl ks cons -> do
        (pnms, pStrs, pScope) <- renderParams env "p" [] ks
        let retStr = unwords (diName info : pnms)
            renderOne (cname, MkCon slots) = do
                body <- renderConSlots env pScope retStr slots
                Right ("    " ++ cname ++ " :: " ++ body ++ ";")
        conLines <- traverse renderOne (zip (diCons info) cons)
        let header = unwords (["data", diName info] ++ pStrs ++ ["where {"])
        Right (unlines (header : conLines ++ ["};"]))
    MkCoDecl{} -> Left "coinductive declarations are not yet supported in .dhs surface syntax (Merge #25b)"
    MkNewDecl ks repTy -> do
        (_, pStrs, pScope) <- renderParams env "p" [] ks
        let cname = case diCons info of
                (c : _) -> c
                [] -> "Mk" ++ diName info
        sRep <- renderTy env pScope repTy
        Right (unwords (["newtype", diName info] ++ pStrs ++ ["=", cname, sRep]) ++ ";\n")
    MkFamilyDecl ks mode rules -> do
        (_, pStrs, _) <- renderParams env "p" [] ks
        ruleLines <- traverse (\r -> (\s -> "    " ++ s ++ ";") <$> renderFamilyRule env (diName info) r) rules
        let header = unwords (["family", renderFamilyMode mode, diName info] ++ pStrs ++ ["where {"])
        Right (unlines (header : ruleLines ++ ["};"]))

buildRenderEnv :: [OhsDeclEntry] -> Either String (RenderEnv, [DeclInfo])
buildRenderEnv entries = do
    let step (used, idx, acc) = \case
            DeclImport k _ ->
                Left
                    ( "dhcore-surface --from-ohs requires a standalone or bundled .ohs artifact (unresolved declaration import: "
                        ++ show k
                        ++ "); run `dhcore-check --bundle OUT.ohs ...` first"
                    )
            DeclDef k decl _ -> do
                let (dnm, used1) = allocDeclName used k
                    (cons, used2) = case decl of
                        MkDecl _ cs -> allocCons used1 dnm (length cs)
                        MkCoDecl _ cs -> allocCons used1 dnm (length cs)
                        MkNewDecl _ _ ->
                            let (cnm, u') = allocUnique used1 ("Mk" ++ dnm)
                             in ([cnm], u')
                        MkFamilyDecl{} -> ([], used1)
                    info = DeclInfo dnm decl cons
                Right (used2, idx + 1, (idx, info) : acc)
        allocCons u _ 0 = ([], u)
        allocCons u dnm n = go u 0 []
          where
            go uCur j rev
                | j >= n = (reverse rev, uCur)
                | otherwise =
                    let (cnm, u') = allocUnique uCur (dnm ++ "_C" ++ show j)
                     in go u' (j + 1) (cnm : rev)
    (_, _, revPairs) <- foldl (\e ent -> e >>= \st -> step st ent) (Right (Set.empty, 0 :: Int, [])) entries
    let pairs = reverse revPairs
        infos = map snd pairs
        env =
            RenderEnv
                { reDecls = IntMap.fromList pairs
                , reSig = map diDecl infos
                , reInDecl = False
                }
    Right (env, infos)

-- | The width spelling shared by the expression and file target.
renderWidth :: IntWidth -> String
renderWidth Int32Bits = "32"
renderWidth Int64Bits = "64"

{- | Render a standalone or bundled @.ohs@ artifact to valid explicit-delimiter
@.dhs@ source text. If an entry binding name is given, emits a trailing
@main = <name>;@ entry point.
-}
renderOhsToDhs :: Maybe String -> OhsModule -> Either String String
renderOhsToDhs mEntry ohs
    | not (null (ohsImportModules ohs)) || not (null (ohsGlobalImports ohs)) =
        Left
            ( "dhcore-surface --from-ohs requires a standalone or bundled .ohs artifact (module "
                ++ ohsModuleName ohs
                ++ " has "
                ++ show (length (ohsImportModules ohs))
                ++ " module imports and "
                ++ show (length (ohsGlobalImports ohs))
                ++ " global imports); run `dhcore-check --bundle OUT.ohs ...` first"
            )
    | otherwise = do
        (env, infos) <- buildRenderEnv (ohsDecls ohs)
        declTexts <- traverse (renderDecl env{reInDecl = True}) infos
        let renderBindings _ _ [] = Right ([], [])
            renderBindings used sc (b : bs) = case ohbStatus b of
                OhsSkipped -> do
                    (restTxt, namePairs) <- renderBindings used sc bs
                    Right (("-- skipped: " ++ ohbName b ++ "\n") : restTxt, namePairs)
                OhsAssumed -> case ohbType b of
                    Nothing -> Left ("assumed binding " ++ ohbName b ++ " is missing its type")
                    Just ty -> do
                        let (nm, used1) = allocUnique used (sanitizeLower (ohbName b))
                        sTy <- renderTy env sc ty
                        let line = "assume " ++ nm ++ " :: " ++ sTy ++ ";\n"
                            sc1 = pushLocal nm (Just ty) sc
                        (restTxt, namePairs) <- renderBindings used1 sc1 bs
                        Right (line : restTxt, (ohbName b, nm) : namePairs)
                OhsVerified -> case (ohbType b, ohbBody b) of
                    (Just ty, Just body) -> do
                        let (nm, used1) = allocUnique used (sanitizeLower (ohbName b))
                        sTy <- renderTy env sc ty
                        sBody <- renderExpr env sc body
                        let line = "def " ++ nm ++ " :: " ++ sTy ++ " = " ++ sBody ++ ";\n"
                            sc1 = pushLocal nm (Just ty) sc
                        (restTxt, namePairs) <- renderBindings used1 sc1 bs
                        Right (line : restTxt, (ohbName b, nm) : namePairs)
                    _ -> Left ("verified binding " ++ ohbName b ++ " is missing its type or body")
                OhsTransparent -> case (ohbType b, ohbBody b) of
                    (Just ty, Just body) -> do
                        let (nm, used1) = allocUnique used (sanitizeLower (ohbName b))
                            (eqNm, used2) = allocUnique used1 (sanitizeLower ("eq_" ++ nm))
                        sTy <- renderTy env sc ty
                        sBody <- renderExpr env sc body
                        let line = "transparent " ++ nm ++ " [" ++ eqNm ++ "] :: " ++ sTy ++ " = " ++ sBody ++ ";\n"
                            sc1 = pushLocal nm (Just ty) sc
                            sc2 = pushLocal eqNm Nothing sc1
                        (restTxt, namePairs) <- renderBindings used2 sc2 bs
                        Right (line : restTxt, (ohbName b, nm) : namePairs)
                    _ -> Left ("transparent binding " ++ ohbName b ++ " is missing its type or body")
        (defTexts, namePairs) <- renderBindings Set.empty [] (ohsBindings ohs)
        entryText <- case mEntry of
            Nothing -> Right []
            Just target -> case lookupEntry target namePairs of
                Just nm -> Right ["main = " ++ nm ++ ";\n"]
                Nothing -> Left ("unknown --entry binding in .ohs: " ++ target)
        let banner = "-- Rendered from .ohs module " ++ ohsModuleName ohs ++ "\n"
            target = maybe "" (\w -> "@target " ++ renderWidth w ++ ";\n") (ohsTargetWidth ohs)
        Right (concat (banner : target : declTexts ++ defTexts ++ entryText))
  where
    lookupEntry target pairs = case [san | (orig, san) <- pairs, orig == target || san == target] of
        (x : _) -> Just x
        [] -> Nothing
