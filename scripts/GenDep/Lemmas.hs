{- | Generate "DHCore.Dep.Lemmas": the shift and substitution commutation
lemmas for types, coercions, and expressions.
-}
module GenDep.Lemmas (renderLemmas) where

import Data.List (intercalate)
import GenDep.Syntax

data SortInfo = SortInfo
    { sortShift :: String
    , sortSubst :: String
    , sortVarCtor :: Maybe (String, String)
    , sortListElem :: Maybe String
    , sortType :: String
    }

allSorts :: [String]
allSorts = ["K", "Ty", "Tys", "Co", "Cos", "RCo", "RArg", "RArgs", "E", "Es"]

varSorts :: [String]
varSorts = ["Ty", "Co", "RCo", "E"]

sortInfo :: String -> SortInfo
sortInfo s = lookupErr ("Lemmas.sortInfo: " ++ s) s table
  where
    table =
        [ ("K", SortInfo "shiftKind" "substKind" Nothing Nothing "Kind")
        , ("Ty", SortInfo "shiftTy" "substTy" (Just ("TVar", "substVar")) Nothing "Ty")
        , ("Tys", SortInfo "shiftTys" "substTys" Nothing (Just "Ty") "List Ty")
        , ("Co", SortInfo "shiftCo" "substCo" (Just ("CoVar", "substCoVar")) Nothing "Co")
        , ("Cos", SortInfo "shiftCos" "substCos" Nothing (Just "Co") "List Co")
        , ("RCo", SortInfo "shiftRCo" "substRCo" (Just ("RCoVar", "substRCoVar")) Nothing "RCo")
        , ("RArg", SortInfo "shiftRArg" "substRArg" Nothing Nothing "RArg")
        , ("RArgs", SortInfo "shiftRArgs" "substRArgs" Nothing (Just "RArg") "List RArg")
        , ("E", SortInfo "shiftE" "substE" (Just ("EVar", "substEVar")) Nothing "Expr")
        , ("Es", SortInfo "shiftEs" "substEs" Nothing (Just "E") "List Expr")
        ]

families :: [String]
families = ["substShift", "shiftShift", "shiftSubst", "shiftInst", "substSubst"]

headArgs :: String -> String
headArgs fam =
    lookupErr
        ("headArgs: " ++ fam)
        fam
        [ ("substShift", "c s")
        , ("shiftShift", "le")
        , ("shiftSubst", "i c le s")
        , ("shiftInst", "j c le t")
        , ("substSubst", "j c le s t")
        ]

wildArgs :: String -> String
wildArgs fam =
    lookupErr
        ("wildArgs: " ++ fam)
        fam
        [ ("substShift", "_ _")
        , ("shiftShift", "_")
        , ("shiftSubst", "_ _ _ _")
        , ("shiftInst", "_ _ _ _")
        , ("substSubst", "_ _ _ _ _")
        ]

familyDoc :: String -> String
familyDoc fam =
    lookupErr
        ("familyDoc: " ++ fam)
        fam
        [ ("substShift", "A substitution at a fresh variable cancels a shift.")
        , ("shiftShift", "Two shifts commute: for @i <= c@.")
        , ("shiftSubst", "A shift commutes with a substitution above it: for @i <= c@.")
        , ("shiftInst", "A shift above a substitution moves into it: for @j <= c@.")
        , ("substSubst", "Two substitutions commute: for @j <= c@.")
        ]

prefixTemplates :: String -> [String]
prefixTemplates fam =
    lookupErr
        ("prefixTemplates: " ++ fam)
        fam
        [ ("substShift", [])
        , ("shiftShift", [])
        , ("shiftSubst", ["shiftShiftRepl (LEZero :: LE Zero {i}) {s}"])
        , ("shiftInst", ["shiftShiftRepl (LEZero :: LE Zero {c}) {t}"])
        ,
            ( "substSubst"
            ,
                [ "shiftSubstRepl Zero {c} LEZero {s} {t}"
                , "shiftShiftRepl (LEZero :: LE Zero {j}) {s}"
                ]
            )
        ]

callTemplate :: String -> String
callTemplate fam =
    lookupErr
        ("callTemplate: " ++ fam)
        fam
        [ ("substShift", "{c} {s}")
        , ("shiftShift", "{le}")
        , ("shiftSubst", "{i} {c} {le} {s}")
        , ("shiftInst", "{j} {c} {le} {t}")
        , ("substSubst", "{j} {c} {le} {s} {t}")
        ]

sigOf :: String -> String -> String
sigOf fam sort = case fam of
    "substShift" ->
        "foreach (c :: Nat) (s :: Repl) (t :: " ++ ty ++ ") -> " ++ su ++ " c s (" ++ sh ++ " c t) :~: t"
    "shiftShift" ->
        "forall (i :: Nat) (c :: Nat).\n    LE i c ->\n    foreach (t :: "
            ++ ty
            ++ ") ->\n    "
            ++ sh
            ++ " (Succ c) ("
            ++ sh
            ++ " i t) :~: "
            ++ sh
            ++ " i ("
            ++ sh
            ++ " c t)"
    "shiftSubst" ->
        "foreach (i :: Nat) (c :: Nat) ->\n    LE i c ->\n    foreach (s :: Repl) (t :: "
            ++ ty
            ++ ") ->\n    "
            ++ su
            ++ " (Succ c) (shiftRepl i s) ("
            ++ sh
            ++ " i t) :~: "
            ++ sh
            ++ " i ("
            ++ su
            ++ " c s t)"
    "shiftInst" ->
        "foreach (j :: Nat) (c :: Nat) ->\n    LE j c ->\n    foreach (t :: Repl) (b :: "
            ++ ty
            ++ ") ->\n    "
            ++ sh
            ++ " c ("
            ++ su
            ++ " j t b) :~: "
            ++ su
            ++ " j (shiftRepl c t) ("
            ++ sh
            ++ " (Succ c) b)"
    "substSubst" ->
        "foreach (j :: Nat) (c :: Nat) ->\n    LE j c ->\n    foreach (s :: Repl) (t :: Repl) (b :: "
            ++ ty
            ++ ") ->\n    "
            ++ su
            ++ " c s ("
            ++ su
            ++ " j t b) :~: "
            ++ su
            ++ " j (substRepl c s t) ("
            ++ su
            ++ " (Succ c) (shiftRepl j s) b)"
    _ -> error ("sigOf: " ++ fam)
  where
    info = sortInfo sort
    ty = sortType info
    sh = sortShift info
    su = sortSubst info

replSig :: String -> String
replSig fam =
    lookupErr
        ("replSig: " ++ fam)
        fam
        [ ("substShift", "foreach (c :: Nat) (s :: Repl) (t :: Repl) -> substRepl c s (shiftRepl c t) :~: t")
        ,
            ( "shiftShift"
            , "forall (i :: Nat) (c :: Nat).\n    LE i c ->\n    foreach (t :: Repl) ->\n    shiftRepl (Succ c) (shiftRepl i t) :~: shiftRepl i (shiftRepl c t)"
            )
        ,
            ( "shiftSubst"
            , "foreach (i :: Nat) (c :: Nat) ->\n    LE i c ->\n    foreach (s :: Repl) (t :: Repl) ->\n    substRepl (Succ c) (shiftRepl i s) (shiftRepl i t) :~: shiftRepl i (substRepl c s t)"
            )
        ,
            ( "shiftInst"
            , "foreach (j :: Nat) (c :: Nat) ->\n    LE j c ->\n    foreach (t :: Repl) (b :: Repl) ->\n    shiftRepl c (substRepl j t b) :~: substRepl j (shiftRepl c t) (shiftRepl (Succ c) b)"
            )
        ,
            ( "substSubst"
            , "foreach (j :: Nat) (c :: Nat) ->\n    LE j c ->\n    foreach (s :: Repl) (t :: Repl) (b :: Repl) ->\n    substRepl c s (substRepl j t b) :~: substRepl j (substRepl c s t) (substRepl (Succ c) (shiftRepl j s) b)"
            )
        ]

renderSig :: String -> String -> String
renderSig name s
    | '\n' `elem` s || length s > 80 = name ++ " ::\n    " ++ s
    | otherwise = name ++ " :: " ++ s

mkCall :: String -> String -> String -> Int -> String
mkCall fam sort field depth =
    fam ++ sort ++ " " ++ fmt (underBinders depth) (callTemplate fam) ++ " " ++ field

varCase :: String -> String -> String -> String
varCase fam sort vCtor = case fam of
    "substShift" -> name ++ " c _ (" ++ vCtor ++ " x) = case thickShiftVar c x of\n    Refl -> Refl"
    "shiftShift" -> name ++ " le (" ++ vCtor ++ " x) = case shiftVarShiftVarE le x of\n    Refl -> Refl"
    "shiftSubst" -> name ++ " i c le s (" ++ vCtor ++ " x) = shiftSubstVar" ++ sort ++ " x i c le s (tri x c) (dich i x)"
    "shiftInst" -> name ++ " j c le t (" ++ vCtor ++ " x) = shiftInstVar" ++ sort ++ " x j c le t (tri x j)"
    "substSubst" -> name ++ " j c le s t (" ++ vCtor ++ " x) = substSubstVar" ++ sort ++ " x j c le s t (tri x j)"
    _ -> error ("varCase: " ++ fam)
  where
    name = fam ++ sort

genEq :: String -> String -> Ctor -> String
genEq fam sort (ctor, fields) =
    if null calls
        then name ++ " " ++ wildArgs fam ++ " " ++ pat ++ " = Refl"
        else name ++ " " ++ headArgs fam ++ " " ++ pat ++ " = " ++ nestRefl (pre ++ calls)
  where
    name = fam ++ sort
    indexed = zip [0 :: Int ..] fields
    names = [if isStatic fs then "_" else "a" ++ show idx | (idx, (fs, _)) <- indexed]
    calls = [mkCall fam fs ("a" ++ show idx) b | (idx, (fs, b)) <- indexed, not (isStatic fs)]
    pat = if null names then ctor else "(" ++ unwords (ctor : names) ++ ")"
    pre =
        [ fmt (underBinders depth) proof
        | depth <- [0 .. maxDepth fields - 1]
        , proof <- prefixTemplates fam
        ]

genList :: String -> String -> String -> [String]
genList fam lsort el =
    [ name ++ " " ++ wildArgs fam ++ " [] = Refl"
    , name
        ++ " "
        ++ headArgs fam
        ++ " (x : xs) = "
        ++ nestRefl [mkCall fam el "x" 0, mkCall fam lsort "xs" 0]
    ]
  where
    name = fam ++ lsort

renderFamilies :: String
renderFamilies = intercalate "\n" (concatMap renderFamily families)
  where
    renderFamily fam =
        concatMap (renderSort fam) allSorts ++ renderRepl fam
    renderSort fam sort =
        [ "-- | " ++ doc
        , renderSig (fam ++ sort) (sigOf fam sort)
        ]
            ++ body
            ++ [""]
      where
        info = sortInfo sort
        doc =
            if sort == "K"
                then familyDoc fam
                else "'" ++ fam ++ "Ty' for " ++ sortType info ++ "."
        body = case sortListElem info of
            Just el -> genList fam sort el
            Nothing ->
                [varCase fam sort vCtor | Just (vCtor, _) <- [sortVarCtor info]]
                    ++ map (genEq fam sort) (ctorsOf sort)
    renderRepl fam =
        [ "-- | '" ++ fam ++ "Ty' for each replacement."
        , renderSig (fam ++ "Repl") (replSig fam)
        , fam
            ++ "Repl "
            ++ headArgs fam
            ++ " (Repl a0 a1 a2) = "
            ++ nestRefl [mkCall fam "Ty" "a0" 0, mkCall fam "RArg" "a1" 0, mkCall fam "E" "a2" 0]
        , ""
        ]

variableProofs :: String -> (String, String)
variableProofs sort
    | sort `elem` ["Ty", "E"] =
        let field = if sort == "Ty" then "s0" else "s2"
            project =
                "Repl s0 s1 s2 -> case substShift"
                    ++ sort
                    ++ " j (substRepl c (Repl s0 s1 s2) t) "
                    ++ field
                    ++ " of\n                Refl -> Refl"
         in ("Repl _ _ _ -> Refl", project)
    | otherwise =
        let rows =
                [ ("RANom k", Just (if sort == "Co" then "k" else "(RCoSub k)"))
                , ("RARep r", if sort == "Co" then Nothing else Just "r")
                , ("RAPhant _ _", Nothing)
                ]
            pat = intercalate "\n" ["Repl _ (" ++ tag ++ ") _ -> Refl" | (tag, _) <- rows]
            project =
                intercalate
                    "\n            "
                    [ case mField of
                        Nothing -> "Repl _ (" ++ tag ++ ") _ -> Refl"
                        Just field ->
                            "Repl s0 ("
                                ++ tag
                                ++ ") s2 -> case substShift"
                                ++ sort
                                ++ " j (substRepl c (Repl s0 ("
                                ++ tag
                                ++ ") s2) t) "
                                ++ field
                                ++ " of\n                Refl -> Refl"
                    | (tag, mField) <- rows
                    ]
         in (pat, project)

renderVars :: String
renderVars = intercalate "\n" (map renderOne varSorts)
  where
    renderOne sort = case sortVarCtor info of
        Nothing -> error ("renderVars: not a variable sort: " ++ sort)
        Just (vCtor, vf) ->
            let (pat, project) = variableProofs sort
                step1 = replaceIndentedPlaceholder "@REPLCASE@" pat varTemplate
             in foldl
                    (\s (k, v) -> replaceAll k v s)
                    step1
                    [ ("@PROJECT@", project)
                    , ("@Y@", sort)
                    , ("@SH@", sortShift info)
                    , ("@SU@", sortSubst info)
                    , ("@V@", vCtor)
                    , ("@VF@", vf)
                    ]
      where
        info = sortInfo sort

varTemplate :: String
varTemplate =
    unlines
        [ ""
        , "-- | The variable case of 'shiftSubst@Y@'."
        , "shiftSubstVar@Y@ ::"
        , "    foreach (x :: Nat) (i :: Nat) (c :: Nat) ->"
        , "    LE i c ->"
        , "    foreach (s :: Repl) ->"
        , "    Tri x c ->"
        , "    Dich i x ->"
        , "    @VF@ (shiftRepl i s) (thick (Succ c) (shiftVar i x)) :~: @SH@ i (@VF@ s (thick c x))"
        , "shiftSubstVar@Y@ x i c _ _ (TriLt xc) (DichGt xi) = case thickLt c x xc of"
        , "    Refl -> case shiftVarLt i x xi of"
        , "        Refl -> case thickLt (Succ c) x (ltSuccR xc) of"
        , "            Refl -> Refl"
        , "shiftSubstVar@Y@ x i c _ _ (TriLt xc) (DichLe ix) = case thickLt c x xc of"
        , "    Refl -> case shiftVarGe i x ix of"
        , "        Refl -> case thickLt (Succ c) (Succ x) (LESucc xc) of"
        , "            Refl -> Refl"
        , "shiftSubstVar@Y@ _ i c le s (TriEq Refl) _ = case thickEq c of"
        , "    Refl -> case shiftVarGe i c le of"
        , "        Refl -> case thickEq (Succ c) of"
        , "            Refl -> case s of"
        , "                @REPLCASE@"
        , "shiftSubstVar@Y@ _ i c le _ (TriGt y Refl cy) _ = case thickGt c y cy of"
        , "    Refl -> case shiftVarGe i y (leTrans le cy) of"
        , "        Refl -> case shiftVarGe i (Succ y) (leSuccR (leTrans le cy)) of"
        , "            Refl -> case thickGt (Succ c) (Succ y) (LESucc cy) of"
        , "                Refl -> Refl"
        , ""
        , "-- | The variable case of 'shiftInst@Y@'."
        , "shiftInstVar@Y@ ::"
        , "    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->"
        , "    LE j c ->"
        , "    foreach (t :: Repl) ->"
        , "    Tri x j ->"
        , "    @SH@ c (@VF@ t (thick j x)) :~: @VF@ (shiftRepl c t) (thick j (shiftVar (Succ c) x))"
        , "shiftInstVar@Y@ x j c le _ (TriLt xj) = case thickLt j x xj of"
        , "    Refl -> case shiftVarLt c x (ltLeTrans xj le) of"
        , "        Refl -> case shiftVarLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of"
        , "            Refl -> Refl"
        , "shiftInstVar@Y@ _ j c le t (TriEq Refl) = case thickEq j of"
        , "    Refl -> case shiftVarLt (Succ c) j (leToLtSucc le) of"
        , "        Refl -> case t of"
        , "            @REPLCASE@"
        , "shiftInstVar@Y@ _ j c _ _ (TriGt y Refl jy) = case thickGt j y jy of"
        , "    Refl -> case thickGt j (shiftVar c y) (leTrans jy (leShiftVar c y)) of"
        , "        Refl -> Refl"
        , ""
        , "-- | The variable case of 'substSubst@Y@'."
        , "substSubstVar@Y@ ::"
        , "    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->"
        , "    LE j c ->"
        , "    foreach (s :: Repl) (t :: Repl) ->"
        , "    Tri x j ->"
        , "    @SU@ c s (@VF@ t (thick j x))"
        , "        :~: @SU@ j (substRepl c s t) (@VF@ (shiftRepl j s) (thick (Succ c) x))"
        , "substSubstVar@Y@ x j c le _ _ (TriLt xj) = case thickLt j x xj of"
        , "    Refl -> case thickLt c x (ltLeTrans xj le) of"
        , "        Refl -> case thickLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of"
        , "            Refl -> Refl"
        , "substSubstVar@Y@ _ j c le _ t (TriEq Refl) = case thickEq j of"
        , "    Refl -> case thickLt (Succ c) j (leToLtSucc le) of"
        , "        Refl -> case t of"
        , "            @REPLCASE@"
        , "substSubstVar@Y@ _ j c le s t (TriGt y Refl jy) = case thickGt j y jy of"
        , "    Refl -> substSubstAbove@Y@ y j c le s t jy (tri y c)"
        , ""
        , "{- | The case @x = y + 1@ with @j <= y@ of 'substSubstVar@Y@'. -}"
        , "substSubstAbove@Y@ ::"
        , "    foreach (y :: Nat) (j :: Nat) (c :: Nat) ->"
        , "    LE j c ->"
        , "    foreach (s :: Repl) (t :: Repl) ->"
        , "    LE j y ->"
        , "    Tri y c ->"
        , "    @SU@ c s (@V@ y)"
        , "        :~: @SU@ j (substRepl c s t) (@VF@ (shiftRepl j s) (thick (Succ c) (Succ y)))"
        , "substSubstAbove@Y@ y j c _ _ _ jy (TriLt yc) = case thickLt c y yc of"
        , "    Refl -> case thickLt (Succ c) (Succ y) (LESucc yc) of"
        , "        Refl -> case thickGt j y jy of"
        , "            Refl -> Refl"
        , "substSubstAbove@Y@ _ j c _ s t _ (TriEq Refl) = case thickEq c of"
        , "    Refl -> case thickEq (Succ c) of"
        , "        Refl -> case s of"
        , "            @PROJECT@"
        , "substSubstAbove@Y@ _ j c le _ _ _ (TriGt z Refl cz) = case thickGt c z cz of"
        , "    Refl -> case thickGt (Succ c) (Succ z) (LESucc cz) of"
        , "        Refl -> case thickGt j z (leTrans le cz) of"
        , "            Refl -> Refl"
        ]

header :: String
header =
    unlines
        [ "{-# LANGUAGE AllowAmbiguousTypes #-}"
        , "{-# LANGUAGE DependentTypes #-}"
        , "{-# OPTIONS_GHC -Werror=incomplete-patterns #-}"
        , ""
        , "{- | Equational lemmas about the shift and substitution functions of"
        , "\"DHCore.Dep.Syntax\", for types, coercions and expressions and their lists."
        , "The three sorts are mutually recursive, because a type can contain an"
        , "expression ('TTm'). The lemmas have the statements of \"DHCore.Lemmas\","
        , "with replacements ('Repl') for the substituted variable. See Note"
        , "[Variable lemmas by comparison] in \"DHCore.Arith\"."
        , ""
        , "scripts/gen-dep.hs lemmas generates this module from a table of the"
        , "constructors."
        , "-}"
        , "module DHCore.Dep.Lemmas ("
        , "    substShiftK (..),"
        , "    substShiftTy (..),"
        , "    substShiftTys (..),"
        , "    substShiftCo (..),"
        , "    substShiftCos (..),"
        , "    substShiftRCo (..),"
        , "    substShiftRArg (..),"
        , "    substShiftRArgs (..),"
        , "    substShiftE (..),"
        , "    substShiftEs (..),"
        , "    substShiftRepl (..),"
        , "    shiftShiftK (..),"
        , "    shiftShiftTy (..),"
        , "    shiftShiftTys (..),"
        , "    shiftShiftCo (..),"
        , "    shiftShiftCos (..),"
        , "    shiftShiftRCo (..),"
        , "    shiftShiftRArg (..),"
        , "    shiftShiftRArgs (..),"
        , "    shiftShiftE (..),"
        , "    shiftShiftEs (..),"
        , "    shiftShiftRepl (..),"
        , "    shiftSubstK (..),"
        , "    shiftSubstTy (..),"
        , "    shiftSubstTys (..),"
        , "    shiftSubstCo (..),"
        , "    shiftSubstCos (..),"
        , "    shiftSubstRCo (..),"
        , "    shiftSubstRArg (..),"
        , "    shiftSubstRArgs (..),"
        , "    shiftSubstE (..),"
        , "    shiftSubstEs (..),"
        , "    shiftSubstRepl (..),"
        , "    shiftInstK (..),"
        , "    shiftInstTy (..),"
        , "    shiftInstTys (..),"
        , "    shiftInstCo (..),"
        , "    shiftInstCos (..),"
        , "    shiftInstRCo (..),"
        , "    shiftInstRArg (..),"
        , "    shiftInstRArgs (..),"
        , "    shiftInstE (..),"
        , "    shiftInstEs (..),"
        , "    shiftInstRepl (..),"
        , "    substSubstK (..),"
        , "    substSubstTy (..),"
        , "    substSubstTys (..),"
        , "    substSubstCo (..),"
        , "    substSubstCos (..),"
        , "    substSubstRCo (..),"
        , "    substSubstRArg (..),"
        , "    substSubstRArgs (..),"
        , "    substSubstE (..),"
        , "    substSubstEs (..),"
        , "    substSubstRepl (..),"
        , ") where"
        , ""
        , "import DHCore.Arith"
        , "import DHCore.Dep.Syntax"
        , "import DHCore.Type (shiftVar (..), thick (..))"
        , "import Data.Nat.Dependent (Nat (..))"
        , "import Data.Type.Equality ((:~:) (Refl))"
        , "import GHC.List (List)"
        , ""
        ]

-- | Render the full source of "DHCore.Dep.Lemmas".
renderLemmas :: String
renderLemmas = header ++ renderFamilies ++ "\n" ++ renderVars
