-- | Generate "DHCore.Dep.Untyped" and "DHCore.Dep.EraseThm.RuntimeLemmas".
module GenDep.Untyped (
    renderUntyped,
    renderRuntime,
) where

import Data.List (intercalate)
import GenDep.Syntax

type UCtor = (String, [String], String)

untypedCtors :: [UCtor]
untypedCtors =
    [ ("UVisibility", ["Visibility"], "The nominal class of a function binder.")
    , ("ULit", ["PrimLit"], "An unboxed primitive literal.")
    , ("ULam", ["B"], "A lambda: a term, type or coercion lambda. The body binds index 0.")
    , ("UPack", ["U", "U"], "A package witness and payload.")
    , ("UOpen", ["U", "BB"], "A package opening. The payload binds index zero and the witness binds index one.")
    , ("UApp", ["U", "U"], "An application to a term, a type or a coercion.")
    , ("UCon", ["N", "N", "Us"], "A constructor: the datatype, the constructor and the arguments\n      (existential types, a constant for each equation, and fields).")
    , ("UNode", ["N", "N", "Us"], "A former that is not a redex: a tag, a datatype and the arguments.\n      See Note [Erased terms] in \"DHCore.Dep.Erase\".")
    , ("UTyApp", ["U", "U"], "A curried type application.")
    , ("UBind", ["B"], "A binder that is not a lambda (the body of a type former).")
    , ("UNom", ["U"], "A nominal barrier: newtype unfolding and phantom dropping do not cross it.")
    , ("UCase", ["U", "Us"], "An ordinary match.")
    , ("UCaseLit", ["U", "Keys", "Bs", "B"], "A strict literal match. Each branch binds the observed literal.")
    , ("UCaseR", ["U", "Us"], "A retained match: an alternative also gets a constant.")
    , ("UFam", ["N", "Us"], "A saturated family application with nominal arguments.")
    , ("UFix", ["B"], "A fixed point. The body binds index 0.")
    ]

runtimeCtors :: [UCtor]
runtimeCtors =
    [ (c, fs, "")
    | (c, fs) <-
        [ ("RLam", ["B"])
        , ("RApp", ["U", "U"])
        , ("RBox", ["B"])
        , ("RUnbox", ["U"])
        , ("RCoLam", ["B"])
        , ("RCoApp", ["U"])
        , ("RCon", ["N", "N", "N", "Us"])
        , ("RCase", ["U", "Us"])
        , ("RCaseR", ["U", "Us"])
        , ("RCaseLit", ["U", "Keys", "Bs", "B"])
        , ("RLit", ["PrimLit"])
        , ("RLet", ["U", "B"])
        , ("RFix", ["B"])
        , ("RAbsurd", [])
        ]
    ]

isStaticU :: String -> Bool
isStaticU = (`elem` ["N", "PrimLit", "Keys", "Visibility"])

pats :: [String] -> [String]
pats fs = [if isStaticU f then "_" else "a" ++ show k | (k, f) <- zip [0 :: Int ..] fs]

uFieldType :: String -> String
uFieldType f =
    lookupErr
        ("uFieldType: " ++ f)
        f
        [ ("N", "Nat")
        , ("PrimLit", "PrimLit")
        , ("Visibility", "VisibilityClass")
        , ("Keys", "(List PrimLit)")
        , ("Bs", "(List U)")
        , ("U", "U")
        , ("B", "U")
        , ("BB", "U")
        , ("Us", "(List U)")
        ]

uShiftField :: String -> String -> String
uShiftField f v = case f of
    "Bs" -> "(shiftUs (Succ c) " ++ v ++ ")"
    "U" -> "(shiftU c " ++ v ++ ")"
    "B" -> "(shiftU (Succ c) " ++ v ++ ")"
    "BB" -> "(shiftU (Succ (Succ c)) " ++ v ++ ")"
    "Us" -> "(shiftUs c " ++ v ++ ")"
    _ -> v

uSubstField :: String -> String -> String
uSubstField f v = case f of
    "Bs" -> "(substUs (Succ c) (shiftU Zero s) " ++ v ++ ")"
    "U" -> "(substU c s " ++ v ++ ")"
    "B" -> "(substU (Succ c) (shiftU Zero s) " ++ v ++ ")"
    "BB" -> "(substU (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) " ++ v ++ ")"
    "Us" -> "(substUs c s " ++ v ++ ")"
    _ -> v

renderDefs :: String
renderDefs =
    unlines $
        [ "-- | Nominal classes of value and private dictionary binders."
        , "data VisibilityClass = VisibleClass | InvisibleClass | DictionaryClass"
        , "    deriving (Eq, Show)"
        , ""
        , "-- | Erased terms. See Note [Erased terms] in \"DHCore.Dep.Erase\"."
        , "data U"
        , "    = -- | A variable."
        , "      UVar Nat"
        ]
            ++ [ "    | {- | " ++ doc ++ "\n      -}\n      " ++ c ++ " " ++ unwords (map uFieldType fs)
               | (c, fs, doc) <- untypedCtors
               ]
            ++ [ "    deriving (Eq, Show)"
               , ""
               , "-- | Make a gap for a new variable at position @c@."
               , "shiftU :: Nat -> U -> U"
               , "shiftU c (UVar x) = UVar (shiftVar c x)"
               ]
            ++ [ let lhs = ["a" ++ show k | k <- [0 .. length fs - 1]]
                     rhs = [uShiftField f ("a" ++ show k) | (k, f) <- zip [0 :: Int ..] fs]
                  in "shiftU c (" ++ c ++ " " ++ unwords lhs ++ ") = " ++ c ++ " " ++ unwords rhs
               | (c, fs, _) <- untypedCtors
               ]
            ++ [ ""
               , "-- | 'shiftU' on each term of a list."
               , "shiftUs :: Nat -> List U -> List U"
               , "shiftUs _ [] = []"
               , "shiftUs c (t : ts) = shiftU c t : shiftUs c ts"
               , ""
               , "-- | The result of a substitution at one variable occurrence."
               , "substVarU :: U -> Maybe Nat -> U"
               , "substVarU s Nothing = s"
               , "substVarU _ (Just y) = UVar y"
               , ""
               , "{- | Substitute @s@ for the variable at position @c@, and remove @c@ from the"
               , "scope."
               , "-}"
               , "substU :: Nat -> U -> U -> U"
               , "substU c s (UVar x) = substVarU s (thick c x)"
               ]
            ++ [ let lhs = ["a" ++ show k | k <- [0 .. length fs - 1]]
                     rhs = [uSubstField f ("a" ++ show k) | (k, f) <- zip [0 :: Int ..] fs]
                  in "substU c s (" ++ c ++ " " ++ unwords lhs ++ ") = " ++ c ++ " " ++ unwords rhs
               | (c, fs, _) <- untypedCtors
               ]
            ++ [ ""
               , "-- | 'substU' on each term of a list."
               , "substUs :: Nat -> U -> List U -> List U"
               , "substUs _ _ [] = []"
               , "substUs c s (t : ts) = substU c s t : substUs c s ts"
               ]

headArgsU :: String -> String
headArgsU fam =
    lookupErr
        ("headArgsU: " ++ fam)
        fam
        [ ("substShift", "c s")
        , ("shiftShift", "le")
        , ("shiftSubst", "i c le s")
        , ("shiftInst", "j c le t")
        , ("substSubst", "j c le s t")
        ]

wildArgsU :: String -> String
wildArgsU fam =
    lookupErr
        ("wildArgsU: " ++ fam)
        fam
        [ ("substShift", "_ _")
        , ("shiftShift", "_")
        , ("shiftSubst", "_ _ _ _")
        , ("shiftInst", "_ _ _ _")
        , ("substSubst", "_ _ _ _ _")
        ]

sigTemplate :: String -> String
sigTemplate fam =
    lookupErr
        ("sigTemplate: " ++ fam)
        fam
        [ ("substShift", "foreach (c :: Nat) (s :: U) (t :: {X}) -> {su} c s ({sh} c t) :~: t")
        , ("shiftShift", "forall (i :: Nat) (c :: Nat).\n    LE i c ->\n    foreach (t :: {X}) ->\n    {sh} (Succ c) ({sh} i t) :~: {sh} i ({sh} c t)")
        , ("shiftSubst", "foreach (i :: Nat) (c :: Nat) ->\n    LE i c ->\n    foreach (s :: U) (t :: {X}) ->\n    {su} (Succ c) (shiftU i s) ({sh} i t) :~: {sh} i ({su} c s t)")
        , ("shiftInst", "foreach (j :: Nat) (c :: Nat) ->\n    LE j c ->\n    foreach (t :: U) (b :: {X}) ->\n    {sh} c ({su} j t b) :~: {su} j (shiftU c t) ({sh} (Succ c) b)")
        , ("substSubst", "foreach (j :: Nat) (c :: Nat) ->\n    LE j c ->\n    foreach (s :: U) (t :: U) (b :: {X}) ->\n    {su} c s ({su} j t b) :~: {su} j (substU c s t) ({su} (Succ c) (shiftU j s) b)")
        ]

prefixU :: String -> [String]
prefixU fam =
    lookupErr
        ("prefixU: " ++ fam)
        fam
        [ ("substShift", [])
        , ("shiftShift", [])
        , ("shiftSubst", ["shiftShiftU (LEZero :: LE Zero i) s"])
        , ("shiftInst", ["shiftShiftU (LEZero :: LE Zero c) t"])
        , ("substSubst", ["shiftSubstU Zero c LEZero s t", "shiftShiftU (LEZero :: LE Zero j) s"])
        ]

docU :: String -> String
docU fam =
    lookupErr
        ("docU: " ++ fam)
        fam
        [ ("substShift", "A substitution at a fresh variable cancels a shift.")
        , ("shiftShift", "Two shifts commute: for @i <= c@.")
        , ("shiftSubst", "A shift commutes with a substitution above it: for @i <= c@.")
        , ("shiftInst", "A shift above a substitution moves into it: for @j <= c@.")
        , ("substSubst", "Two substitutions commute: for @j <= c@.")
        ]

varCaseU :: String -> String
varCaseU fam =
    lookupErr
        ("varCaseU: " ++ fam)
        fam
        [ ("substShift", "substShiftU c _ (UVar x) = case thickShiftVar c x of\n    Refl -> Refl")
        , ("shiftShift", "shiftShiftU le (UVar x) = case shiftVarShiftVarE le x of\n    Refl -> Refl")
        , ("shiftSubst", "shiftSubstU i c le s (UVar x) = shiftSubstVarU x i c le s (tri x c) (dich i x)")
        , ("shiftInst", "shiftInstU j c le t (UVar x) = shiftInstVarU x j c le t (tri x j)")
        , ("substSubst", "substSubstU j c le s t (UVar x) = substSubstVarU x j c le s t (tri x j)")
        ]

enterBinder :: String -> String
enterBinder =
    replaceWords
        [ ("i", "(Succ i)")
        , ("c", "(Succ c)")
        , ("j", "(Succ j)")
        , ("le", "(LESucc le)")
        , ("s", "(shiftU Zero s)")
        , ("t", "(shiftU Zero t)")
        ]

callU :: String -> String -> String -> String
callU fam "BB" v = enterBinder (callU fam "B" v)
callU fam f v
    | f `notElem` ["B", "Bs"] = n ++ " " ++ headArgsU fam ++ " " ++ v
    | otherwise = case fam of
        "substShift" -> n ++ " (Succ c) (shiftU Zero s) " ++ v
        "shiftShift" -> n ++ " (LESucc le) " ++ v
        "shiftSubst" -> n ++ " (Succ i) (Succ c) (LESucc le) (shiftU Zero s) " ++ v
        "shiftInst" -> n ++ " (Succ j) (Succ c) (LESucc le) (shiftU Zero t) " ++ v
        "substSubst" -> n ++ " (Succ j) (Succ c) (LESucc le) (shiftU Zero s) (shiftU Zero t) " ++ v
        _ -> error ("callU: " ++ fam)
  where
    n = fam ++ if f `elem` ["Us", "Bs"] then "Us" else "U"

renderFamilies :: [UCtor] -> String
renderFamilies cs = intercalate "\n" (concat [perSort fam sort | fam <- fams, sort <- ["U", "Us"]])
  where
    fams = ["substShift", "shiftShift", "shiftSubst", "shiftInst", "substSubst"]
    perSort fam sort =
        [ "-- | " ++ (if sort == "U" then docU fam else "'" ++ fam ++ "U' on each term of a list.")
        , if '\n' `elem` sig || length sig > 80 then n ++ " ::\n    " ++ sig else n ++ " :: " ++ sig
        ]
            ++ body
            ++ [""]
      where
        n = fam ++ sort
        tyX = if sort == "U" then "U" else "List U"
        sh = if sort == "U" then "shiftU" else "shiftUs"
        su = if sort == "U" then "substU" else "substUs"
        sig = fmt [("X", tyX), ("sh", sh), ("su", su)] (sigTemplate fam)
        body
            | sort == "U" = varCaseU fam : map ctorEq cs
            | otherwise =
                [ n ++ " " ++ wildArgsU fam ++ " [] = Refl"
                , n ++ " " ++ headArgsU fam ++ " (x : xs) = " ++ nestRefl [callU fam "U" "x", callU fam "Us" "xs"]
                ]
        ctorEq (c, fs, _) =
            let names = pats fs
                calls = [callU fam f ("a" ++ show k) | (k, f) <- zip [0 :: Int ..] fs, not (isStaticU f)]
                pre1 = if any (`elem` ["B", "Bs", "BB"]) fs then prefixU fam else []
                pre = if "BB" `elem` fs then pre1 ++ map enterBinder (prefixU fam) else pre1
                pat = if null names then "(" ++ c ++ " )" else conApp c names
             in if null calls
                    then n ++ " " ++ wildArgsU fam ++ " " ++ pat ++ " = Refl"
                    else n ++ " " ++ headArgsU fam ++ " " ++ pat ++ " = " ++ nestRefl (pre ++ calls)

coercionMarker :: String
coercionMarker =
    intercalate
        "\n"
        [ "    UNode (Succ (Succ Zero)) Zero"
        , "        [ UNom (UCon Zero (Succ Zero) [])"
        , "        , UNode (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) Zero []"
        , "        , UBind (UNode (Succ Zero) Zero [UVisibility VisibleClass, UNom (UCon Zero (Succ Zero) []), UVar Zero, UBind (UVar (Succ Zero))])"
        , "        ]"
        ]

varsBlock :: String
varsBlock =
    unlines
        [ "-- | The variable case of 'shiftSubstU'."
        , "shiftSubstVarU ::"
        , "    foreach (x :: Nat) (i :: Nat) (c :: Nat) ->"
        , "    LE i c ->"
        , "    foreach (s :: U) ->"
        , "    Tri x c ->"
        , "    Dich i x ->"
        , "    substVarU (shiftU i s) (thick (Succ c) (shiftVar i x)) :~: shiftU i (substVarU s (thick c x))"
        , "shiftSubstVarU x i c _ _ (TriLt xc) (DichGt xi) = case thickLt c x xc of"
        , "    Refl -> case shiftVarLt i x xi of"
        , "        Refl -> case thickLt (Succ c) x (ltSuccR xc) of"
        , "            Refl -> Refl"
        , "shiftSubstVarU x i c _ _ (TriLt xc) (DichLe ix) = case thickLt c x xc of"
        , "    Refl -> case shiftVarGe i x ix of"
        , "        Refl -> case thickLt (Succ c) (Succ x) (LESucc xc) of"
        , "            Refl -> Refl"
        , "shiftSubstVarU _ i c le _ (TriEq Refl) _ = case thickEq c of"
        , "    Refl -> case shiftVarGe i c le of"
        , "        Refl -> case thickEq (Succ c) of"
        , "            Refl -> Refl"
        , "shiftSubstVarU _ i c le _ (TriGt y Refl cy) _ = case thickGt c y cy of"
        , "    Refl -> case shiftVarGe i y (leTrans le cy) of"
        , "        Refl -> case shiftVarGe i (Succ y) (leSuccR (leTrans le cy)) of"
        , "            Refl -> case thickGt (Succ c) (Succ y) (LESucc cy) of"
        , "                Refl -> Refl"
        , ""
        , "-- | The variable case of 'shiftInstU'."
        , "shiftInstVarU ::"
        , "    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->"
        , "    LE j c ->"
        , "    foreach (t :: U) ->"
        , "    Tri x j ->"
        , "    shiftU c (substVarU t (thick j x)) :~: substVarU (shiftU c t) (thick j (shiftVar (Succ c) x))"
        , "shiftInstVarU x j c le _ (TriLt xj) = case thickLt j x xj of"
        , "    Refl -> case shiftVarLt c x (ltLeTrans xj le) of"
        , "        Refl -> case shiftVarLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of"
        , "            Refl -> Refl"
        , "shiftInstVarU _ j c le _ (TriEq Refl) = case thickEq j of"
        , "    Refl -> case shiftVarLt (Succ c) j (leToLtSucc le) of"
        , "        Refl -> Refl"
        , "shiftInstVarU _ j c _ _ (TriGt y Refl jy) = case thickGt j y jy of"
        , "    Refl -> case thickGt j (shiftVar c y) (leTrans jy (leShiftVar c y)) of"
        , "        Refl -> Refl"
        , ""
        , "-- | The variable case of 'substSubstU'."
        , "substSubstVarU ::"
        , "    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->"
        , "    LE j c ->"
        , "    foreach (s :: U) (t :: U) ->"
        , "    Tri x j ->"
        , "    substU c s (substVarU t (thick j x))"
        , "        :~: substU j (substU c s t) (substVarU (shiftU j s) (thick (Succ c) x))"
        , "substSubstVarU x j c le _ _ (TriLt xj) = case thickLt j x xj of"
        , "    Refl -> case thickLt c x (ltLeTrans xj le) of"
        , "        Refl -> case thickLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of"
        , "            Refl -> Refl"
        , "substSubstVarU _ j c le _ _ (TriEq Refl) = case thickEq j of"
        , "    Refl -> case thickLt (Succ c) j (leToLtSucc le) of"
        , "        Refl -> Refl"
        , "substSubstVarU _ j c le s t (TriGt y Refl jy) = case thickGt j y jy of"
        , "    Refl -> substSubstAboveU y j c le s t jy (tri y c)"
        , ""
        , "{- | The case @x = y + 1@ with @j <= y@ of 'substSubstVarU'. -}"
        , "substSubstAboveU ::"
        , "    foreach (y :: Nat) (j :: Nat) (c :: Nat) ->"
        , "    LE j c ->"
        , "    foreach (s :: U) (t :: U) ->"
        , "    LE j y ->"
        , "    Tri y c ->"
        , "    substU c s (UVar y)"
        , "        :~: substU j (substU c s t) (substVarU (shiftU j s) (thick (Succ c) (Succ y)))"
        , "substSubstAboveU y j c _ _ _ jy (TriLt yc) = case thickLt c y yc of"
        , "    Refl -> case thickLt (Succ c) (Succ y) (LESucc yc) of"
        , "        Refl -> case thickGt j y jy of"
        , "            Refl -> Refl"
        , "substSubstAboveU _ j c _ s t _ (TriEq Refl) = case thickEq c of"
        , "    Refl -> case thickEq (Succ c) of"
        , "        Refl -> case substShiftU j (substU c s t) s of"
        , "            Refl -> Refl"
        , "substSubstAboveU _ j c le _ _ _ (TriGt z Refl cz) = case thickGt c z cz of"
        , "    Refl -> case thickGt (Succ c) (Succ z) (LESucc cz) of"
        , "        Refl -> case thickGt j z (leTrans le cz) of"
        , "            Refl -> Refl"
        ]

opsBlock :: String
opsBlock =
    replaceAll "@COERCION_MARKER@" coercionMarker $
        unlines
            [ "-- | Closed dummy erased term (the erasure of 'unitBody', disjoint from @UNode Zero@)."
            , "uBullet :: U"
            , "uBullet ="
            , "@COERCION_MARKER@"
            , ""
            , "-- | An application to many arguments."
            , "applyU :: U -> List U -> U"
            , "applyU f [] = f"
            , "applyU f (a : as) = applyU (UApp f a) as"
            , ""
            , "-- | Curried type application to a list of argument terms, left to right."
            , "applyTyU :: U -> List U -> U"
            , "applyTyU f [] = f"
            , "applyTyU f (a : as) = applyTyU (UTyApp f a) as"
            , ""
            , "-- | An erased type constructor applied to a list of argument terms."
            , "uConApp :: Nat -> List U -> U"
            , "uConApp d as = applyTyU (UNode Zero d []) as"
            , ""
            , "-- | The result of decomposing an erased curried type-constructor spine."
            , "data UConSpine"
            , "    = NoUConSpine"
            , "    | IsUConSpine Nat (List U)"
            , "    deriving (Eq, Show)"
            , ""
            , "-- | Accumulate arguments of a curried type-constructor spine."
            , "uConSpineAcc :: U -> List U -> UConSpine"
            , "uConSpineAcc (UNode Zero d []) acc = IsUConSpine d acc"
            , "uConSpineAcc (UTyApp f a) acc = uConSpineAcc f (a : acc)"
            , "uConSpineAcc (UNode Zero _ (_ : _)) _ = NoUConSpine"
            , "uConSpineAcc (UNode (Succ _) _ _) _ = NoUConSpine"
            , "uConSpineAcc (UVisibility _) _ = NoUConSpine"
            , "uConSpineAcc (ULit _) _ = NoUConSpine"
            , "uConSpineAcc (UVar _) _ = NoUConSpine"
            , "uConSpineAcc (ULam _) _ = NoUConSpine"
            , "uConSpineAcc (UApp _ _) _ = NoUConSpine"
            , "uConSpineAcc (UPack _ _) _ = NoUConSpine"
            , "uConSpineAcc (UOpen _ _) _ = NoUConSpine"
            , "uConSpineAcc (UCon _ _ _) _ = NoUConSpine"
            , "uConSpineAcc (UBind _) _ = NoUConSpine"
            , "uConSpineAcc (UNom _) _ = NoUConSpine"
            , "uConSpineAcc (UCase _ _) _ = NoUConSpine"
            , "uConSpineAcc (UCaseLit _ _ _ _) _ = NoUConSpine"
            , "uConSpineAcc (UCaseR _ _) _ = NoUConSpine"
            , "uConSpineAcc (UFam _ _) _ = NoUConSpine"
            , "uConSpineAcc (UFix _) _ = NoUConSpine"
            , ""
            , "-- | Decompose an erased type-constructor spine @uConApp d as@."
            , "uConSpine :: U -> UConSpine"
            , "uConSpine u = uConSpineAcc u []"
            , ""
            , "-- | The term at a position of a list, or 'uBullet' when the list is too short."
            , "nthU :: List U -> Nat -> U"
            , "nthU [] _ ="
            , "@COERCION_MARKER@"
            , "nthU (a : _) Zero = a"
            , "nthU (_ : as) (Succ i) = nthU as i"
            , ""
            , "-- | A shift moves into an application to many arguments."
            , "shiftApplyU :: foreach (c :: Nat) (f :: U) (as :: List U) -> shiftU c (applyU f as) :~: applyU (shiftU c f) (shiftUs c as)"
            , "shiftApplyU _ _ [] = Refl"
            , "shiftApplyU c f (a : as) = case shiftApplyU c (UApp f a) as of"
            , "    Refl -> Refl"
            , ""
            , "-- | A substitution moves into an application to many arguments."
            , "substApplyU :: foreach (c :: Nat) (s :: U) (f :: U) (as :: List U) -> substU c s (applyU f as) :~: applyU (substU c s f) (substUs c s as)"
            , "substApplyU _ _ _ [] = Refl"
            , "substApplyU c s f (a : as) = case substApplyU c s (UApp f a) as of"
            , "    Refl -> Refl"
            , ""
            , "-- | A shift moves into a curried type application spine."
            , "shiftApplyTyU :: foreach (c :: Nat) (f :: U) (as :: List U) -> shiftU c (applyTyU f as) :~: applyTyU (shiftU c f) (shiftUs c as)"
            , "shiftApplyTyU _ _ [] = Refl"
            , "shiftApplyTyU c f (a : as) = case shiftApplyTyU c (UTyApp f a) as of"
            , "    Refl -> Refl"
            , ""
            , "-- | A substitution moves into a curried type application spine."
            , "substApplyTyU :: foreach (c :: Nat) (s :: U) (f :: U) (as :: List U) -> substU c s (applyTyU f as) :~: applyTyU (substU c s f) (substUs c s as)"
            , "substApplyTyU _ _ _ [] = Refl"
            , "substApplyTyU c s f (a : as) = case substApplyTyU c s (UTyApp f a) as of"
            , "    Refl -> Refl"
            , ""
            , "-- | A shift moves into a position of a list."
            , "shiftNthU :: foreach (c :: Nat) (as :: List U) (i :: Nat) -> shiftU c (nthU as i) :~: nthU (shiftUs c as) i"
            , "shiftNthU _ [] _ = Refl"
            , "shiftNthU _ (_ : _) Zero = Refl"
            , "shiftNthU c (_ : as) (Succ i) = shiftNthU c as i"
            , ""
            , "-- | A substitution moves into a position of a list."
            , "substNthU :: foreach (c :: Nat) (s :: U) (as :: List U) (i :: Nat) -> substU c s (nthU as i) :~: nthU (substUs c s as) i"
            , "substNthU _ _ [] _ = Refl"
            , "substNthU _ _ (_ : _) Zero = Refl"
            , "substNthU c s (_ : as) (Succ i) = substNthU c s as i"
            , ""
            , "-- | Instantiate a package body first at its witness, then at its payload."
            , "openU :: U -> U -> U -> U"
            , "openU w x b = substU Zero x (substU (Succ Zero) (shiftU Zero w) b)"
            , ""
            , "-- | Opening commutes with weakening."
            , "shiftOpenU :: foreach (c :: Nat) (w :: U) (x :: U) (b :: U) -> shiftU c (openU w x b) :~: openU (shiftU c w) (shiftU c x) (shiftU (Succ (Succ c)) b)"
            , "shiftOpenU c w x b = case shiftInstU Zero c LEZero x (substU (Succ Zero) (shiftU Zero w) b) of"
            , "    Refl -> case shiftInstU (Succ Zero) (Succ c) (LESucc LEZero) (shiftU Zero w) b of"
            , "        Refl -> case shiftShiftU (LEZero :: LE Zero c) w of Refl -> Refl"
            , ""
            , "-- | Opening commutes with substitution."
            , "substOpenU :: foreach (c :: Nat) (s :: U) (w :: U) (x :: U) (b :: U) -> substU c s (openU w x b) :~: openU (substU c s w) (substU c s x) (substU (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) b)"
            , "substOpenU c s w x b = case substSubstU Zero c LEZero s x (substU (Succ Zero) (shiftU Zero w) b) of"
            , "    Refl -> case substSubstU (Succ Zero) (Succ c) (LESucc LEZero) (shiftU Zero s) (shiftU Zero w) b of"
            , "        Refl -> case shiftSubstU Zero c LEZero s w of"
            , "            Refl -> case shiftShiftU (LEZero :: LE Zero Zero) s of Refl -> Refl"
            , ""
            , "-- | Simultaneous parameter substitution on erased terms, for newtype unfolding."
            , "substParamsU :: List U -> U -> U"
            , "substParamsU _ (UVisibility l) = UVisibility l"
            , "substParamsU _ (ULit l) = ULit l"
            , "substParamsU us (UVar x) = nthU us x"
            , "substParamsU us (ULam b) = ULam (substParamsU (UVar Zero : shiftUs Zero us) b)"
            , "substParamsU us (UPack w x) = UPack (substParamsU us w) (substParamsU us x)"
            , "substParamsU us (UOpen p b) = UOpen (substParamsU us p) (substParamsU (UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero us)) b)"
            , "substParamsU us (UApp f a) = UApp (substParamsU us f) (substParamsU us a)"
            , "substParamsU us (UCon d i as) = UCon d i (substParamsUs us as)"
            , "substParamsU us (UNode t d as) = UNode t d (substParamsUs us as)"
            , "substParamsU us (UTyApp f a) = UTyApp (substParamsU us f) (substParamsU us a)"
            , "substParamsU us (UBind b) = UBind (substParamsU (UVar Zero : shiftUs Zero us) b)"
            , "substParamsU us (UNom a) = UNom (substParamsU us a)"
            , "substParamsU us (UCase s alts) = UCase (substParamsU us s) (substParamsUs us alts)"
            , "substParamsU us (UCaseLit s keys alts def) = UCaseLit (substParamsU us s) keys (substParamsUs (UVar Zero : shiftUs Zero us) alts) (substParamsU (UVar Zero : shiftUs Zero us) def)"
            , "substParamsU us (UCaseR s alts) = UCaseR (substParamsU us s) (substParamsUs us alts)"
            , "substParamsU us (UFam f args) = UFam f (substParamsUs us args)"
            , "substParamsU us (UFix b) = UFix (substParamsU (UVar Zero : shiftUs Zero us) b)"
            , ""
            , "-- | 'substParamsU' on each term of a list."
            , "substParamsUs :: List U -> List U -> List U"
            , "substParamsUs _ [] = []"
            , "substParamsUs us (a : as) = substParamsU us a : substParamsUs us as"
            , ""
            , "-- | Parameter substitution moves into a curried type application spine."
            , "substParamsApplyTyU :: foreach (us :: List U) (f :: U) (as :: List U) -> substParamsU us (applyTyU f as) :~: applyTyU (substParamsU us f) (substParamsUs us as)"
            , "substParamsApplyTyU _ _ [] = Refl"
            , "substParamsApplyTyU us f (a : as) = substParamsApplyTyU us (UTyApp f a) as"
            , ""
            , "-- | A shift moves into parameter substitution on erased terms."
            , "shiftParamsU :: foreach (c :: Nat) (us :: List U) (u :: U) -> shiftU c (substParamsU us u) :~: substParamsU (shiftUs c us) u"
            , "shiftParamsU _ _ (UVisibility _) = Refl"
            , "shiftParamsU _ _ (ULit _) = Refl"
            , "shiftParamsU c us (UVar x) = shiftNthU c us x"
            , "shiftParamsU c us (ULam b) = case shiftShiftUs (LEZero :: LE Zero c) us of"
            , "    Refl -> case shiftParamsU (Succ c) (UVar Zero : shiftUs Zero us) b of"
            , "        Refl -> Refl"
            , "shiftParamsU c us (UPack w x) = case shiftParamsU c us w of"
            , "    Refl -> case shiftParamsU c us x of Refl -> Refl"
            , "shiftParamsU c us (UOpen p b) = case shiftParamsU c us p of"
            , "    Refl -> case shiftShiftUs (LEZero :: LE Zero c) us of"
            , "        Refl -> case shiftShiftUs (LEZero :: LE Zero (Succ c)) (UVar Zero : shiftUs Zero us) of"
            , "            Refl -> case shiftParamsU (Succ (Succ c)) (UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero us)) b of Refl -> Refl"
            , "shiftParamsU c us (UApp f a) = case shiftParamsU c us f of"
            , "    Refl -> case shiftParamsU c us a of"
            , "        Refl -> Refl"
            , "shiftParamsU c us (UCon _ _ as) = case shiftParamsUs c us as of"
            , "    Refl -> Refl"
            , "shiftParamsU c us (UNode _ _ as) = case shiftParamsUs c us as of"
            , "    Refl -> Refl"
            , "shiftParamsU c us (UTyApp f a) = case shiftParamsU c us f of"
            , "    Refl -> case shiftParamsU c us a of"
            , "        Refl -> Refl"
            , "shiftParamsU c us (UBind b) = case shiftShiftUs (LEZero :: LE Zero c) us of"
            , "    Refl -> case shiftParamsU (Succ c) (UVar Zero : shiftUs Zero us) b of"
            , "        Refl -> Refl"
            , "shiftParamsU c us (UNom a) = case shiftParamsU c us a of"
            , "    Refl -> Refl"
            , "shiftParamsU c us (UCase s alts) = case shiftParamsU c us s of"
            , "    Refl -> case shiftParamsUs c us alts of"
            , "        Refl -> Refl"
            , "shiftParamsU c us (UCaseLit s _ alts def) = case shiftParamsU c us s of"
            , "    Refl -> case shiftShiftUs (LEZero :: LE Zero c) us of"
            , "        Refl -> case shiftParamsUs (Succ c) (UVar Zero : shiftUs Zero us) alts of"
            , "            Refl -> case shiftParamsU (Succ c) (UVar Zero : shiftUs Zero us) def of"
            , "                Refl -> Refl"
            , "shiftParamsU c us (UCaseR s alts) = case shiftParamsU c us s of"
            , "    Refl -> case shiftParamsUs c us alts of"
            , "        Refl -> Refl"
            , "shiftParamsU c us (UFam _ args) = case shiftParamsUs c us args of Refl -> Refl"
            , "shiftParamsU c us (UFix b) = case shiftShiftUs (LEZero :: LE Zero c) us of"
            , "    Refl -> case shiftParamsU (Succ c) (UVar Zero : shiftUs Zero us) b of"
            , "        Refl -> Refl"
            , ""
            , "-- | 'shiftParamsU' on each term of a list."
            , "shiftParamsUs :: foreach (c :: Nat) (us :: List U) (as :: List U) -> shiftUs c (substParamsUs us as) :~: substParamsUs (shiftUs c us) as"
            , "shiftParamsUs _ _ [] = Refl"
            , "shiftParamsUs c us (a : as) = case shiftParamsU c us a of"
            , "    Refl -> case shiftParamsUs c us as of"
            , "        Refl -> Refl"
            , ""
            , "-- | A substitution moves into parameter substitution on erased terms."
            , "substSubstParamsU :: foreach (c :: Nat) (s :: U) (us :: List U) (u :: U) -> substU c s (substParamsU us u) :~: substParamsU (substUs c s us) u"
            , "substSubstParamsU _ _ _ (UVisibility _) = Refl"
            , "substSubstParamsU _ _ _ (ULit _) = Refl"
            , "substSubstParamsU c s us (UVar x) = substNthU c s us x"
            , "substSubstParamsU c s us (ULam b) = case shiftSubstUs Zero c LEZero s us of"
            , "    Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of"
            , "        Refl -> Refl"
            , "substSubstParamsU c s us (UPack w x) = case substSubstParamsU c s us w of"
            , "    Refl -> case substSubstParamsU c s us x of Refl -> Refl"
            , "substSubstParamsU c s us (UOpen p b) = case substSubstParamsU c s us p of"
            , "    Refl -> case shiftSubstUs Zero c LEZero s us of"
            , "        Refl -> case shiftSubstUs Zero (Succ c) LEZero (shiftU Zero s) (UVar Zero : shiftUs Zero us) of"
            , "            Refl -> case substSubstParamsU (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) (UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero us)) b of Refl -> Refl"
            , "substSubstParamsU c s us (UApp f a) = case substSubstParamsU c s us f of"
            , "    Refl -> case substSubstParamsU c s us a of"
            , "        Refl -> Refl"
            , "substSubstParamsU c s us (UCon _ _ as) = case substSubstParamsUs c s us as of"
            , "    Refl -> Refl"
            , "substSubstParamsU c s us (UNode _ _ as) = case substSubstParamsUs c s us as of"
            , "    Refl -> Refl"
            , "substSubstParamsU c s us (UTyApp f a) = case substSubstParamsU c s us f of"
            , "    Refl -> case substSubstParamsU c s us a of"
            , "        Refl -> Refl"
            , "substSubstParamsU c s us (UBind b) = case shiftSubstUs Zero c LEZero s us of"
            , "    Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of"
            , "        Refl -> Refl"
            , "substSubstParamsU c s us (UNom a) = case substSubstParamsU c s us a of"
            , "    Refl -> Refl"
            , "substSubstParamsU c s us (UCase s0 alts) = case substSubstParamsU c s us s0 of"
            , "    Refl -> case substSubstParamsUs c s us alts of"
            , "        Refl -> Refl"
            , "substSubstParamsU c s us (UCaseLit s0 _ alts def) = case substSubstParamsU c s us s0 of"
            , "    Refl -> case shiftSubstUs Zero c LEZero s us of"
            , "        Refl -> case substSubstParamsUs (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) alts of"
            , "            Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) def of"
            , "                Refl -> Refl"
            , "substSubstParamsU c s us (UCaseR s0 alts) = case substSubstParamsU c s us s0 of"
            , "    Refl -> case substSubstParamsUs c s us alts of"
            , "        Refl -> Refl"
            , "substSubstParamsU c s us (UFam _ args) = case substSubstParamsUs c s us args of Refl -> Refl"
            , "substSubstParamsU c s us (UFix b) = case shiftSubstUs Zero c LEZero s us of"
            , "    Refl -> case substSubstParamsU (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of"
            , "        Refl -> Refl"
            , ""
            , "-- | 'substSubstParamsU' on each term of a list."
            , "substSubstParamsUs :: foreach (c :: Nat) (s :: U) (us :: List U) (as :: List U) -> substUs c s (substParamsUs us as) :~: substParamsUs (substUs c s us) as"
            , "substSubstParamsUs _ _ _ [] = Refl"
            , "substSubstParamsUs c s us (a : as) = case substSubstParamsU c s us a of"
            , "    Refl -> case substSubstParamsUs c s us as of"
            , "        Refl -> Refl"
            ]

untypedHeader :: String
untypedHeader =
    unlines
        ( [ "{-# LANGUAGE AllowAmbiguousTypes #-}"
          , "{-# LANGUAGE DependentTypes #-}"
          , "{-# OPTIONS_GHC -Werror=incomplete-patterns #-}"
          , ""
          , "{- | The erased terms of the consistency proof of the second kernel (Note"
          , "[Erased terms] in \"DHCore.Dep.Erase\"): one syntax for types and"
          , "expressions, without type annotations, casts and coercions. The shift and"
          , "substitution functions have the lemmas of \"DHCore.Lemmas\". See Note"
          , "[Variable lemmas by comparison] in \"DHCore.Arith\"."
          , ""
          , "scripts/gen-dep.hs untyped generates this module from a table of the"
          , "constructors."
          , "-}"
          , "module DHCore.Dep.Untyped ("
          ]
            ++ ["    " ++ n ++ "," | n <- exportNames]
            ++ [ ") where"
               , ""
               , "import DHCore.Arith"
               , "import DHCore.Dep.Prim (PrimLit)"
               , "import DHCore.Type (shiftVar (..), thick (..))"
               , "import Data.Nat.Dependent (Nat (..))"
               , "import Data.Type.Equality ((:~:) (Refl))"
               , "import GHC.List (List)"
               , ""
               ]
        )
  where
    exportNames =
        [ "VisibilityClass (..)"
        , "U (..)"
        , "uBullet (..)"
        , "shiftU (..)"
        , "shiftUs (..)"
        , "substVarU (..)"
        , "substU (..)"
        , "substUs (..)"
        , "applyU (..)"
        , "applyTyU (..)"
        , "uConApp (..)"
        , "UConSpine (..)"
        , "uConSpineAcc (..)"
        , "uConSpine (..)"
        , "nthU (..)"
        , "shiftApplyU (..)"
        , "substApplyU (..)"
        , "shiftApplyTyU (..)"
        , "substApplyTyU (..)"
        , "shiftNthU (..)"
        , "substNthU (..)"
        , "openU (..)"
        , "shiftOpenU (..)"
        , "substOpenU (..)"
        , "substParamsU (..)"
        , "substParamsUs (..)"
        , "substParamsApplyTyU (..)"
        , "shiftParamsU (..)"
        , "shiftParamsUs (..)"
        , "substSubstParamsU (..)"
        , "substSubstParamsUs (..)"
        ]
            ++ concat
                [ [fam ++ "U (..)", fam ++ "Us (..)"]
                | fam <- ["substShift", "shiftShift", "shiftSubst", "shiftInst", "substSubst"]
                ]

-- | Render "DHCore.Dep.Untyped".
renderUntyped :: String
renderUntyped =
    untypedHeader ++ renderDefs ++ "\n" ++ opsBlock ++ "\n" ++ renderFamilies untypedCtors ++ "\n" ++ varsBlock

-- | Render "DHCore.Dep.EraseThm.RuntimeLemmas".
renderRuntime :: String
renderRuntime = runtimeHeader ++ replaceWords renameMap (renderFamilies runtimeCtors ++ "\n" ++ varsBlock)
  where
    stems =
        [ "shift"
        , "subst"
        , "shiftShift"
        , "substShift"
        , "shiftSubst"
        , "shiftInst"
        , "substSubst"
        , "shiftInstVar"
        , "shiftSubstVar"
        , "substSubstVar"
        , "substSubstAbove"
        ]
    renameMap =
        [ ("U", "RTerm")
        , ("UVar", "RVar")
        , ("substVarU", "substRVar")
        ]
            ++ concat [[(s ++ "U", s ++ "RTerm"), (s ++ "Us", s ++ "RTerms")] | s <- stems]
    runtimeHeader =
        unlines
            [ "{-# LANGUAGE AllowAmbiguousTypes #-}"
            , "{-# LANGUAGE DependentTypes #-}"
            , "{-# OPTIONS_GHC -Werror=incomplete-patterns #-}"
            , ""
            , "-- | Runtime shift and substitution laws. Generated by scripts/gen-dep.hs runtime."
            , "module DHCore.Dep.EraseThm.RuntimeLemmas ("
            , "    shiftShiftRTerm (..),"
            , "    substShiftRTerms (..),"
            , "    shiftInstRTerm (..),"
            , "    shiftInstRTerms (..),"
            , "    substSubstRTerm (..),"
            , "    substSubstRTerms (..),"
            , ") where"
            , ""
            , "import DHCore.Arith"
            , "import DHCore.Dep.EraseThm.Runtime"
            , "import DHCore.Type (shiftVar (..), thick (..))"
            , "import Data.Nat.Dependent (Nat (..))"
            , "import Data.Type.Equality ((:~:) (Refl))"
            , "import GHC.List (List)"
            , ""
            ]
