{- | Generate the intrinsically scoped syntax modules:
"DHCore.Dep.Scoped", "DHCore.Dep.Indexed", "DHCore.Dep.Indexed.Fixed",
"DHCore.Dep.Indexed.Operations", and "DHCore.Dep.Indexed.Params".
-}
module GenDep.Indexed (
    renderScoped,
    renderIndexed,
    renderIndexedFixed,
    renderIndexedOperations,
    renderIndexedParams,
) where

import Data.Char (toUpper)
import Data.List (intercalate)
import GenDep.Syntax

baseNames :: [(String, String)]
baseNames =
    [ ("K", "Kind")
    , ("Ty", "Ty")
    , ("Co", "Co")
    , ("RCo", "RCo")
    , ("RArg", "RArg")
    , ("E", "Expr")
    ]

listElem :: [(String, String)]
listElem =
    [ ("Tys", "Ty")
    , ("Cos", "Co")
    , ("RArgs", "RArg")
    , ("Es", "E")
    ]

allSorts :: [String]
allSorts = map fst baseNames ++ map fst listElem

varSorts :: [(String, (String, String, String, String))]
varSorts =
    [ ("Ty", ("TVar", "n", "t", "substVar"))
    , ("Co", ("CoVar", "d", "c", "substCoVar"))
    , ("RCo", ("RCoVar", "d", "c", "substRCoVar"))
    , ("E", ("EVar", "n", "t", "substEVar"))
    ]

staticType :: String -> String
staticType "N" = "Nat"
staticType "Tags" = "List R.SlotTag"
staticType "PrimKeys" = "List R.PrimLit"
staticType s = "R." ++ s

scopedType :: String -> String -> String
scopedType sort scope = case lookup sort listElem of
    Just el -> "List (" ++ lookupErr ("scopedType: " ++ el) el baseNames ++ " " ++ scope ++ ")"
    Nothing -> lookupErr ("scopedType: " ++ sort) sort baseNames ++ " " ++ scope

rawType :: String -> String
rawType sort = case lookup sort listElem of
    Just el -> "List R." ++ lookupErr ("rawType: " ++ el) el baseNames
    Nothing -> "R." ++ lookupErr ("rawType: " ++ sort) sort baseNames

rawOp :: String -> String -> String
rawOp op "K" = "R." ++ op ++ "Kind"
rawOp op sort = "R." ++ op ++ sort

capFirst :: String -> String
capFirst [] = []
capFirst (c : cs) = toUpper c : cs

-- ---------------------------------------------------------------------------
-- DHCore.Dep.Indexed
-- ---------------------------------------------------------------------------

-- | Render "DHCore.Dep.Indexed".
renderIndexed :: String
renderIndexed =
    indexedHeader
        ++ "\n"
        ++ concatMap (\s -> intercalate "\n" (definition s) ++ "\n\n") (map fst baseNames)
        ++ concatMap (\s -> intercalate "\n" (project s) ++ "\n\n") allSorts
        ++ concatMap (\s -> intercalate "\n" (elaborate s) ++ "\n\n") allSorts
        ++ indexedFooter
  where
    definition sort =
        [ "-- | The scope-indexed form of 'R." ++ ty ++ "'."
        , "type " ++ ty ++ " :: Scope -> Type"
        , "data " ++ ty ++ " s where"
        ]
            ++ [ "    " ++ c ++ " :: Fin " ++ bound ++ " -> " ++ ty ++ " (Bounds d n)"
               | Just (c, bound, _, _) <- [lookup sort varSorts]
               ]
            ++ [ "    " ++ c ++ " :: " ++ intercalate " -> " (fieldTypes fields ++ [ty ++ " (Bounds d n)"])
               | (c, fields) <- ctorsOf sort
               ]
      where
        ty = lookupErr ("definition: " ++ sort) sort baseNames
        fieldTypes fs =
            [ if isStatic f
                then staticType f
                else scopedType f ("(Bounds " ++ deeper "Succ" "d" depth ++ " " ++ deeper "Succ" "n" depth ++ ")")
            | (f, depth) <- fs
            ]

    project sort =
        [ "-- | Forget the finite bounds of " ++ sort ++ "."
        , "forget" ++ sort ++ " :: forall {s :: Scope}. " ++ scopedType sort "s" ++ " -> " ++ rawType sort
        ]
            ++ case lookup sort listElem of
                Just el ->
                    [ "forget" ++ sort ++ " [] = []"
                    , "forget" ++ sort ++ " (x : xs) = forget" ++ el ++ " x : forget" ++ sort ++ " xs"
                    ]
                Nothing ->
                    [ "forget" ++ sort ++ " (" ++ c ++ " i) = R." ++ c ++ " (finToNat i)"
                    | Just (c, _, _, _) <- [lookup sort varSorts]
                    ]
                        ++ [ let names = ["x" ++ show i | i <- [0 .. length fields - 1]]
                                 pat = appParen (unwords (c : names))
                                 args =
                                    [ if isStatic f then n else "(forget" ++ f ++ " " ++ n ++ ")"
                                    | (n, (f, _)) <- zip names fields
                                    ]
                              in "forget" ++ sort ++ " " ++ pat ++ " = " ++ unwords (("R." ++ c) : args)
                           | (c, fields) <- ctorsOf sort
                           ]

    elaborate sort =
        [ "-- | A scoped value that forgets to the given raw " ++ sort ++ "."
        , "type " ++ image ++ " :: Scope -> " ++ appParen (rawType sort) ++ " -> Type"
        , "data " ++ image ++ " s raw where"
        , "    " ++ image ++ " :: Is (v :: " ++ scopedType sort "s" ++ ") -> forget" ++ sort ++ " v :~: raw -> " ++ image ++ " s raw"
        , ""
        , "-- | Elaborate raw " ++ sort ++ " and establish its round trip."
        , "elaborate" ++ sort ++ " :: foreach (d :: Nat) (n :: Nat) (raw :: " ++ rawType sort ++ ") -> Maybe (" ++ image ++ " (Bounds d n) raw)"
        ]
            ++ case lookup sort listElem of
                Just el ->
                    [ "elaborate" ++ sort ++ " _ _ [] = Just (" ++ image ++ " (Is []) Refl)"
                    , "elaborate" ++ sort ++ " d n (x : xs) ="
                    , "    elaborate" ++ el ++ " d n x >>=? \\(Image" ++ el ++ " (Is y) Refl) ->"
                    , "        elaborate" ++ sort ++ " d n xs >>=? \\(" ++ image ++ " (Is ys) Refl) -> Just (" ++ image ++ " (Is (y : ys)) Refl)"
                    ]
                Nothing ->
                    [ "elaborate" ++ sort ++ " d n (R." ++ c ++ " x) = position " ++ bound ++ " x >>=? \\(Position i) -> Just (" ++ image ++ " (Is (" ++ c ++ " i)) Refl)"
                    | Just (c, bound, _, _) <- [lookup sort varSorts]
                    ]
                        ++ concatMap elabCtor (ctorsOf sort)
      where
        image = "Image" ++ sort
        elabCtor (c, fields) =
            let indexed = zip [0 :: Int ..] fields
                rawNames = ["x" ++ show i | (i, _) <- indexed]
                checked = [(i, f, depth) | (i, (f, depth)) <- indexed, not (isStatic f)]
                pat = appParen (unwords (("R." ++ c) : rawNames))
                outNames = [if isStatic f then "x" ++ show i else "y" ++ show i | (i, (f, _)) <- indexed]
                binds =
                    [ replicate (4 * (k + 1)) ' '
                        ++ "elaborate"
                        ++ f
                        ++ " "
                        ++ deeper "Succ" "d" depth
                        ++ " "
                        ++ deeper "Succ" "n" depth
                        ++ " x"
                        ++ show i
                        ++ " >>=? \\(Image"
                        ++ f
                        ++ " (Is y"
                        ++ show i
                        ++ ") Refl) ->"
                    | (k, (i, f, depth)) <- zip [0 :: Int ..] checked
                    ]
                finalLine =
                    replicate (4 * (length checked + 1)) ' '
                        ++ "Just ("
                        ++ image
                        ++ " (Is "
                        ++ appParen (unwords (c : outNames))
                        ++ ") Refl)"
             in ("elaborate" ++ sort ++ " " ++ (if null checked then "_ _" else "d n") ++ " " ++ pat ++ " =")
                    : binds
                    ++ [finalLine]

indexedHeader :: String
indexedHeader =
    unlines
        [ "{-# LANGUAGE DependentTypes #-}"
        , "{-# LANGUAGE NoListTuplePuns #-}"
        , "{-# OPTIONS_GHC -Werror=incomplete-patterns #-}"
        , ""
        , "-- | Intrinsically scoped syntax and its conversion from raw Core."
        , "-- Generated by scripts/gen-dep.hs indexed from the structural constructor table."
        , "module DHCore.Dep.Indexed where"
        , ""
        , "import Control.Monad.Chain.Dependent ((>>=?))"
        , "import DHCore.Dep.Sig (Is(..))"
        , "import Data.Type.Equality ((:~:)(Refl))"
        , "import Data.Fin.Dependent (Fin(..), finToNat(..))"
        , "import Data.Kind (Type)"
        , "import Data.Nat.Dependent (Nat(..), LE(..), LTNat)"
        , "import Data.Nat.Order.Dependent (ltZeroSucc)"
        , "import qualified DHCore.Dep.Syntax as R"
        , "import GHC.List (List)"
        , ""
        , "{- Note [Bounds of declaration syntax]"
        , "~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~"
        , "Bounds d n describes one de Bruijn telescope. Type and term variables"
        , "range over n entries. Coercion variables range over its local prefix d."
        , "A declaration parameter can be a free type variable. It cannot be a"
        , "free coercion variable. A declaration starts at Bounds Zero n. Under a"
        , "local binder both bounds increase by one."
        , "-}"
        , "data Scope = Bounds Nat Nat"
        , ""
        , "-- | A finite position that erases to the given raw index."
        , "data Position (n :: Nat) (x :: Nat) where"
        , "    Position :: foreach (i :: Fin n) -> Position n (finToNat i)"
        , ""
        , "-- | Elaborate one raw de Bruijn index at a specified bound."
        , "position :: foreach (n :: Nat) (x :: Nat) -> Maybe (Position n x)"
        , "position Zero _ = Nothing"
        , "position (Succ _) Zero = Just (Position FZ)"
        , "position (Succ n) (Succ x) = case position n x of"
        , "    Just (Position i) -> Just (Position (FS i))"
        , "    Nothing -> Nothing"
        , ""
        , "-- | Recover a numerical bound for a client of raw syntax."
        , "finiteBound :: forall n. foreach (i :: Fin n) -> LTNat (finToNat i) n"
        , "finiteBound FZ = ltZeroSucc"
        , "finiteBound (FS i) = LESucc (finiteBound i)"
        ]

indexedFooter :: String
indexedFooter =
    unlines
        [ ""
        , "-- | Compatibility name for a finite kind and its raw equation."
        , "type ScopedK d n = ImageK (Bounds d n)"
        , ""
        , "-- | Compatibility name for a finite type and its raw equation."
        , "type ScopedTy d n = ImageTy (Bounds d n)"
        , ""
        , "-- | Select the bounded type carried by an index kind."
        , "indexTypeScope :: ImageK (Bounds d n) (R.KTy t) -> ImageTy (Bounds d n) t"
        , "indexTypeScope (ImageK (Is k) eq) = scopedIndex k eq"
        , ""
        , "scopedIndex :: foreach (k :: Kind (Bounds d n)) -> forgetK k :~: R.KTy t -> ImageTy (Bounds d n) t"
        , "scopedIndex (KTy t) Refl = ImageTy (Is t) Refl"
        , "scopedIndex KType eq = case eq of {}"
        , "scopedIndex (KUnboxed _) eq = case eq of {}"
        , "scopedIndex (KFun _ _ _) eq = case eq of {}"
        ]

-- ---------------------------------------------------------------------------
-- DHCore.Dep.Indexed.Fixed
-- ---------------------------------------------------------------------------

-- | Render "DHCore.Dep.Indexed.Fixed".
renderIndexedFixed :: String
renderIndexedFixed =
    unlines $
        [fixedHeader]
            ++ concat
                [ fixedDef sort mode
                | mode <- ["fixedBound", "fixed", "recover"]
                , sort <- allSorts
                ]
  where
    fixedDef sort mode
        | mode == "fixed" =
            let ts = scopedType sort "(Bounds n n)"
             in [ ""
                , "-- | A bounded " ++ raw ++ " is fixed by weakening at its boundary."
                , "fixed" ++ sort ++ " :: foreach (n :: Nat) (v :: " ++ ts ++ ") -> " ++ shift ++ " n (forget" ++ sort ++ " v) :~: forget" ++ sort ++ " v"
                , "fixed" ++ sort ++ " n = fixedBound" ++ sort ++ " n n (leRefl n)"
                ]
        | otherwise =
            hdr ++ varLine ++ concatMap ctorLines equations
      where
        raw = rawType sort
        shift = rawOp "shift" sort
        name = mode ++ sort
        hdr = case mode of
            "recover" ->
                [ ""
                , "-- | Reconstruct the finite image of a fixed " ++ raw ++ "."
                , name ++ " :: foreach (n :: Nat) (x :: " ++ raw ++ ") -> " ++ shift ++ " n x :~: x -> Image" ++ sort ++ " (Bounds n n) x"
                ]
            _ ->
                let ts = scopedType sort "(Bounds d n)"
                 in [ ""
                    , "-- | A " ++ raw ++ " scoped in @Bounds d n@ with @LE d n@ is fixed by weakening at @n@."
                    , name ++ " :: foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (v :: " ++ ts ++ ") -> " ++ shift ++ " n (forget" ++ sort ++ " v) :~: forget" ++ sort ++ " v"
                    ]
        varLine = case lookup sort varSorts of
            Nothing -> []
            Just (vCtor, _, _, _)
                | mode == "recover" ->
                    [name ++ " n (R." ++ vCtor ++ " x) Refl = case recoverIndex n x Refl of Position i -> Image" ++ sort ++ " (Is (" ++ vCtor ++ " i)) Refl"]
                | sort `elem` ["Co", "RCo"] ->
                    [name ++ " d n le (" ++ vCtor ++ " i) = case fixedBoundIndex d n le i of Refl -> Refl"]
                | otherwise ->
                    [name ++ " _ n _ (" ++ vCtor ++ " i) = case fixedIndex n i of Refl -> Refl"]
        equations = case lookup sort listElem of
            Just el -> [("[]", []), (":", [(el, 0), (sort, 0)])]
            Nothing -> ctorsOf sort
        ctorLines (ctor, fields) =
            let indexed = zip [0 :: Int ..] fields
                xs = ["x" ++ show i | (i, _) <- indexed]
                ys = [if isStatic child then "x" ++ show i else if mode == "recover" then "y" ++ show i else "x" ++ show i | (i, (child, _)) <- indexed]
                calls =
                    [ let bN = deeper "Succ" "n" depth
                          bD = deeper "Succ" "d" depth
                          bLE = deeper "LESucc" "le" depth
                       in if mode == "recover"
                            then ("recover" ++ child ++ " " ++ bN ++ " x" ++ show i ++ " Refl", "Image" ++ child ++ " (Is y" ++ show i ++ ") Refl")
                            else ("fixedBound" ++ child ++ " " ++ bD ++ " " ++ bN ++ " " ++ bLE ++ " x" ++ show i, "Refl")
                    | (i, (child, depth)) <- indexed
                    , not (isStatic child)
                    ]
                pfx = if mode == "recover" && sort `notElem` map fst listElem then "R." else ""
                pat = conApp (pfx ++ ctor) xs
                lhs = case mode of
                    "recover" -> name ++ " " ++ (if null calls then "_" else "n") ++ " " ++ pat ++ " Refl ="
                    _ -> name ++ " " ++ (if null calls then "_ _ _" else "d n le") ++ " " ++ pat ++ " ="
                bodyLines =
                    concat
                        [ let pad = replicate (4 + 8 * k) ' '
                           in [pad ++ "case " ++ expr ++ " of", pad ++ "    " ++ cPat ++ " ->"]
                        | (k, (expr, cPat)) <- zip [0 :: Int ..] calls
                        ]
                finalPad = replicate (4 + 8 * length calls) ' '
                finalExpr =
                    if mode == "recover"
                        then "Image" ++ sort ++ " (Is " ++ conApp ctor ys ++ ") Refl"
                        else "Refl"
             in lhs : bodyLines ++ [finalPad ++ finalExpr]

fixedHeader :: String
fixedHeader =
    unlines
        [ "{-# LANGUAGE DependentTypes #-}"
        , "{-# LANGUAGE NoListTuplePuns #-}"
        , "{-# OPTIONS_GHC -Werror=incomplete-patterns #-}"
        , ""
        , "{- | A raw term has a finite image exactly when shifting at its bound"
        , "leaves it unchanged. Generated by scripts/gen-dep.hs indexed-fixed."
        , "-}"
        , "module DHCore.Dep.Indexed.Fixed where"
        , ""
        , "import DHCore.Dep.Indexed"
        , "import DHCore.Arith (LE (..), ltLeTrans, shiftVarLt)"
        , "import DHCore.Dep.Sig (Is (..))"
        , "import qualified DHCore.Dep.Syntax as R"
        , "import DHCore.Type (shiftVar (..))"
        , "import Data.Fin.Dependent (Fin (..), finToNat (..))"
        , "import Data.Nat.Dependent (Nat (..))"
        , "import Data.Nat.Order.Dependent (leRefl)"
        , "import Data.Type.Equality ((:~:) (Refl))"
        , "import GHC.List (List)"
        , ""
        , "{- Note [Weakening at the scope boundary]"
        , "~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~"
        , "An index below the cutoff stays fixed. Every index at or above it"
        , "increases by one. Under a binder, both the scope and the cutoff increase."
        , "The two structural inductions transport this fact through every syntax"
        , "constructor. Their conclusions also apply to terms with unchecked"
        , "annotations. They require no typing or well-formed signature premise."
        , "-}"
        , ""
        , "-- | Weakening at the upper bound leaves a finite index unchanged."
        , "fixedIndex :: foreach (n :: Nat) (i :: Fin n) -> shiftVar n (finToNat i) :~: finToNat i"
        , "fixedIndex n i = shiftVarLt n (finToNat i) (finiteBound i)"
        , ""
        , "-- | Weakening at an upper bound at least @d@ leaves a @Fin d@ index unchanged."
        , "fixedBoundIndex :: foreach (d :: Nat) (n :: Nat) -> LE d n -> foreach (i :: Fin d) -> shiftVar n (finToNat i) :~: finToNat i"
        , "fixedBoundIndex _ n le i = shiftVarLt n (finToNat i) (ltLeTrans (finiteBound i) le)"
        , ""
        , "-- | A natural number cannot equal its own successor."
        , "noSuccessor :: foreach (x :: Nat) -> Succ x :~: x -> a"
        , "noSuccessor Zero eq = case eq of {}"
        , "noSuccessor (Succ x) Refl = noSuccessor x Refl"
        , ""
        , "-- | Recover a finite index from its weakening equation."
        , "recoverIndex :: foreach (n :: Nat) (x :: Nat) -> shiftVar n x :~: x -> Position n x"
        , "recoverIndex Zero x eq = noSuccessor x eq"
        , "recoverIndex (Succ n) x eq = recoverSucc n x eq"
        , ""
        , "recoverSucc :: foreach (n :: Nat) (x :: Nat) -> shiftVar (Succ n) x :~: x -> Position (Succ n) x"
        , "recoverSucc _ Zero Refl = Position FZ"
        , "recoverSucc n (Succ x) Refl = case recoverIndex n x Refl of Position i -> Position (FS i)"
        ]

-- ---------------------------------------------------------------------------
-- DHCore.Dep.Indexed.Operations
-- ---------------------------------------------------------------------------

-- | Render "DHCore.Dep.Indexed.Operations".
renderIndexedOperations :: String
renderIndexedOperations =
    unlines $
        [opsHeader]
            ++ reflectionLines
            ++ concatMap (varHelpers . fst) varSorts
            ++ concat
                [ structural op sort proof
                | op <- ["shift", "subst"]
                , proof <- [False, True]
                , sort <- allSorts
                ]
  where
    small = "(Bounds d n)"
    large = "(Bounds (Succ d) (Succ n))"
    forallDN = "forall {d :: Nat} {n :: Nat}."
    cutoffs = "Fin (Succ d) -> Fin (Succ n)"
    qCutoffs = "foreach (c :: Fin (Succ d)) (t :: Fin (Succ n)) -> finToNat c :~: finToNat t"

    equations sort = case lookup sort listElem of
        Just el -> [("[]", [], []), (":", ["x", "xs"], [(el, 0, "x"), (sort, 0, "xs")])]
        Nothing ->
            [ let names = ["x" ++ show i | i <- [0 .. length fields - 1]]
                  children = [(child, depth, v) | ((child, depth), v) <- zip fields names, not (isStatic child)]
               in (c, names, children)
            | (c, fields) <- ctorsOf sort
            ]

    varHelpers sort =
        let (ctor, bound, _, raw) = lookupErr ("varHelpers: " ++ sort) sort varSorts
            name = "replace" ++ sort
            tyName = lookupErr ("varHelpers ty: " ++ sort) sort baseNames
            target = scopedType sort small
            (hits, proofs)
                | sort `elem` ["Co", "RCo"] =
                    let unit = "(TAll (TTm (EMatch R.Unmatchable)) KType (TArr (TTm (EMatch R.Unmatchable)) (TVar FZ) (TVar FZ)))"
                        fallback = if sort == "Co" then "CoRefl " ++ unit else "RCoSub (CoRefl " ++ unit ++ ")"
                        nominal = if sort == "Co" then "k" else "RCoSub k"
                        repr_ = if sort == "Co" then fallback else "r"
                        rows = [("RANom k", nominal), ("RARep r", repr_), ("RAPhant _ _", fallback)]
                     in ( [name ++ " (Replacement _ (" ++ tag ++ ") _) Nothing = " ++ body | (tag, body) <- rows]
                        , ["forgetReplace" ++ sort ++ " (Replacement _ (" ++ tag ++ ") _) Nothing = Refl" | (tag, _) <- rows]
                        )
                | otherwise =
                    let pos = if sort == "Ty" then "a _ _" else "_ _ a"
                     in ( [name ++ " (Replacement " ++ pos ++ ") Nothing = a"]
                        , ["forgetReplace" ++ sort ++ " (Replacement _ _ _) Nothing = Refl"]
                        )
         in [ "-- | Replace a removed " ++ tyName ++ " variable, or keep its adjusted position."
            , name ++ " :: " ++ forallDN ++ " Replacement " ++ small ++ " -> Maybe (Fin " ++ bound ++ ") -> " ++ target
            ]
                ++ hits
                ++ [ name ++ " _ (Just i) = " ++ ctor ++ " i"
                   , ""
                   , "-- | The bounded replacement agrees with its raw variable equation."
                   , "forgetReplace" ++ sort ++ " :: " ++ forallDN ++ " foreach (s :: Replacement " ++ small ++ ") (p :: Maybe (Fin " ++ bound ++ ")) ->"
                   , "    forget" ++ sort ++ " (" ++ name ++ " s p) :~: R." ++ raw ++ " (forgetReplacement s) (forgetPosition p)"
                   ]
                ++ proofs
                ++ [ "forgetReplace" ++ sort ++ " _ (Just _) = Refl"
                   , ""
                   ]

    structural op sort proof =
        [doc, signature] ++ varEq ++ map ctorEq (equations sort) ++ [""]
      where
        isSubst = op == "subst"
        (srcScope, tgtScope) = if isSubst then (large, small) else (small, large)
        tag = capFirst op
        name = (if proof then "forget" ++ tag else op) ++ sort
        (doc, signature)
            | proof =
                let repl = if isSubst then " (s :: Replacement " ++ small ++ ")" else ""
                    extra = if isSubst then " s" else ""
                    rawExtra = if isSubst then " (forgetReplacement s)" else ""
                 in ( "-- | " ++ tag ++ " and then forget the bounds, or " ++ op ++ " the raw syntax."
                    , name
                        ++ " :: "
                        ++ forallDN
                        ++ " "
                        ++ qCutoffs
                        ++ " -> foreach"
                        ++ repl
                        ++ " (v :: "
                        ++ scopedType sort srcScope
                        ++ ") -> forget"
                        ++ sort
                        ++ " ("
                        ++ op
                        ++ sort
                        ++ " c t"
                        ++ extra
                        ++ " v) :~: "
                        ++ rawOp op sort
                        ++ " (finToNat t)"
                        ++ rawExtra
                        ++ " (forget"
                        ++ sort
                        ++ " v)"
                    )
            | otherwise =
                let repl = if isSubst then " -> Replacement " ++ small else ""
                 in ( "-- | " ++ tag ++ " a bounded " ++ sort ++ "."
                    , name
                        ++ " :: "
                        ++ forallDN
                        ++ " "
                        ++ cutoffs
                        ++ repl
                        ++ " -> "
                        ++ scopedType sort srcScope
                        ++ " -> "
                        ++ scopedType sort tgtScope
                    )
        varEq = case lookup sort varSorts of
            Nothing -> []
            Just (ctor, _, cut, _) ->
                let baseVars = if proof then "c t Refl" else if cut == "c" then "c _" else "_ t"
                    vars_ = if isSubst then baseVars ++ " s" else baseVars
                    rhs
                        | isSubst && proof = nestCases ["forgetThick " ++ cut ++ " x", "forgetReplace" ++ sort ++ " s (thickFin " ++ cut ++ " x)"] "Refl"
                        | isSubst = "replace" ++ sort ++ " s (thickFin " ++ cut ++ " x)"
                        | proof = nestCases ["finToNatShift " ++ cut ++ " x"] "Refl"
                        | otherwise = ctor ++ " (shiftFinAt " ++ cut ++ " x)"
                 in [name ++ " " ++ vars_ ++ " (" ++ ctor ++ " x) = " ++ rhs]
        ctorEq (ctor, args, children) =
            let calls =
                    [ ( var
                      , unwords $
                            [(if proof then "forget" ++ tag else op) ++ child]
                                ++ [deeper "FS" "c" depth, deeper "FS" "t" depth]
                                ++ ["Refl" | proof]
                                ++ [deeper "underBinder" "s" depth | isSubst]
                                ++ [var]
                      )
                    | (child, depth, var) <- children
                    ]
                bound = foldr (\(_, d, _) m -> max d m) 0 children
                (pats, rhs)
                    | proof =
                        let rw = ["forgetUnderBinder " ++ deeper "underBinder" "s" i | isSubst, i <- [0 .. bound - 1]]
                         in ( [if a `elem` map fst calls then a else "_" | a <- args]
                            , nestCases (map snd calls ++ rw) "Refl"
                            )
                    | otherwise =
                        let mapped = [case lookup a calls of Just cl -> "(" ++ cl ++ ")"; Nothing -> a | a <- args]
                         in (args, conApp ctor mapped)
                vars_ =
                    (if null children then ["_", "_"] else ["c", "t"])
                        ++ [if null children then "_" else "Refl" | proof]
                        ++ [if null children then "_" else "s" | isSubst]
             in unwords ([name] ++ vars_ ++ [conApp ctor pats, "=", rhs])

    reflectionLines =
        let scope = "(Bounds d n)"
            rawHead = forallDN ++ " foreach (j :: Nat) (i :: Nat) (ts :: List (Ty " ++ scope ++ ")) (ord :: List R.SlotTag)"
            rawEs = "(es :: List (Expr " ++ scope ++ "))"
            reflectEqs =
                [ let args = ["x" ++ show i | i <- [0 .. length fields - 1]]
                      node = conApp ctor args
                      rhs
                        | ctor == "ETy" = "x0"
                        | ctor == "ECon" = "reflectCon " ++ unwords args
                        | otherwise = "TTm " ++ node
                   in "reflect " ++ node ++ " = " ++ rhs
                | (ctor, fields) <- ctorsOf "E"
                ]
            forgetReflectEqs =
                [ let args = [if ctor == "ECon" then "x" ++ show i else "_" | i <- [0 .. length fields - 1]]
                      rhs = if ctor == "ECon" then "forgetReflectCon " ++ unwords args else "Refl"
                   in "forgetReflect " ++ conApp ctor args ++ " = " ++ rhs
                | (ctor, fields) <- ctorsOf "E"
                ]
         in [ "-- | The type denoted by an expression in the same telescope."
            , "reflect :: " ++ forallDN ++ " Expr " ++ scope ++ " -> Ty " ++ scope
            , "reflect (EVar i) = TVar i"
            ]
                ++ reflectEqs
                ++ [ ""
                   , "-- | Reflect each argument of an ordinary constructor."
                   , "reflects :: " ++ forallDN ++ " List (Expr " ++ scope ++ ") -> List (Ty " ++ scope ++ ")"
                   , "reflects [] = []"
                   , "reflects (e : es) = reflect e : reflects es"
                   , ""
                   , "-- | Reflect a constructor with ordinary fields."
                   , "reflectConFlag :: " ++ forallDN ++ " Bool -> Nat -> Nat -> List (Ty " ++ scope ++ ") -> List R.SlotTag -> List (Expr " ++ scope ++ ") -> Ty " ++ scope
                   , "reflectConFlag True d i ts _ es = TPro d i ts (reflects es)"
                   , "reflectConFlag False d i ts ord es = TTm (ECon d i ts ord [] [] es)"
                   , ""
                   , "-- | Use the raw slot-tag test to select the promoted constructor form."
                   , "reflectCon :: " ++ forallDN ++ " Nat -> Nat -> List (Ty " ++ scope ++ ") -> List R.SlotTag -> List (Ty " ++ scope ++ ") -> List (RArg " ++ scope ++ ") -> List (Expr " ++ scope ++ ") -> Ty " ++ scope
                   , "reflectCon d i ts ord [] [] es = reflectConFlag (R.allTagTmLen ord (forgetEs es)) d i ts ord es"
                   , "reflectCon d i ts ord (x : xs) kos es = TTm (ECon d i ts ord (x : xs) kos es)"
                   , "reflectCon d i ts ord [] (k : kos) es = TTm (ECon d i ts ord [] (k : kos) es)"
                   , ""
                   , "-- | Reflect before or after forgetting the bounds of a constructor."
                   , "forgetReflectFlag :: " ++ forallDN ++ " foreach (f :: Bool) (j :: Nat) (i :: Nat) (ts :: List (Ty " ++ scope ++ ")) (ord :: List R.SlotTag) " ++ rawEs ++ " -> forgetTy (reflectConFlag f j i ts ord es) :~: R.reflectConFlag f j i (forgetTys ts) ord (forgetEs es)"
                   , "forgetReflectFlag True _ _ _ _ es = case forgetReflects es of Refl -> Refl"
                   , "forgetReflectFlag False _ _ _ _ _ = Refl"
                   , ""
                   , "-- | Bounded constructor reflection projects to raw constructor reflection."
                   , "forgetReflectCon :: " ++ rawHead ++ " (xs :: List (Ty " ++ scope ++ ")) (kos :: List (RArg " ++ scope ++ ")) " ++ rawEs ++ " -> forgetTy (reflectCon j i ts ord xs kos es) :~: R.reflectCon j i (forgetTys ts) ord (forgetTys xs) (forgetRArgs kos) (forgetEs es)"
                   , "forgetReflectCon d i ts ord [] [] es = forgetReflectFlag (R.allTagTmLen ord (forgetEs es)) d i ts ord es"
                   , "forgetReflectCon _ _ _ _ (_ : _) _ _ = Refl"
                   , "forgetReflectCon _ _ _ _ [] (_ : _) _ = Refl"
                   , ""
                   , "-- | Reflecting an open expression commutes with erasing its bounds."
                   , "forgetReflect :: " ++ forallDN ++ " foreach (e :: Expr " ++ scope ++ ") -> forgetTy (reflect e) :~: R.reflect (forgetE e)"
                   , "forgetReflect (EVar _) = Refl"
                   ]
                ++ forgetReflectEqs
                ++ [ ""
                   , "-- | Bounded list reflection commutes with erasing bounds."
                   , "forgetReflects :: " ++ forallDN ++ " foreach " ++ rawEs ++ " -> forgetTys (reflects es) :~: R.reflects (forgetEs es)"
                   , "forgetReflects [] = Refl"
                   , "forgetReflects (e : es) = case forgetReflect e of Refl -> case forgetReflects es of Refl -> Refl"
                   , ""
                   , "-- | A coherent replacement uses the same expression at its type and term positions."
                   , "cohReplacement :: " ++ forallDN ++ " Co " ++ scope ++ " -> Expr " ++ scope ++ " -> Replacement " ++ scope
                   , "cohReplacement co e = Replacement (reflect e) (RANom co) e"
                   , ""
                   , "-- | A coherent replacement retains the role of the supplied evidence."
                   , "cohEvidence :: " ++ forallDN ++ " RArg " ++ scope ++ " -> Expr " ++ scope ++ " -> Replacement " ++ scope
                   , "cohEvidence w e = Replacement (reflect e) w e"
                   , ""
                   , "-- | Forgetting a coherent replacement preserves its evidence role."
                   , "forgetCohEvidence :: " ++ forallDN ++ " foreach (w :: RArg " ++ scope ++ ") (e :: Expr " ++ scope ++ ") -> forgetReplacement (cohEvidence w e) :~: R.cohEvidence (forgetRArg w) (forgetE e)"
                   , "forgetCohEvidence _ e = case forgetReflect e of Refl -> Refl"
                   , ""
                   , "-- | The bounded coherence constructor agrees with the raw constructor."
                   , "forgetCohReplacement :: " ++ forallDN ++ " foreach (co :: Co " ++ scope ++ ") (e :: Expr " ++ scope ++ ") -> forgetReplacement (cohReplacement co e) :~: R.cohRepl (forgetCo co) (forgetE e)"
                   , "forgetCohReplacement _ e = case forgetReflect e of Refl -> Refl"
                   , ""
                   ]

opsHeader :: String
opsHeader =
    unlines
        [ "{-# LANGUAGE DependentTypes #-}"
        , "{-# LANGUAGE NoListTuplePuns #-}"
        , "{-# OPTIONS_GHC -Werror=incomplete-patterns #-}"
        , ""
        , "-- | Bounded weakening and substitution, with their raw de Bruijn equations."
        , "-- Generated by scripts/gen-dep.hs indexed-operations."
        , "module DHCore.Dep.Indexed.Operations where"
        , ""
        , "import DHCore.Dep.Indexed"
        , "import qualified DHCore.Dep.Syntax as R"
        , "import Data.Fin.Dependent (Fin(..), finToNat(..))"
        , "import Data.List.Thinning.Dependent (ThickFinView(..), shiftFinAt(..), thickFin(..), finToNatShift, thickFinView, thickFinEq, thickFinShift, thickEq, thickShiftVar, thick(..))"
        , "import Data.Nat.Dependent (Nat(..))"
        , "import Data.Type.Equality ((:~:)(Refl))"
        , "import GHC.List (List)"
        , ""
        , "{- Note [Cutoffs of a bounded telescope]"
        , "~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~"
        , "The coercion prefix and the full context have different bounds. Each"
        , "cutoff fits its own bound. The projection laws identify the numerical"
        , "positions of both cutoffs. A local binder increments both positions."
        , "-}"
        , ""
        , "-- | The three replacements at a common target scope."
        , "data Replacement (s :: Scope) = Replacement (Ty s) (RArg s) (Expr s)"
        , ""
        , "-- | Forget all finite bounds in a simultaneous replacement."
        , "forgetReplacement :: forall {s :: Scope}. Replacement s -> R.Repl"
        , "forgetReplacement (Replacement a co e) = R.Repl (forgetTy a) (forgetRArg co) (forgetE e)"
        , ""
        , "-- | Move a replacement under a new local binder."
        , "underBinder :: forall {d :: Nat} {n :: Nat}. Replacement (Bounds d n) -> Replacement (Bounds (Succ d) (Succ n))"
        , "underBinder (Replacement a co e) = Replacement (shiftTy FZ FZ a) (shiftRArg FZ FZ co) (shiftE FZ FZ e)"
        , ""
        , "-- | Forget the optional remaining finite index."
        , "forgetPosition :: forall {n :: Nat}. Maybe (Fin n) -> Maybe Nat"
        , "forgetPosition Nothing = Nothing"
        , "forgetPosition (Just i) = Just (finToNat i)"
        , ""
        , "-- | Bounded thickening has the same result as its raw counterpart."
        , "forgetThick :: forall {n :: Nat}. foreach (cut :: Fin (Succ n)) (x :: Fin (Succ n)) ->"
        , "    forgetPosition (thickFin cut x) :~: thick (finToNat cut) (finToNat x)"
        , "forgetThick cut x = case thickFinView cut x of"
        , "    ThickEq -> case thickFinEq cut of Refl -> case thickEq (finToNat cut) of Refl -> Refl"
        , "    ThickNeq j Refl -> case thickFinShift cut j of Refl -> case finToNatShift cut j of Refl -> case thickShiftVar (finToNat cut) (finToNat j) of Refl -> Refl"
        , ""
        , "-- | Moving a replacement under a binder commutes with forgetting bounds."
        , "forgetUnderBinder :: forall {d :: Nat} {n :: Nat}. foreach (s :: Replacement (Bounds d n)) -> forgetReplacement (underBinder s) :~: R.shiftRepl Zero (forgetReplacement s)"
        , "forgetUnderBinder (Replacement a co e) = case forgetShiftTy FZ FZ Refl a of"
        , "    Refl -> case forgetShiftRArg FZ FZ Refl co of"
        , "        Refl -> case forgetShiftE FZ FZ Refl e of Refl -> Refl"
        ]

-- ---------------------------------------------------------------------------
-- DHCore.Dep.Indexed.Params
-- ---------------------------------------------------------------------------

-- | Render "DHCore.Dep.Indexed.Params".
renderIndexedParams :: String
renderIndexedParams =
    unlines $ [indexedParamsHeader] ++ concatMap emitSort allSorts
  where
    rawParamFn "Ty" = "substParamsD"
    rawParamFn "K" = "substParamsKindD"
    rawParamFn "Tys" = "substParamsListD"
    rawParamFn s = "substParams" ++ s ++ "D"

    emitSort sort =
        [ ""
        , "-- | Instantiate " ++ raw ++ " while preserving its raw parameter equation."
        , "instantiate" ++ sort ++ " :: forall {c :: Nat} {n :: Nat}. foreach (d :: Nat) -> Prefix d c -> foreach (ts :: List (Ty (Bounds c n))) (raw :: " ++ raw ++ ") -> Image" ++ sort ++ " (Bounds c n) (R." ++ rawParamFn sort ++ " d (R.tyArgs (forgetTys ts)) raw)"
        ]
            ++ varLines
            ++ concatMap ctorLines equations
      where
        raw = rawType sort
        varLines = case sort of
            "Ty" -> ["instantiateTy _ _ ts (R.TVar x) = parameter ts x"]
            "E" -> ["instantiateE _ _ ts (R.EVar x) = case parameter ts x of ImageTy (Is t) Refl -> case forgetUnreflect t of Refl -> ImageE (Is (unreflect t)) Refl"]
            "Co" ->
                [ "instantiateCo _ p ts (R.CoVar x) = case atDepth p x of"
                , "    Within (Is i) Refl Refl -> ImageCo (Is (CoVar i)) Refl"
                , "    Outside Refl -> case argCoTyArgs (forgetTys ts) x of Refl -> case unitAt of UnitAt t Refl -> ImageCo (Is (CoRefl t)) Refl"
                ]
            "RCo" ->
                [ "instantiateRCo _ p ts (R.RCoVar x) = case atDepth p x of"
                , "    Within (Is i) Refl Refl -> ImageRCo (Is (RCoVar i)) Refl"
                , "    Outside Refl -> case argCoTyArgs (forgetTys ts) x of Refl -> case unitAt of UnitAt t Refl -> ImageRCo (Is (RCoSub (CoRefl t))) Refl"
                ]
            _ -> []
        equations = case lookup sort listElem of
            Just el -> [("[]", []), (":", [(el, 0), (sort, 0)])]
            Nothing -> ctorsOf sort
        ctorLines (con, fields) =
            let indexed = zip [0 :: Int ..] fields
                xs = ["x" ++ show i | (i, _) <- indexed]
                ys = [if isStatic f then "x" ++ show i else "y" ++ show i | (i, (f, _)) <- indexed]
                depth = foldr (\(f, k) m -> if isStatic f then m else max k m) 0 fields
                deps = iterate (\s -> "(Succ " ++ s ++ ")") "d"
                pfxs = iterate (\s -> "(Under " ++ s ++ ")") "p"
                envs = iterate (\s -> "(TVar FZ : O.shiftTys FZ FZ " ++ s ++ ")") "ts"
                envCalls =
                    concat
                        [ [("O.forgetShiftTys FZ FZ Refl " ++ (envs !! (k - 1)), "Refl"), ("shiftTyArgs Zero (forgetTys " ++ (envs !! (k - 1)) ++ ")", "Refl")]
                        | k <- [1 .. depth]
                        ]
                fieldCalls =
                    [ ("instantiate" ++ f ++ " " ++ (deps !! k) ++ " " ++ (pfxs !! k) ++ " " ++ (envs !! k) ++ " x" ++ show i, "Image" ++ f ++ " (Is y" ++ show i ++ ") Refl")
                    | (i, (f, k)) <- indexed
                    , not (isStatic f)
                    ]
                calls = envCalls ++ fieldCalls
                pat = conApp (if sort `elem` map fst listElem then con else "R." ++ con) xs
                params = if null calls then "_ _ _" else "d p ts"
                bodyLines =
                    concat
                        [ let pad = replicate (4 + 8 * idx) ' '
                           in [pad ++ "case " ++ expr ++ " of", pad ++ "    " ++ cPat ++ " ->"]
                        | (idx, (expr, cPat)) <- zip [0 :: Int ..] calls
                        ]
                finalPad = replicate (4 + 8 * length calls) ' '
             in ("instantiate" ++ sort ++ " " ++ params ++ " " ++ pat ++ " =")
                    : bodyLines
                    ++ [finalPad ++ "Image" ++ sort ++ " (Is " ++ conApp con ys ++ ") Refl"]

indexedParamsHeader :: String
indexedParamsHeader =
    unlines
        [ "{-# LANGUAGE DependentTypes #-}"
        , "{-# LANGUAGE NoListTuplePuns #-}"
        , "{-# OPTIONS_GHC -Werror=incomplete-patterns #-}"
        , ""
        , "{- | Instantiate raw declaration parameters in a finite target scope."
        , "Generated by scripts/gen-dep.hs indexed-params."
        , "-}"
        , "module DHCore.Dep.Indexed.Params where"
        , ""
        , "import DHCore.Dep.Indexed"
        , "import qualified DHCore.Dep.Indexed.Operations as O"
        , "import DHCore.Dep.Indexed.Reflect (UnitAt (..), unitAt, unreflect, forgetUnreflect)"
        , "import DHCore.Dep.Params (argCoTyArgs (..), shiftTyArgs (..))"
        , "import DHCore.Dep.Sig (Is (..))"
        , "import qualified DHCore.Dep.Syntax as R"
        , "import Data.Fin.Dependent (Fin (..), finToNat (..))"
        , "import Data.Nat.Dependent (Nat (..))"
        , "import Data.Type.Equality ((:~:) (Refl))"
        , "import GHC.List (List)"
        , ""
        , "{- Note [Instantiating a declaration in a finite scope]"
        , "~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~"
        , "Type and expression variables select from the argument list. An index"
        , "past its end selects the closed default used by the raw operation."
        , "A coercion variable can refer only to a binder inside the declaration:"
        , "the argument list has only type entries, so an outside coercion"
        , "variable reads the closed default."
        , "Each binder extends the target telescope and the local prefix together."
        , "The image includes the equation with the raw result. In particular,"
        , "looking up an arbitrary raw declaration cannot introduce a free variable."
        , "-}"
        , ""
        , "-- | The local binders that have been entered since the declaration root."
        , "data Prefix d c where"
        , "    Root :: Prefix Zero c"
        , "    Under :: Prefix d c -> Prefix (Succ d) (Succ c)"
        , ""
        , "-- | Locate a local coercion variable, or establish that it is outside."
        , "data AtDepth d c x where"
        , "    Within :: Is (i :: Fin c) -> finToNat i :~: x -> R.ltNat x d :~: True -> AtDepth d c x"
        , "    Outside :: R.ltNat x d :~: False -> AtDepth d c x"
        , ""
        , "atDepth :: forall {d :: Nat} {c :: Nat}. Prefix d c -> foreach (x :: Nat) -> AtDepth d c x"
        , "atDepth Root _ = Outside Refl"
        , "atDepth (Under _) Zero = Within (Is FZ) Refl Refl"
        , "atDepth (Under p) (Succ x) = case atDepth p x of"
        , "    Within (Is i) Refl Refl -> Within (Is (FS i)) Refl Refl"
        , "    Outside Refl -> Outside Refl"
        , ""
        , "-- | A parameter lookup returns an existing finite argument or the closed default."
        , "parameter :: forall {c :: Nat} {n :: Nat}. foreach (ts :: List (Ty (Bounds c n))) (x :: Nat) -> ImageTy (Bounds c n) (R.argTy (R.argAt (R.tyArgs (forgetTys ts)) x))"
        , "parameter [] _ = case unitAt of UnitAt t Refl -> ImageTy (Is t) Refl"
        , "parameter (t : _) Zero = ImageTy (Is t) Refl"
        , "parameter (_ : ts) (Succ x) = parameter ts x"
        , "-- | Reverse the telescope arguments while keeping their raw equation."
        , "reverseArguments :: forall {c :: Nat} {n :: Nat}. foreach (ts :: List (Ty (Bounds c n))) -> ImageTys (Bounds c n) (R.revTys (forgetTys ts))"
        , "reverseArguments ts = reverseInto ts []"
        , ""
        , "reverseInto :: forall {c :: Nat} {n :: Nat}. foreach (ts :: List (Ty (Bounds c n))) (acc :: List (Ty (Bounds c n))) -> ImageTys (Bounds c n) (R.revAppendTys (forgetTys ts) (forgetTys acc))"
        , "reverseInto [] acc = ImageTys (Is acc) Refl"
        , "reverseInto (t : ts) acc = reverseInto ts (t : acc)"
        , ""
        ]

-- ---------------------------------------------------------------------------
-- DHCore.Dep.Scoped
-- ---------------------------------------------------------------------------

-- | Render "DHCore.Dep.Scoped".
renderScoped :: String
renderScoped =
    replaceAll "{exports}" (intercalate "\n" ["    " ++ e ++ "," | e <- exports]) scopedHeader
        ++ "\n"
        ++ intercalate "\n" (concatMap scopedSort scopedSorts)
        ++ "\n"
  where
    scopedSorts = ["K", "Ty", "Tys", "Co", "Cos", "RCo", "RArg", "RArgs", "E", "Es"]
    exports = "indexTypeScope" : concat [["Scoped" ++ s, "checkScoped" ++ s, "scoped" ++ s ++ "Size"] | s <- scopedSorts]
    rawTypeOf s = case lookup s listElem of
        Just el -> "List " ++ lookupErr ("Indexed.rawTypeOf: " ++ el) el baseNames
        Nothing -> lookupErr ("Indexed.rawTypeOf: " ++ s) s baseNames
    scopedSort sort =
        typeDecl
            ++ [ "-- | Check the scope of a raw " ++ raw ++ "."
               , "checkScoped" ++ sort ++ " :: foreach (d :: Nat) (n :: Nat) (t :: " ++ raw ++ ") -> Maybe (Scoped" ++ sort ++ " d n t)"
               , "checkScoped" ++ sort ++ " = I.elaborate" ++ sort
               , ""
               , "-- | Force the checked " ++ raw ++ " and its equality proof."
               , "scoped" ++ sort ++ "Size :: Scoped" ++ sort ++ " d n t -> Int"
               , "scoped" ++ sort ++ "Size (I.Image" ++ sort ++ " (Is t) Refl) = size" ++ sort ++ " t"
               , ""
               , "size" ++ sort ++ " :: " ++ indexed ++ " -> Int"
               ]
            ++ sizeBody
            ++ [""]
      where
        raw = rawTypeOf sort
        indexed = case lookup sort listElem of
            Just el -> "List (I." ++ rawTypeOf el ++ " s)"
            Nothing -> "I." ++ raw ++ " s"
        typeDecl
            | sort `elem` ["K", "Ty"] = []
            | otherwise =
                [ "-- | A scoped " ++ raw ++ " together with its raw projection."
                , "type Scoped" ++ sort ++ " :: Nat -> Nat -> " ++ raw ++ " -> Type"
                , "type Scoped" ++ sort ++ " d n = I.Image" ++ sort ++ " (I.Bounds d n)"
                , ""
                ]
        sizeBody = case lookup sort listElem of
            Just el ->
                [ "size" ++ sort ++ " [] = 1"
                , "size" ++ sort ++ " (x : xs) = 1 + size" ++ el ++ " x + size" ++ sort ++ " xs"
                ]
            Nothing ->
                [ "size" ++ sort ++ " (I." ++ v ++ " i) = 1 + positionSize i"
                | Just (v, _, _, _) <- [lookup sort varSorts]
                ]
                    ++ [ let indexedFields = zip [0 :: Int ..] fields
                             args = [if isStatic fs then "_" else "x" ++ show k | (k, (fs, _)) <- indexedFields]
                             terms = ["size" ++ fs ++ " x" ++ show k | (k, (fs, _)) <- indexedFields, not (isStatic fs)]
                             pat = conApp ("I." ++ ctor) args
                          in "size" ++ sort ++ " " ++ pat ++ " = " ++ intercalate " + " ("1" : terms)
                       | (ctor, fields) <- ctorsOf sort
                       ]

scopedHeader :: String
scopedHeader =
    unlines
        [ "{-# LANGUAGE DependentTypes #-}"
        , "{-# LANGUAGE NoListTuplePuns #-}"
        , "{-# OPTIONS_GHC -Werror=incomplete-patterns #-}"
        , ""
        , "-- | Declaration scope evidence and its forcing functions."
        , "-- See Note [Bounds of declaration syntax] in DHCore.Dep.Indexed."
        , "module DHCore.Dep.Scoped ("
        , "{exports}"
        , ") where"
        , ""
        , "import DHCore.Dep.Indexed (ScopedK, ScopedTy, indexTypeScope)"
        , "import qualified DHCore.Dep.Indexed as I"
        , "import DHCore.Dep.Sig (Is(..))"
        , "import DHCore.Dep.Syntax"
        , "import Data.Fin.Dependent (Fin(..))"
        , "import Data.Kind (Type)"
        , "import Data.Nat.Dependent (Nat (..))"
        , "import Data.Type.Equality ((:~:)(Refl))"
        , "import GHC.List (List)"
        , ""
        , "-- | Force a finite variable up to its outermost binder."
        , "positionSize :: Fin n -> Int"
        , "positionSize FZ = 1"
        , "positionSize (FS i) = 1 + positionSize i"
        , ""
        ]
