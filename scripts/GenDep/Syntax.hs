{- | Shared constructor table, binder-lifting environment, and rendering
helpers for the structural proof generators of "DHCore.Dep".

Each constructor field names its sort and the number of binders in scope.
Static fields contain no de Bruijn variables.
-}
module GenDep.Syntax (
    Field,
    Ctor,
    staticFields,
    isStatic,
    ctors,
    ctorsOf,
    lookupErr,
    underBinders,
    fmt,
    replaceAll,
    replaceWords,
    replaceIndentedPlaceholder,
    indentRest,
    conApp,
    appParen,
    nestRefl,
    nestCases,
    deeper,
    maxDepth,
) where

import Data.Char (isAlpha, isAlphaNum)
import Data.List (intercalate, isPrefixOf)
import Data.Maybe (fromMaybe)

-- | One constructor field: its sort name and binder depth.
type Field = (String, Int)

-- | One syntax constructor: its name and ordered fields.
type Ctor = (String, [Field])

-- | Field sorts that carry no de Bruijn variables.
staticFields :: [String]
staticFields =
    [ "RetVis"
    , "N"
    , "Tags"
    , "ExistsFlag"
    , "MatchFlag"
    , "UnliftedRep"
    , "PrimTy"
    , "PrimLit"
    , "PrimKeys"
    ]

-- | Check whether a field sort carries no de Bruijn variables.
isStatic :: String -> Bool
isStatic = (`elem` staticFields)

-- | Structural constructor table mirroring "DHCore.Dep.Syntax".
ctors :: [(String, [Ctor])]
ctors =
    [
        ( "K"
        ,
            [ ("KType", [])
            , ("KUnboxed", [("UnliftedRep", 0)])
            , ("KTy", [("Ty", 0)])
            , ("KFun", [("Ty", 0), ("K", 0), ("K", 1)])
            ]
        )
    ,
        ( "Ty"
        ,
            [ ("TMatchability", [])
            , ("THidden", [("E", 0)])
            , ("TArr", [("Ty", 0), ("Ty", 0), ("Ty", 0)])
            , ("TAll", [("Ty", 0), ("K", 0), ("Ty", 1)])
            , ("TExists", [("ExistsFlag", 0), ("K", 0), ("Ty", 1)])
            , ("TPi", [("RetVis", 0), ("Ty", 0), ("Ty", 1)])
            , ("TCoArr", [("Ty", 0), ("Ty", 0), ("Ty", 1)])
            , ("TCoArrR", [("Ty", 0), ("Ty", 0), ("Ty", 1)])
            , ("TCon", [("N", 0)])
            , ("TFam", [("N", 0), ("Tys", 0)])
            , ("TPrim", [("PrimTy", 0)])
            , ("TApp", [("Ty", 0), ("Ty", 0)])
            , ("TCast", [("Ty", 0), ("RCo", 0)])
            , ("TCo", [("Co", 0)])
            , ("TPro", [("N", 0), ("N", 0), ("Tys", 0), ("Tys", 0)])
            , ("TTm", [("E", 0)])
            ]
        )
    ,
        ( "Co"
        ,
            [ ("CoRefl", [("Ty", 0)])
            , ("CoSym", [("Co", 0)])
            , ("CoTrans", [("Co", 0), ("Co", 0)])
            , ("CoCon", [("N", 0), ("Cos", 0)])
            , ("CoFamily", [("N", 0), ("N", 0), ("Tys", 0), ("Tys", 0)])
            , ("CoFamilyCong", [("N", 0), ("Cos", 0)])
            , ("CoApp", [("Co", 0), ("Co", 0)])
            , ("CoAppL", [("Co", 0)])
            , ("CoAppR", [("Co", 0)])
            , ("CoPro", [("N", 0), ("N", 0), ("Tys", 0), ("Cos", 0)])
            , ("CoStep", [("E", 0), ("E", 0)])
            , ("CoNth", [("N", 0), ("Co", 0)])
            , ("CoField", [("N", 0), ("N", 0), ("Tys", 0), ("RArgs", 0), ("Es", 0), ("Co", 0)])
            , ("CoCall", [("E", 0), ("Cos", 0)])
            , ("CoCase", [("Co", 0), ("Co", 0), ("Cos", 0)])
            , ("CoCaseR", [("Co", 0), ("Co", 0), ("Co", 0), ("Co", 0), ("Co", 0), ("Cos", 0)])
            , ("CoFieldR", [("N", 0), ("N", 0), ("Tys", 0), ("RArgs", 0), ("Es", 0), ("RCo", 0)])
            , ("CoCoArrL", [("RCo", 0)])
            , ("CoCoArrR", [("RCo", 0)])
            , ("CoAllDom", [("RCo", 0)])
            , ("CoArr", [("Ty", 0), ("Co", 0), ("Co", 0)])
            , ("CoAllIndexDom", [("Ty", 0), ("Ty", 0), ("Co", 0), ("Ty", 0)])
            , ("CoAllFunFlag", [("Ty", 0), ("Co", 0), ("K", 0), ("K", 1), ("Ty", 0)])
            , ("CoAllFunBody", [("Ty", 0), ("Co", 0), ("K", 0), ("K", 1), ("Ty", 1)])
            , ("CoAll", [("Ty", 0), ("K", 0), ("Co", 1)])
            , ("CoExists", [("ExistsFlag", 0), ("Co", 0)])
            , ("CoPi", [("RetVis", 0), ("RetVis", 0), ("Ty", 0), ("Co", 1)])
            , ("CoPiD", [("RetVis", 0), ("RetVis", 0), ("Co", 0), ("Co", 1)])
            , ("CoPiDom", [("Co", 0)])
            , ("CoDom", [("Co", 0)])
            , ("CoCod", [("Co", 0)])
            , ("CoInst", [("Co", 0), ("Co", 0)])
            , ("CoInstR", [("Co", 0), ("Co", 0)])
            , ("CoCoInst", [("Co", 0), ("Co", 0), ("Co", 0)])
            , ("CoGRefl", [("Ty", 0), ("Co", 0)])
            , ("CoGReflFun", [("Ty", 0), ("RCo", 0)])
            ]
        )
    ,
        ( "RCo"
        ,
            [ ("RCoRefl", [("Ty", 0)])
            , ("RCoReplay", [("Ty", 0), ("Ty", 0), ("E", 0), ("E", 0)])
            , ("RCoPackPush", [("Ty", 0), ("Ty", 0), ("E", 0), ("RCo", 0)])
            , ("RCoSym", [("RCo", 0)])
            , ("RCoTrans", [("RCo", 0), ("RCo", 0)])
            , ("RCoSub", [("Co", 0)])
            , ("RCoNew", [("N", 0), ("Tys", 0)])
            , ("RCoArr", [("Ty", 0), ("RCo", 0), ("RCo", 0)])
            , ("RCoAll", [("Ty", 0), ("K", 0), ("RCo", 1)])
            , ("RCoExists", [("ExistsFlag", 0), ("RCo", 0)])
            , ("RCoPi", [("RetVis", 0), ("RetVis", 0), ("Ty", 0), ("RCo", 1)])
            , ("RCoPiD", [("RetVis", 0), ("RetVis", 0), ("Co", 0), ("RCo", 1)])
            , ("RCoCon", [("N", 0), ("RArgs", 0)])
            , ("RCoApp", [("RCo", 0), ("Co", 0)])
            , ("RCoDom", [("RCo", 0)])
            , ("RCoCod", [("RCo", 0)])
            , ("RCoInst", [("RCo", 0), ("Ty", 0)])
            , ("RCoInstK", [("RCo", 0), ("Ty", 0)])
            , ("RCoInstArr", [("RCo", 0), ("Ty", 0)])
            , ("RCoFunDom", [("RCo", 0)])
            , ("RCoFunInst", [("RCo", 0), ("E", 0)])
            , ("RCoPiDom", [("RCo", 0)])
            , ("RCoInstR", [("RCo", 0), ("E", 0)])
            , ("RCoCoInst", [("RCo", 0), ("Co", 0)])
            , ("RCoRCoArrL", [("RCo", 0)])
            , ("RCoRCoArrR", [("RCo", 0)])
            , ("RCoRCoInst", [("RCo", 0), ("RCo", 0)])
            , ("RCoField", [("N", 0), ("N", 0), ("Tys", 0), ("RArgs", 0), ("Es", 0), ("RCo", 0)])
            ]
        )
    ,
        ( "RArg"
        ,
            [ ("RANom", [("Co", 0)])
            , ("RARep", [("RCo", 0)])
            , ("RAPhant", [("Ty", 0), ("Ty", 0)])
            ]
        )
    ,
        ( "E"
        ,
            [ ("EMatch", [("MatchFlag", 0)])
            , ("ELam", [("Ty", 0), ("E", 1)])
            , ("ELamR", [("RetVis", 0), ("Ty", 0), ("E", 1)])
            , ("EApp", [("E", 0), ("E", 0)])
            , ("ETLam", [("K", 0), ("E", 1)])
            , ("ETApp", [("E", 0), ("Ty", 0)])
            , ("ECoLam", [("Ty", 0), ("Ty", 0), ("E", 1)])
            , ("ECoLamR", [("Ty", 0), ("Ty", 0), ("E", 1)])
            , ("EPack", [("Ty", 0), ("Ty", 0), ("E", 0)])
            , ("EUnpack", [("Ty", 0), ("E", 0), ("Ty", 0), ("E", 2)])
            , ("EObservedCase", [("Ty", 0), ("E", 0), ("E", 0), ("Ty", 0), ("Es", 2)])
            , ("EObservedField", [("Ty", 0), ("E", 0), ("E", 0)])
            , ("EPrivateField", [("Ty", 0), ("E", 0), ("E", 0)])
            , ("EUnpackNested", [("Ty", 0), ("E", 0), ("Ty", 0), ("Es", 2)])
            , ("EUnpackCase", [("Ty", 0), ("E", 0), ("Ty", 0), ("Es", 1)])
            , ("EUnpackPack", [("Ty", 0), ("Ty", 0), ("E", 0), ("E", 2)])
            , ("ECoApp", [("E", 0), ("Co", 0)])
            , ("ECoAppR", [("E", 0), ("RCo", 0)])
            , ("ECast", [("E", 0), ("Co", 0)])
            , ("ECastR", [("E", 0), ("RCo", 0)])
            , ("ECon", [("N", 0), ("N", 0), ("Tys", 0), ("Tags", 0), ("Tys", 0), ("RArgs", 0), ("Es", 0)])
            , ("ECaseLit", [("E", 0), ("Ty", 0), ("PrimKeys", 0), ("Es", 1), ("E", 1)])
            , ("ECase", [("E", 0), ("Ty", 0), ("Es", 0)])
            , ("ECaseMatch", [("E", 0), ("Ty", 0), ("E", 0), ("E", 0)])
            , ("ECaseR", [("Ty", 0), ("E", 0), ("Co", 0), ("Ty", 0), ("Es", 0)])
            , ("ELet", [("Ty", 0), ("E", 0), ("E", 1)])
            , ("EFix", [("Ty", 0), ("E", 1)])
            , ("ELit", [("PrimLit", 0)])
            , ("ETy", [("Ty", 0)])
            , ("EAbsurd", [("Ty", 0), ("Co", 0)])
            ]
        )
    ]

-- | Look up the constructors of a non-list sort.
ctorsOf :: String -> [Ctor]
ctorsOf s = lookupErr ("ctorsOf: " ++ s) s ctors

-- | Strict lookup in an association list with a clear error message.
lookupErr :: (Eq a) => String -> a -> [(a, b)] -> b
lookupErr msg k xs = fromMaybe (error msg) (lookup k xs)

-- | Render proof arguments under @depth@ binders of one syntax field.
underBinders :: Int -> [(String, String)]
underBinders depth = iterate step base !! depth
  where
    base =
        [ (v, v)
        | v <-
            [ "c"
            , "d"
            , "i"
            , "j"
            , "x"
            , "n"
            , "lt"
            , "le"
            , "fr"
            , "s"
            , "t"
            , "k0"
            , "e0"
            , "ur"
            , "ts"
            , "us"
            , "u"
            , "ins"
            , "si"
            , "te"
            ]
        ]
            ++ [("sp", "s'"), ("ts2", "ts'")]
    -- Parameter substitutions extend their environment with the bound variable.
    -- Their insertion proof shifts at d + c, with c fixed as d increases.
    liftTemplates =
        [(v, "(Succ {" ++ v ++ "})") | v <- ["c", "d", "i", "j", "x", "n"]]
            ++ [ ("lt", "(LESucc {lt})")
               , ("le", "(LESucc {le})")
               , ("fr", "(freshShiftRepl {fr})")
               ]
            ++ [(v, "(shiftRepl Zero {" ++ v ++ "})") | v <- ["s", "sp", "t"]]
            ++ [ ("k0", "(shiftRArg Zero {k0})")
               , ("e0", "(shiftE Zero {e0})")
               , ("ur", "(shiftUR Zero {e0} {ur})")
               , ("u", "(shiftArg Zero {u})")
               ]
            ++ [(v, "(ArgTy (TVar Zero) : shiftArgs Zero {" ++ v ++ "})") | v <- ["ts", "ts2", "us"]]
            ++ [ ("ins", "(InsLS (insertListShift (addNat {d} c) {u} {ts} {ts2} {ins}))")
               , ("si", "(SIS (IsList {ts}) (IsList {ts2}) {si})")
               , ("te", "(typeEntryShift {ts} {d} {te})")
               ]
    step env = [(name, fmt env tmpl) | (name, tmpl) <- liftTemplates]

-- | Substitute @{key}@ placeholders from an environment.
fmt :: [(String, String)] -> String -> String
fmt _ [] = []
fmt env ('{' : rest) = case break (== '}') rest of
    (key, '}' : after) -> lookupErr ("fmt: missing key " ++ key) key env ++ fmt env after
    _ -> '{' : fmt env rest
fmt env (c : cs) = c : fmt env cs

-- | Replace every non-overlapping occurrence of @needle@ with @repl@.
replaceAll :: String -> String -> String -> String
replaceAll [] _ str = str
replaceAll needle repl str = go str
  where
    n = length needle
    go [] = []
    go s@(c : cs)
        | needle `isPrefixOf` s = repl ++ go (drop n s)
        | otherwise = c : go cs

-- | Replace whole alphanumeric words starting with an ASCII letter.
replaceWords :: [(String, String)] -> String -> String
replaceWords table = go
  where
    go [] = []
    go (c : cs)
        | isAlpha c =
            let (wordRest, rest) = span isAlphaNum cs
                word = c : wordRest
             in fromMaybe word (lookup word table) ++ go rest
        | otherwise = c : go cs

-- | Replace a line consisting of leading spaces followed by @marker@, preserving indentation.
replaceIndentedPlaceholder :: String -> String -> String -> String
replaceIndentedPlaceholder marker block = unlines . concatMap expand . lines
  where
    blockLines = lines block
    expand line = case span (== ' ') line of
        (pad, rest)
            | rest == marker -> map (pad ++) blockLines
        _ -> [line]

-- | Indent every line after the first line with @pad@.
indentRest :: String -> String -> String
indentRest pad s = case lines s of
    [] -> ""
    (first : rest) -> intercalate "\n" (first : map (pad ++) rest)

-- | Format a constructor pattern or application.
conApp :: String -> [String] -> String
conApp "[]" _ = "[]"
conApp ":" [a, b] = "(" ++ a ++ " : " ++ b ++ ")"
conApp ctor [] = ctor
conApp ctor args = "(" ++ unwords (ctor : args) ++ ")"

-- | Parenthesize an expression if it contains spaces.
appParen :: String -> String
appParen s
    | ' ' `elem` s = "(" ++ s ++ ")"
    | otherwise = s

-- | Build a nested @case ... of Refl -> ...@ proof chain ending in @Refl@.
nestRefl :: [String] -> String
nestRefl [] = "Refl"
nestRefl calls =
    intercalate "\n" $
        zipWith step [0 ..] calls ++ [replicate (4 * length calls) ' ' ++ "Refl -> Refl"]
  where
    step 0 cl = "case " ++ cl ++ " of"
    step k cl = replicate (4 * k) ' ' ++ "Refl -> case " ++ cl ++ " of"

-- | Build a nested @case ... of Refl -> ...@ proof chain ending in @finalExpr@.
nestCases :: [String] -> String -> String
nestCases calls finalExpr = foldr wrap finalExpr calls
  where
    wrap cl body = "case " ++ cl ++ " of\n    Refl -> " ++ indentRest "    " body

-- | Wrap an argument @depth@ times with a unary prefix operation.
deeper :: String -> String -> Int -> String
deeper op arg depth = iterate (\s -> "(" ++ op ++ " " ++ s ++ ")") arg !! depth

-- | Maximum binder depth among the fields of a constructor.
maxDepth :: [Field] -> Int
maxDepth fields = foldr (max . snd) 0 fields
