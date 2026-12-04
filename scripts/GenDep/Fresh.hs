{- | Generate "DHCore.Dep.Fresh", "DHCore.Dep.Eq", and "DHCore.Dep.Scoped"
from the shared structural constructor table.
-}
module GenDep.Fresh (
    renderFresh,
    renderEq,
    renderScoped,
) where

import Data.List (intercalate)
import GenDep.Syntax

data SortInfo = SortInfo
    { sortShift :: String
    , sortSubst :: String
    , sortVarCtor :: Maybe String
    , sortListElem :: Maybe String
    , sortType :: String
    , sortPfx :: String
    }

allSorts :: [String]
allSorts = ["K", "Ty", "Tys", "Co", "Cos", "RCo", "RArg", "RArgs", "E", "Es"]

sortInfo :: String -> SortInfo
sortInfo s = lookupErr ("Fresh.sortInfo: " ++ s) s table
  where
    table =
        [ ("K", SortInfo "shiftKind" "substKind" Nothing Nothing "Kind" "FK")
        , ("Ty", SortInfo "shiftTy" "substTy" (Just "TVar") Nothing "Ty" "FTy")
        , ("Tys", SortInfo "shiftTys" "substTys" Nothing (Just "Ty") "List Ty" "")
        , ("Co", SortInfo "shiftCo" "substCo" (Just "CoVar") Nothing "Co" "FCo")
        , ("Cos", SortInfo "shiftCos" "substCos" Nothing (Just "Co") "List Co" "")
        , ("RCo", SortInfo "shiftRCo" "substRCo" (Just "RCoVar") Nothing "RCo" "FRCo")
        , ("RArg", SortInfo "shiftRArg" "substRArg" Nothing Nothing "RArg" "FRArg")
        , ("RArgs", SortInfo "shiftRArgs" "substRArgs" Nothing (Just "RArg") "List RArg" "")
        , ("E", SortInfo "shiftE" "substE" (Just "EVar") Nothing "Expr" "FE")
        , ("Es", SortInfo "shiftEs" "substEs" Nothing (Just "E") "List Expr" "")
        ]

data FreshRow = FreshRow
    { rowCtor :: String
    , rowArgs :: [String]
    , rowChildren :: [(String, Int, String)]
    , rowProof :: String
    }

freshnessRows :: String -> [FreshRow]
freshnessRows sort = case sortListElem (sortInfo sort) of
    Just el ->
        [ FreshRow "[]" [] [] (sort ++ "Nil")
        , FreshRow ":" ["a", "as"] [(el, 0, "a"), (sort, 0, "as")] (sort ++ "Cons")
        ]
    Nothing ->
        let pfx = sortPfx (sortInfo sort)
         in [ let indexed = zip [0 :: Int ..] fields
                  args = [if isStatic fs then "_" else "a" ++ show i | (i, (fs, _)) <- indexed]
                  children = [(fs, b, "a" ++ show i) | (i, (fs, b)) <- indexed, not (isStatic fs)]
               in FreshRow ctor args children (pfx ++ ctor)
            | (ctor, fields) <- ctorsOf sort
            ]

-- ---------------------------------------------------------------------------
-- DHCore.Dep.Fresh
-- ---------------------------------------------------------------------------

-- | Render "DHCore.Dep.Fresh".
renderFresh :: String
renderFresh =
    freshHeader
        ++ intercalate
            "\n"
            ( concatMap judgmentDecl allSorts
                ++ adjacentShiftBlock
                ++ concatMap freshShiftBlock allSorts
                ++ concatMap freshIndepBlock allSorts
                ++ concatMap freshShiftedBlock allSorts
                ++ concatMap freshSubstBlock allSorts
                ++ decisionPrelude
                ++ concatMap freshFlagBlock allSorts
                ++ concatMap freshDecisionBlock allSorts
                ++ concatMap unsubstFreshBlock allSorts
            )
        ++ "\n"
  where
    judgmentDecl sort =
        [ "-- | " ++ doc
        , "type " ++ jName ++ " :: Nat -> " ++ sortType info ++ " -> Type"
        , "data " ++ jName ++ " x t where"
        ]
            ++ body
            ++ [""]
      where
        info = sortInfo sort
        jName = "Fresh" ++ sort
        doc =
            if sort == "Ty"
                then "@Fresh" ++ sort ++ " x t@: the variable @x@ does not occur free in @t@."
                else "See 'FreshTy'."
        body = case sortListElem info of
            Just el ->
                [ "    " ++ sort ++ "Nil :: " ++ jName ++ " x []"
                , "    " ++ sort ++ "Cons :: Fresh" ++ el ++ " x a -> " ++ jName ++ " x as -> " ++ jName ++ " x (a : as)"
                ]
            Nothing ->
                let pfx = sortPfx info
                 in [ "    " ++ pfx ++ "Var :: Neq x y -> " ++ jName ++ " x (" ++ v ++ " y)"
                    | Just v <- [sortVarCtor info]
                    ]
                        ++ [ let indexed = zip [0 :: Int ..] fields
                                 args = ["a" ++ show k | (k, _) <- indexed]
                                 prem =
                                    [ "Fresh" ++ fs ++ " " ++ lookupErr "x" "x" (underBinders b) ++ " a" ++ show k
                                    | (k, (fs, b)) <- indexed
                                    , not (isStatic fs)
                                    ]
                                 pat = conApp ctor args
                              in "    " ++ pfx ++ ctor ++ " :: " ++ intercalate " -> " (prem ++ [jName ++ " x " ++ pat])
                           | (ctor, fields) <- ctorsOf sort
                           ]

    adjacentShiftBlock =
        [ "-- | Two adjacent cutoffs act alike on every other variable."
        , "adjacentShiftVar :: Neq c y -> shiftVar (Succ c) y :~: shiftVar c y"
        , "adjacentShiftVar (NeqLt (LESucc LEZero)) = Refl"
        , "adjacentShiftVar (NeqLt (LESucc (LESucc p))) = case adjacentShiftVar (NeqLt (LESucc p)) of Refl -> Refl"
        , "adjacentShiftVar (NeqGt (LESucc LEZero)) = Refl"
        , "adjacentShiftVar (NeqGt (LESucc (LESucc p))) = case adjacentShiftVar (NeqGt (LESucc p)) of Refl -> Refl"
        , ""
        ]
            ++ concatMap adjacentSort allSorts
      where
        adjacentSort sort =
            [ "-- | Moving a shift across a fresh position preserves its result."
            , "adjacentShift" ++ sort ++ " :: Fresh" ++ sort ++ " c t -> " ++ sortShift info ++ " (Succ c) t :~: " ++ sortShift info ++ " c t"
            ]
                ++ body
                ++ [""]
          where
            info = sortInfo sort
            body = case sortListElem info of
                Just el ->
                    [ "adjacentShift" ++ sort ++ " " ++ sort ++ "Nil = Refl"
                    , "adjacentShift" ++ sort ++ " (" ++ sort ++ "Cons p ps) = case adjacentShift" ++ el ++ " p of\n    Refl -> case adjacentShift" ++ sort ++ " ps of\n        Refl -> Refl"
                    ]
                Nothing ->
                    let pfx = sortPfx info
                     in [ "adjacentShift" ++ sort ++ " (" ++ pfx ++ "Var neq) = case adjacentShiftVar neq of Refl -> Refl"
                        | Just _ <- [sortVarCtor info]
                        ]
                            ++ [ let parts = [(fs, "p" ++ show i) | (i, (fs, _)) <- zip [0 :: Int ..] fields, not (isStatic fs)]
                                     headPat = conApp (pfx ++ ctor) (map snd parts)
                                     rhs = nestCases ["adjacentShift" ++ fs ++ " " ++ v | (fs, v) <- parts] "Refl"
                                  in "adjacentShift" ++ sort ++ " " ++ headPat ++ " = " ++ rhs
                               | (ctor, fields) <- ctorsOf sort
                               ]

    freshShiftBlock sort =
        [ "-- | " ++ (if sort == "Ty" then "A shift keeps freshness." else "'freshShiftTy' for " ++ sortType info ++ ".")
        , "freshShift" ++ sort ++ " :: forall x t. foreach (c :: Nat) -> Fresh" ++ sort ++ " x t -> Fresh" ++ sort ++ " (shiftVar c x) (" ++ sortShift info ++ " c t)"
        ]
            ++ body
            ++ [""]
      where
        info = sortInfo sort
        rhsOf fs b p = "freshShift" ++ fs ++ " " ++ lookupErr "c" "c" (underBinders b) ++ " " ++ p
        body = case sortListElem info of
            Just el ->
                [ "freshShift" ++ sort ++ " c " ++ sort ++ "Nil = " ++ sort ++ "Nil"
                , "freshShift" ++ sort ++ " c (" ++ sort ++ "Cons p q) = " ++ sort ++ "Cons (" ++ rhsOf el 0 "p" ++ ") (" ++ rhsOf sort 0 "q" ++ ")"
                ]
            Nothing ->
                let pfx = sortPfx info
                 in [ "freshShift" ++ sort ++ " c (" ++ pfx ++ "Var n) = " ++ pfx ++ "Var (neqShift c n)"
                    | Just _ <- [sortVarCtor info]
                    ]
                        ++ [ let indexed = zip [0 :: Int ..] fields
                                 pnames = ["p" ++ show k | (k, (fs, _)) <- indexed, not (isStatic fs)]
                                 calls = [rhsOf fs b ("p" ++ show k) | (k, (fs, b)) <- indexed, not (isStatic fs)]
                                 pat = conApp (pfx ++ ctor) pnames
                                 rhs =
                                    if null calls
                                        then pfx ++ ctor
                                        else pfx ++ ctor ++ " " ++ unwords ["(" ++ cl ++ ")" | cl <- calls]
                              in "freshShift" ++ sort ++ " c " ++ pat ++ " = " ++ rhs
                           | (ctor, fields) <- ctorsOf sort
                           ]

    freshIndepBlock sort =
        [ "-- | " ++ (if sort == "Ty" then "A substitution at a fresh variable does not depend on the replacements." else "'freshIndepTy' for " ++ sortType info ++ ".")
        , "freshIndep" ++ sort ++ " :: forall s s' c t. Fresh" ++ sort ++ " c t -> " ++ sortSubst info ++ " c s t :~: " ++ sortSubst info ++ " c s' t"
        ]
            ++ body
            ++ [""]
      where
        info = sortInfo sort
        body = case sortListElem info of
            Just el ->
                [ "freshIndep" ++ sort ++ " " ++ sort ++ "Nil = Refl"
                , "freshIndep" ++ sort ++ " (" ++ sort ++ "Cons p q) = case freshIndep" ++ el ++ " @s @s' p of\n    Refl -> case freshIndep" ++ sort ++ " @s @s' q of\n        Refl -> Refl"
                ]
            Nothing ->
                let pfx = sortPfx info
                 in [ "freshIndep" ++ sort ++ " (" ++ pfx ++ "Var n) = case neqThick n of\n    Thicked Refl -> Refl"
                    | Just _ <- [sortVarCtor info]
                    ]
                        ++ [ let indexed = zip [0 :: Int ..] fields
                                 pnames = ["p" ++ show k | (k, (fs, _)) <- indexed, not (isStatic fs)]
                                 calls =
                                    [ let env = underBinders b
                                       in "freshIndep" ++ fs ++ " @" ++ lookupErr "s" "s" env ++ " @" ++ lookupErr "sp" "sp" env ++ " p" ++ show k
                                    | (k, (fs, b)) <- indexed
                                    , not (isStatic fs)
                                    ]
                                 pat = conApp (pfx ++ ctor) pnames
                              in "freshIndep" ++ sort ++ " " ++ pat ++ " = " ++ nestRefl calls
                           | (ctor, fields) <- ctorsOf sort
                           ]

    freshShiftedBlock sort =
        [ "-- | " ++ (if sort == "Ty" then "A shift at @c@ leaves the variable @c@ fresh." else "'freshShiftedTy' for " ++ sortType info ++ ".")
        , "freshShifted" ++ sort ++ " :: foreach (c :: Nat) (t :: " ++ sortType info ++ ") -> Fresh" ++ sort ++ " c (" ++ sortShift info ++ " c t)"
        ]
            ++ body
            ++ [""]
      where
        info = sortInfo sort
        body = case sortListElem info of
            Just el ->
                [ "freshShifted" ++ sort ++ " _ [] = " ++ sort ++ "Nil"
                , "freshShifted" ++ sort ++ " c (a : as) = " ++ sort ++ "Cons (freshShifted" ++ el ++ " c a) (freshShifted" ++ sort ++ " c as)"
                ]
            Nothing ->
                let pfx = sortPfx info
                 in [ "freshShifted" ++ sort ++ " c (" ++ v ++ " y) = " ++ pfx ++ "Var (neqShifted c y)"
                    | Just v <- [sortVarCtor info]
                    ]
                        ++ [ let indexed = zip [0 :: Int ..] fields
                                 args = [if isStatic fs then "_" else "a" ++ show k | (k, (fs, _)) <- indexed]
                                 calls =
                                    [ "freshShifted" ++ fs ++ " " ++ lookupErr "c" "c" (underBinders b) ++ " a" ++ show k
                                    | (k, (fs, b)) <- indexed
                                    , not (isStatic fs)
                                    ]
                                 pat = conApp ctor args
                              in "freshShifted" ++ sort ++ " c " ++ pat ++ " = " ++ pfx ++ ctor ++ concat [" (" ++ cl ++ ")" | cl <- calls]
                           | (ctor, fields) <- ctorsOf sort
                           ]

    freshSubstBlock sort =
        [ "-- | " ++ (if sort == "Ty" then "A substitution above @x@ with replacements that do not mention @x@ keeps @x@ fresh." else "'freshSubstTy' for " ++ sortType info ++ ".")
        , "freshSubst" ++ sort ++ " :: forall x s. foreach (c :: Nat) (t :: " ++ sortType info ++ ") -> LTNat x c -> FreshRepl x s -> Fresh" ++ sort ++ " x t -> Fresh" ++ sort ++ " x (" ++ sortSubst info ++ " c s t)"
        ]
            ++ body
            ++ [""]
      where
        info = sortInfo sort
        body = case sortListElem info of
            Just el ->
                [ "freshSubst" ++ sort ++ " _ [] _ _ " ++ sort ++ "Nil = " ++ sort ++ "Nil"
                , "freshSubst" ++ sort ++ " c (a : as) lt fr (" ++ sort ++ "Cons p q) = " ++ sort ++ "Cons (freshSubst" ++ el ++ " c a lt fr p) (freshSubst" ++ sort ++ " c as lt fr q)"
                ]
            Nothing ->
                let pfx = sortPfx info
                 in [ "freshSubst" ++ sort ++ " c (" ++ v ++ " y) lt fr (" ++ pfx ++ "Var n) = freshVar" ++ sort ++ " fr (thickNeq c y lt n)"
                    | Just v <- [sortVarCtor info]
                    ]
                        ++ [ let indexed = zip [0 :: Int ..] fields
                                 args = [if isStatic fs then "_" else "a" ++ show k | (k, (fs, _)) <- indexed]
                                 pnames = ["p" ++ show k | (k, (fs, _)) <- indexed, not (isStatic fs)]
                                 calls =
                                    [ let env = underBinders b
                                       in "freshSubst"
                                            ++ fs
                                            ++ " "
                                            ++ lookupErr "c" "c" env
                                            ++ " a"
                                            ++ show k
                                            ++ " "
                                            ++ lookupErr "lt" "lt" env
                                            ++ " "
                                            ++ lookupErr "fr" "fr" env
                                            ++ " p"
                                            ++ show k
                                    | (k, (fs, b)) <- indexed
                                    , not (isStatic fs)
                                    ]
                                 pat = conApp ctor args
                                 ppat = conApp (pfx ++ ctor) pnames
                              in "freshSubst" ++ sort ++ " c " ++ pat ++ " lt fr " ++ ppat ++ " = " ++ pfx ++ ctor ++ concat [" (" ++ cl ++ ")" | cl <- calls]
                           | (ctor, fields) <- ctorsOf sort
                           ]

    freshFlagBlock sort =
        [ "-- | The free-variable test for " ++ sortType info ++ "."
        , "freshFlag" ++ sort ++ " :: Nat -> " ++ sortType info ++ " -> Bool"
        ]
            ++ [ "freshFlag" ++ sort ++ " x (" ++ v ++ " y) = freshIndex x y"
               | Just v <- [sortVarCtor info]
               ]
            ++ [ let calls =
                        [ "freshFlag" ++ child ++ " " ++ lookupErr "x" "x" (underBinders b) ++ " " ++ arg
                        | (child, b, arg) <- rowChildren row
                        ]
                     result = case calls of
                        [] -> "True"
                        _ -> foldr1 (\a acc -> "freshBoth (" ++ a ++ ") (" ++ acc ++ ")") calls
                     idx = if null calls then "_" else "x"
                  in "freshFlag" ++ sort ++ " " ++ idx ++ " " ++ conApp (rowCtor row) (rowArgs row) ++ " = " ++ result
               | row <- freshnessRows sort
               ]
            ++ [""]
      where
        info = sortInfo sort

    freshDecisionBlock sort =
        [ "-- | Decide freshness and retain its Boolean result for " ++ sortType info ++ "."
        , "freshDecision" ++ sort ++ " :: foreach (x :: Nat) (t :: " ++ sortType info ++ ") -> FreshDecision (freshFlag" ++ sort ++ " x t) (Fresh" ++ sort ++ " x t)"
        ]
            ++ map decideRow rows
            ++ [ ""
               , "-- | Decide whether an index is fresh in " ++ sortType info ++ "."
               , "freshDec" ++ sort ++ " :: foreach (x :: Nat) (t :: " ++ sortType info ++ ") -> Maybe (Fresh" ++ sort ++ " x t)"
               , "freshDec" ++ sort ++ " x t = case freshDecision" ++ sort ++ " x t of"
               , "    ProvenFresh proof -> Just proof"
               , "    Mentioned _ -> Nothing"
               , ""
               ]
      where
        info = sortInfo sort
        rows = case sortVarCtor info of
            Just v ->
                let pfx = sortPfx info
                 in FreshRow v ["y"] [("Index", 0, "y")] (pfx ++ "Var") : freshnessRows sort
            Nothing -> freshnessRows sort
        decideRow row =
            let children = rowChildren row
                names = ["p" ++ show i | i <- [0 .. length children - 1]]
                base = "ProvenFresh " ++ conApp (rowProof row) names
                wrap (i, (child, b, arg)) acc =
                    let decide = if child == "Index" then "indexDecision" else "freshDecision" ++ child
                        proj = [if j == i then "p" else "_" | j <- [0 .. length children - 1]]
                     in "case "
                            ++ decide
                            ++ " "
                            ++ lookupErr "x" "x" (underBinders b)
                            ++ " "
                            ++ arg
                            ++ " of\n    Mentioned refute -> Mentioned (\\"
                            ++ conApp (rowProof row) proj
                            ++ " -> refute p)\n    ProvenFresh "
                            ++ (names !! i)
                            ++ " -> "
                            ++ indentRest "    " acc
                result = foldr wrap base (zip [0 :: Int ..] children)
                idx = if null children then "_" else "x"
             in "freshDecision" ++ sort ++ " " ++ idx ++ " " ++ conApp (rowCtor row) (rowArgs row) ++ " = " ++ result

    unsubstFreshBlock sort =
        [ "-- | Reflect freshness below a substitution cutoff in " ++ sortType info ++ "."
        , "unsubstFresh" ++ sort ++ " :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: " ++ sortType info ++ ") -> LTNat x c -> Fresh" ++ sort ++ " x (" ++ sortSubst info ++ " c s t) -> Fresh" ++ sort ++ " x t"
        ]
            ++ varLines
            ++ map rowLine (freshnessRows sort)
            ++ [""]
      where
        info = sortInfo sort
        varLines = case sortVarCtor info of
            Nothing -> []
            Just v ->
                let pfx = sortPfx info
                    proof = pfx ++ "Var"
                 in [ "unsubstFresh" ++ sort ++ " x _ _ (" ++ v ++ " y) lt fresh = case Ord.tri x y of"
                    , "    Ord.TriLt p -> " ++ proof ++ " (NeqLt p)"
                    , "    Ord.TriGt _ eq le -> " ++ proof ++ " (NeqGt (Ord.triGtToLt eq le))"
                    , "    Ord.TriEq Refl -> case thickLtE lt of Refl -> case fresh of " ++ proof ++ " n -> neqIrrefl n"
                    ]
        rowLine row =
            let children = rowChildren row
                names = ["p" ++ show i | i <- [0 .. length children - 1]]
                calls =
                    [ let env = underBinders b
                       in "(unsubstFresh"
                            ++ child
                            ++ " "
                            ++ lookupErr "x" "x" env
                            ++ " "
                            ++ lookupErr "c" "c" env
                            ++ " "
                            ++ lookupErr "s" "s" env
                            ++ " "
                            ++ arg
                            ++ " "
                            ++ lookupErr "lt" "lt" env
                            ++ " "
                            ++ name
                            ++ ")"
                    | ((child, b, arg), name) <- zip children names
                    ]
                (indices, order) = if null children then ("_ _ _", "_") else ("x c s", "lt")
             in "unsubstFresh"
                    ++ sort
                    ++ " "
                    ++ indices
                    ++ " "
                    ++ conApp (rowCtor row) (rowArgs row)
                    ++ " "
                    ++ order
                    ++ " "
                    ++ conApp (rowProof row) names
                    ++ " = "
                    ++ unwords (rowProof row : calls)

decisionPrelude :: [String]
decisionPrelude =
    [ ""
    , "-- | A freshness decision and the evidence for its Boolean result."
    , "data FreshDecision (b :: Bool) (p :: Type) where"
    , "    ProvenFresh :: p -> FreshDecision True p"
    , "    Mentioned :: (p -> Void) -> FreshDecision False p"
    , ""
    , "-- | Freshness of a variable index."
    , "freshIndex :: Nat -> Nat -> Bool"
    , "freshIndex Zero Zero = False"
    , "freshIndex Zero (Succ _) = True"
    , "freshIndex (Succ _) Zero = True"
    , "freshIndex (Succ x) (Succ y) = freshIndex x y"
    , ""
    , "-- | Decide a variable's freshness and retain its Boolean result."
    , "indexDecision :: foreach (x :: Nat) (y :: Nat) -> FreshDecision (freshIndex x y) (Neq x y)"
    , "indexDecision Zero Zero = Mentioned neqIrrefl"
    , "indexDecision Zero (Succ _) = ProvenFresh (NeqLt ltZeroSucc)"
    , "indexDecision (Succ _) Zero = ProvenFresh (NeqGt ltZeroSucc)"
    , "indexDecision (Succ x) (Succ y) = case indexDecision x y of"
    , "    ProvenFresh (NeqLt p) -> ProvenFresh (NeqLt (LESucc p))"
    , "    ProvenFresh (NeqGt p) -> ProvenFresh (NeqGt (LESucc p))"
    , "    Mentioned refute -> Mentioned (\\q -> refute (neqPred q))"
    , ""
    , "-- | All the children of a constructor must be fresh."
    , "freshBoth :: Bool -> Bool -> Bool"
    , "freshBoth False _ = False"
    , "freshBoth True b = b"
    ]

freshHeader :: String
freshHeader =
    unlines
        [ "{-# LANGUAGE AllowAmbiguousTypes #-}"
        , "{-# LANGUAGE DependentTypes, NoListTuplePuns #-}"
        , "{-# OPTIONS_GHC -Werror=incomplete-patterns #-}"
        , ""
        , "{- | The judgment that a variable does not occur free, for the types,"
        , "coercions and expressions of the second kernel. The rules 'TyLam' and"
        , "'TyLet' of \"DHCore.Dep.Typing\" use it: in slice 1b a variable of an index"
        , "datatype type can occur in a type, and the body type of an ordinary"
        , "function must not mention its binder. The substitution lemma keeps this"
        , "side condition with 'freshSubstTy'."
        , ""
        , "scripts/gen-dep.hs fresh generates this module from a table of the"
        , "constructors."
        , "-}"
        , "module DHCore.Dep.Fresh ("
        , "    module DHCore.Dep.Fresh,"
        , "    Neq (..),"
        , ") where"
        , ""
        , "import DHCore.Dep.Syntax"
        , "import DHCore.Type (maybeSucc (..), shiftVar (..), thick (..))"
        , "import Data.Decision (Dec (..), absurd)"
        , "import Data.Kind (Type)"
        , "import Data.Void (Void)"
        , "import Data.List.Thinning.Dependent (shiftVarMonoLtE, thickLtE)"
        , "import Data.Nat.Dependent (LE (..), LTNat, Nat (..))"
        , "import Data.Nat.Order.Dependent (Neq (..), decNeq, invLTSucc, ltZeroSucc)"
        , "import qualified Data.Nat.Order.Dependent as Ord"
        , "import Data.Type.Equality ((:~:) (Refl))"
        , "import GHC.List (List)"
        , ""
        , "-- | Irreflexivity of 'Neq', polymorphic in the result type."
        , "neqIrrefl :: Neq x x -> a"
        , "neqIrrefl p = absurd (Ord.neqIrrefl p)"
        , ""
        , "-- | A shift keeps two variables different."
        , "neqShift :: foreach (c :: Nat) -> Neq x y -> Neq (shiftVar c x) (shiftVar c y)"
        , "neqShift c (NeqLt p) = NeqLt (shiftVarMonoLtE c p)"
        , "neqShift c (NeqGt p) = NeqGt (shiftVarMonoLtE c p)"
        , ""
        , "-- | The result of 'thick' at another variable."
        , "type Thicked :: Nat -> Nat -> Type"
        , "data Thicked c y where"
        , "    Thicked :: thick c y :~: Just z -> Thicked c y"
        , ""
        , "-- | A shift at @c@ moves every variable away from @c@."
        , "neqShifted :: foreach (c :: Nat) (y :: Nat) -> Neq c (shiftVar c y)"
        , "neqShifted Zero _ = NeqLt ltZeroSucc"
        , "neqShifted (Succ _) Zero = NeqGt ltZeroSucc"
        , "neqShifted (Succ c) (Succ y) = case neqShifted c y of"
        , "    NeqLt p -> NeqLt (LESucc p)"
        , "    NeqGt p -> NeqGt (LESucc p)"
        , ""
        , "-- | 'thick' keeps a variable that is not the cutoff."
        , "neqThick :: Neq c y -> Thicked c y"
        , "neqThick (NeqLt (LESucc LEZero)) = Thicked Refl"
        , "neqThick (NeqLt (LESucc (LESucc p))) = case neqThick (NeqLt (LESucc p)) of"
        , "    Thicked Refl -> Thicked Refl"
        , "neqThick (NeqGt (LESucc LEZero)) = Thicked Refl"
        , "neqThick (NeqGt (LESucc (LESucc p))) = case neqThick (NeqGt (LESucc p)) of"
        , "    Thicked Refl -> Thicked Refl"
        , ""
        , "-- | Decide whether two variables are different."
        , "neqDec :: foreach (x :: Nat) (y :: Nat) -> Maybe (Neq x y)"
        , "neqDec x y = case decNeq x y of"
        , "    Yes n -> Just n"
        , "    No _ -> Nothing"
        , ""
        , "-- | Two different variables, one level down."
        , "neqPred :: Neq (Succ x) (Succ y) -> Neq x y"
        , "neqPred (NeqLt p) = NeqLt (invLTSucc p)"
        , "neqPred (NeqGt p) = NeqGt (invLTSucc p)"
        , ""
        , "{- | The result of 'thick' at a variable different from @x@: the substituted"
        , "variable, or a variable different from @x@."
        , "-}"
        , "type ThickNeq :: Nat -> Maybe Nat -> Type"
        , "data ThickNeq x r where"
        , "    TNNothing :: ThickNeq x Nothing"
        , "    TNJust :: Neq x z -> ThickNeq x (Just z)"
        , ""
        , "-- | 'maybeSucc' never gives the variable zero."
        , "thickNeqZero :: foreach (r :: Maybe Nat) -> ThickNeq Zero (maybeSucc r)"
        , "thickNeqZero Nothing = TNNothing"
        , "thickNeqZero (Just _) = TNJust (NeqLt ltZeroSucc)"
        , ""
        , "-- | 'ThickNeq' one level up."
        , "thickNeqSucc :: ThickNeq x r -> ThickNeq (Succ x) (maybeSucc r)"
        , "thickNeqSucc TNNothing = TNNothing"
        , "thickNeqSucc (TNJust (NeqLt p)) = TNJust (NeqLt (LESucc p))"
        , "thickNeqSucc (TNJust (NeqGt p)) = TNJust (NeqGt (LESucc p))"
        , ""
        , "-- | A substitution at @c@ above @x@ keeps a variable different from @x@."
        , "thickNeq :: forall x. foreach (c :: Nat) (y :: Nat) -> LTNat x c -> Neq x y -> ThickNeq x (thick c y)"
        , "thickNeq Zero _ lt _ = case lt of {}"
        , "thickNeq (Succ _) Zero _ n = TNJust n"
        , "thickNeq (Succ c) (Succ y) (LESucc LEZero) _ = thickNeqZero (thick c y)"
        , "thickNeq (Succ c) (Succ y) (LESucc (LESucc lt)) n = thickNeqSucc (thickNeq c y (LESucc lt) (neqPred n))"
        , ""
        , "-- | The replacements of a substitution do not mention the variable @x@."
        , "type FreshRepl :: Nat -> Repl -> Type"
        , "data FreshRepl x s where"
        , "    FreshRepl :: FreshTy x t -> FreshRArg x k -> FreshE x e -> FreshRepl x ('Repl t k e)"
        , ""
        , "-- | 'freshShiftTy' for replacements, at the cutoff zero."
        , "freshShiftRepl :: FreshRepl x s -> FreshRepl (Succ x) (shiftRepl Zero s)"
        , "freshShiftRepl (FreshRepl p q r) = FreshRepl (freshShiftTy Zero p) (freshShiftRArg Zero q) (freshShiftE Zero r)"
        , ""
        , "-- | 'freshShiftedTy' for replacements, at the cutoff zero."
        , "freshShiftedRepl :: foreach (s :: Repl) -> FreshRepl Zero (shiftRepl Zero s)"
        , "freshShiftedRepl (Repl t k e) = FreshRepl (freshShiftedTy Zero t) (freshShiftedRArg Zero k) (freshShiftedE Zero e)"
        , ""
        , "-- | The reflexive fallback for an evidence projection is closed."
        , "freshDummy :: FreshTy x (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))"
        , "freshDummy = FTyTAll (FTyTTm FEEMatch) FKKType (FTyTArr (FTyTTm FEEMatch) (FTyVar (NeqGt (LESucc LEZero))) (FTyVar (NeqGt (LESucc LEZero))))"
        , ""
        , "-- | The variable case of 'freshSubstTy'."
        , "freshVarTy :: FreshRepl x s -> ThickNeq x r -> FreshTy x (substVar s r)"
        , "freshVarTy (FreshRepl p _ _) TNNothing = p"
        , "freshVarTy _ (TNJust n) = FTyVar n"
        , ""
        , "-- | The variable case of 'freshSubstCo'."
        , "freshVarCo :: FreshRepl x s -> ThickNeq x r -> FreshCo x (substCoVar s r)"
        , "freshVarCo (FreshRepl _ (FRArgRANom p) _) TNNothing = p"
        , "freshVarCo (FreshRepl _ (FRArgRARep _) _) TNNothing = FCoCoRefl freshDummy"
        , "freshVarCo (FreshRepl _ (FRArgRAPhant _ _) _) TNNothing = FCoCoRefl freshDummy"
        , "freshVarCo _ (TNJust n) = FCoVar n"
        , ""
        , "-- | The variable case of 'freshSubstRCo'."
        , "freshVarRCo :: FreshRepl x s -> ThickNeq x r -> FreshRCo x (substRCoVar s r)"
        , "freshVarRCo (FreshRepl _ (FRArgRANom p) _) TNNothing = FRCoRCoSub p"
        , "freshVarRCo (FreshRepl _ (FRArgRARep p) _) TNNothing = p"
        , "freshVarRCo (FreshRepl _ (FRArgRAPhant _ _) _) TNNothing = FRCoRCoSub (FCoCoRefl freshDummy)"
        , "freshVarRCo _ (TNJust n) = FRCoVar n"
        , ""
        , "-- | The variable case of 'freshSubstE'."
        , "freshVarE :: FreshRepl x s -> ThickNeq x r -> FreshE x (substEVar s r)"
        , "freshVarE (FreshRepl _ _ p) TNNothing = p"
        , "freshVarE _ (TNJust n) = FEVar n"
        , ""
        ]

-- ---------------------------------------------------------------------------
-- DHCore.Dep.Eq
-- ---------------------------------------------------------------------------

-- | Render "DHCore.Dep.Eq".
renderEq :: String
renderEq = eqHeader ++ intercalate "\n" (concatMap eqSort allSorts) ++ "\n"
  where
    nestEq [] _ = "Just Refl"
    nestEq ((fs, a, b) : rest) depth =
        let ind = replicate (4 * depth) ' '
         in if fs == "N"
                then "case decEqNat " ++ a ++ " " ++ b ++ " of\n" ++ ind ++ "Yes Refl -> " ++ nestEq rest (depth + 1) ++ "\n" ++ ind ++ "No _ -> Nothing"
                else
                    let fnName = if fs == "K" then "eqKind" else "eq" ++ fs
                     in "case " ++ fnName ++ " " ++ a ++ " " ++ b ++ " of\n" ++ ind ++ "Just Refl -> " ++ nestEq rest (depth + 1) ++ "\n" ++ ind ++ "Nothing -> Nothing"

    eqSort sort =
        [ "-- | " ++ (if sort == "Ty" then "Syntactic equality of types." else "'eqTy' for " ++ sortType info ++ ".")
        , "eq" ++ sort ++ " :: foreach (a :: " ++ sortType info ++ ") (b :: " ++ sortType info ++ ") -> Maybe (a :~: b)"
        ]
            ++ body
            ++ [""]
      where
        info = sortInfo sort
        body = case sortListElem info of
            Just el ->
                [ "eq" ++ sort ++ " [] [] = Just Refl"
                , "eq" ++ sort ++ " (a : as) (b : bs) = " ++ nestEq [(el, "a", "b"), (sort, "as", "bs")] 1
                , "eq" ++ sort ++ " _ _ = Nothing"
                ]
            Nothing ->
                [ "eq" ++ sort ++ " (" ++ v ++ " x) (" ++ v ++ " y) = " ++ nestEq [("N", "x", "y")] 1
                | Just v <- [sortVarCtor info]
                ]
                    ++ [ let xs = ["a" ++ show k | k <- [0 .. length fields - 1]]
                             ys = ["b" ++ show k | k <- [0 .. length fields - 1]]
                             px = conApp ctor xs
                             py = conApp ctor ys
                             pairs = [(fs, a, b) | ((fs, _), a, b) <- zip3 fields xs ys]
                          in "eq" ++ sort ++ " " ++ px ++ " " ++ py ++ " = " ++ nestEq pairs 1
                       | (ctor, fields) <- ctorsOf sort
                       ]
                    ++ ["eq" ++ sort ++ " _ _ = Nothing"]

eqHeader :: String
eqHeader =
    unlines
        [ "{-# LANGUAGE DependentTypes #-}"
        , "{-# OPTIONS_GHC -Werror=incomplete-patterns #-}"
        , ""
        , "{- | Syntactic equality of the kinds, types, coercions and expressions of the"
        , "second kernel, with evidence. The checker of \"DHCore.Dep.Check\" uses it."
        , ""
        , "scripts/gen-dep.hs eq generates this module from the"
        , "table of the constructors."
        , "-}"
        , "module DHCore.Dep.Eq ("
        , "    eqKind,"
        , "    eqMatchFlag (..),"
        , "    eqRetVis (..),"
        , "    eqTags,"
        , "    eqTy,"
        , "    eqTys,"
        , "    eqCo,"
        , "    eqCos,"
        , "    eqRCo,"
        , "    eqRArg,"
        , "    eqRArgs,"
        , "    eqE,"
        , "    eqEs,"
        , ") where"
        , ""
        , "import DHCore.Dep.Prim (eqUnliftedRep, eqPrimTy, eqPrimLit)"
        , "import DHCore.Dep.PrimCase (eqPrimKeys)"
        , "import DHCore.Dep.Syntax"
        , "import DHCore.Type (decEqNat)"
        , "import Data.Decision (Dec (..))"
        , "import Data.Type.Equality ((:~:) (Refl))"
        , "import GHC.List (List)"
        , ""
        , "-- | Syntactic equality of kinds."
        , "eqKind :: foreach (a :: Kind) (b :: Kind) -> Maybe (a :~: b)"
        , "eqKind = eqK"
        , ""
        , "-- | Syntactic equality of literal matchability flags."
        , "eqRetVis :: foreach (a :: RetVis) (b :: RetVis) -> Maybe (a :~: b)"
        , "eqRetVis Required Required = Just Refl"
        , "eqRetVis Specified Specified = Just Refl"
        , "eqRetVis Inferred Inferred = Just Refl"
        , "eqRetVis Dictionary Dictionary = Just Refl"
        , "eqRetVis _ _ = Nothing"
        , ""
        , "eqMatchFlag :: foreach (a :: MatchFlag) (b :: MatchFlag) -> Maybe (a :~: b)"
        , "eqMatchFlag Matchable Matchable = Just Refl"
        , "eqMatchFlag Unmatchable Unmatchable = Just Refl"
        , "eqMatchFlag _ _ = Nothing"
        , ""
        , "-- | Syntactic equality of existential flags."
        , "eqExistsFlag :: foreach (a :: ExistsFlag) (b :: ExistsFlag) -> Maybe (a :~: b)"
        , "eqExistsFlag ExplicitExists ExplicitExists = Just Refl"
        , "eqExistsFlag ImplicitExists ImplicitExists = Just Refl"
        , "eqExistsFlag _ _ = Nothing"
        , ""
        , "-- | Syntactic equality of slot tags."
        , "eqTag :: foreach (a :: SlotTag) (b :: SlotTag) -> Maybe (a :~: b)"
        , "eqTag TagTy TagTy = Just Refl"
        , "eqTag TagTyK TagTyK = Just Refl"
        , "eqTag TagTyArr TagTyArr = Just Refl"
        , "eqTag TagCo TagCo = Just Refl"
        , "eqTag TagTm TagTm = Just Refl"
        , "eqTag TagPrim TagPrim = Just Refl"
        , "eqTag TagRet TagRet = Just Refl"
        , "eqTag _ _ = Nothing"
        , ""
        , "-- | Syntactic equality of slot tag lists."
        , "eqTags :: foreach (a :: List SlotTag) (b :: List SlotTag) -> Maybe (a :~: b)"
        , "eqTags [] [] = Just Refl"
        , "eqTags (a : as) (b : bs) = case eqTag a b of"
        , "    Just Refl -> case eqTags as bs of"
        , "        Just Refl -> Just Refl"
        , "        Nothing -> Nothing"
        , "    Nothing -> Nothing"
        , "eqTags _ _ = Nothing"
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
        ++ intercalate "\n" (concatMap scopedSort allSorts)
        ++ "\n"
  where
    exports = "indexTypeScope" : concat [["Scoped" ++ s, "checkScoped" ++ s, "scoped" ++ s ++ "Size"] | s <- allSorts]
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
        info = sortInfo sort
        raw = sortType info
        indexed = case sortListElem info of
            Just el -> "List (I." ++ sortType (sortInfo el) ++ " s)"
            Nothing -> "I." ++ raw ++ " s"
        typeDecl
            | sort `elem` ["K", "Ty"] = []
            | otherwise =
                [ "-- | A scoped " ++ raw ++ " together with its raw projection."
                , "type Scoped" ++ sort ++ " :: Nat -> Nat -> " ++ raw ++ " -> Type"
                , "type Scoped" ++ sort ++ " d n = I.Image" ++ sort ++ " (I.Bounds d n)"
                , ""
                ]
        sizeBody = case sortListElem info of
            Just el ->
                [ "size" ++ sort ++ " [] = 1"
                , "size" ++ sort ++ " (x : xs) = 1 + size" ++ el ++ " x + size" ++ sort ++ " xs"
                ]
            Nothing ->
                [ "size" ++ sort ++ " (I." ++ v ++ " i) = 1 + positionSize i"
                | Just v <- [sortVarCtor info]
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
