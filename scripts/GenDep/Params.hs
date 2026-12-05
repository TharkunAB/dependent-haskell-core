{- | Generate "DHCore.Dep.Params": parameter-substitution commutation lemmas
and equivalence with iterated single-variable substitution over scoped syntax.
-}
module GenDep.Params (renderParams) where

import Data.List (intercalate)
import GenDep.Syntax

allSorts :: [String]
allSorts = ["K", "Ty", "Tys", "Co", "Cos", "RCo", "RArg", "RArgs", "E", "Es"]

listElem :: [(String, String)]
listElem = [("Tys", "Ty"), ("Cos", "Co"), ("RArgs", "RArg"), ("Es", "E")]

typeOf :: String -> String
typeOf s =
    lookupErr
        ("Params.typeOf: " ++ s)
        s
        [ ("N", "Nat")
        , ("Tags", "List SlotTag")
        , ("ExistsFlag", "ExistsFlag")
        , ("MatchFlag", "MatchFlag")
        , ("RetVis", "RetVis")
        , ("UnliftedRep", "UnliftedRep")
        , ("PrimTy", "PrimTy")
        , ("PrimLit", "PrimLit")
        , ("PrimKeys", "List PrimLit")
        , ("K", "Kind")
        , ("Ty", "Ty")
        , ("Co", "Co")
        , ("RCo", "RCo")
        , ("RArg", "RArg")
        , ("E", "Expr")
        , ("Tys", "List Ty")
        , ("Cos", "List Co")
        , ("RArgs", "List RArg")
        , ("Es", "List Expr")
        ]

shiftFn :: String -> String
shiftFn "K" = "shiftKind"
shiftFn s = "shift" ++ s

substFn :: String -> String
substFn "K" = "substKind"
substFn s = "subst" ++ s

paramFn :: String -> String
paramFn "K" = "substParamsKindD"
paramFn "Ty" = "substParamsD"
paramFn "Tys" = "substParamsListD"
paramFn s = "substParams" ++ s ++ "D"

iterFn :: String -> String
iterFn "K" = "iterSubstKind"
iterFn s = "iterSubst" ++ s

coercionVariables :: String -> String
coercionVariables tmpl =
    concat
        [ replaceAll "@below@" below (replaceAll "@co@" sort tmpl)
        | (sort, below) <- [("Co", "coVarBelow"), ("RCo", "rcoVarBelow")]
        ]

unitCo :: String
unitCo = "(CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))"

-- | Render "DHCore.Dep.Params".
renderParams :: String
renderParams =
    prelude
        ++ genShiftParams
        ++ genSubstParams
        ++ genSubstParamsInst
        ++ genSubstParamsShift
        ++ genShiftComp
        ++ genComp
        ++ genEqIter
        ++ "\n"

genShiftParams :: String
genShiftParams =
    intercalate "\n" (concatMap perSort allSorts ++ wrappers)
  where
    perSort sort =
        [ "shiftParamsD" ++ sort ++ " :: foreach (d :: Nat) (c :: Nat) (ts :: List Ty) (t :: " ++ typeOf sort ++ ") -> " ++ shiftFn sort ++ " (addNat d c) (" ++ paramFn sort ++ " d ts t) :~: " ++ paramFn sort ++ " d (shiftTys (addNat d c) ts) t"
        ]
            ++ body
            ++ [""]
      where
        body = case lookup sort listElem of
            Just el ->
                [ "shiftParamsD" ++ sort ++ " _ _ _ [] = Refl"
                , "shiftParamsD" ++ sort ++ " d c ts (a : as) = " ++ nestRefl ["shiftParamsD" ++ el ++ " d c ts a", "shiftParamsD" ++ sort ++ " d c ts as"]
                ]
            Nothing -> varLine ++ map ctorLine (ctorsOf sort)
        varLine = case sort of
            "Ty" -> ["shiftParamsDTy d c ts (TVar x) = shiftNthTy (addNat d c) ts x"]
            "Co" -> ["shiftParamsDCo d c _ (CoVar x) = shiftCoVarBelow d c x"]
            "RCo" -> ["shiftParamsDRCo d c _ (RCoVar x) = shiftRCoVarBelow d c x"]
            "E" -> ["shiftParamsDE d c ts (EVar x) = case shiftUnreflect (addNat d c) (nthTy ts x) of\n    Refl -> case shiftNthTy (addNat d c) ts x of\n        Refl -> Refl"]
            _ -> []
        ctorLine (ctor, fields) =
            let indexed = zip [0 :: Int ..] fields
                pats = [if isStatic fs then "_" else "a" ++ show k | (k, (fs, _)) <- indexed]
                fieldCalls =
                    [ "shiftParamsD" ++ fs ++ " " ++ fmt (underBinders b) "{d} c {ts}" ++ " a" ++ show k
                    | (k, (fs, b)) <- indexed
                    , not (isStatic fs)
                    ]
                prefix =
                    [ fmt (underBinders lvl) "shiftShiftTys (LEZero :: LE Zero (addNat {d} c)) {ts}"
                    | lvl <- [0 .. maxDepth fields - 1]
                    ]
                calls = prefix ++ fieldCalls
                px = conApp ctor pats
                hdr = if null calls then "_ _ _" else "d c ts"
             in "shiftParamsD" ++ sort ++ " " ++ hdr ++ " " ++ px ++ " = " ++ nestRefl calls
    wrappers =
        [ "-- | Top-level wrappers for 'shiftParamsD'."
        , "shiftParamsKindU :: foreach (c :: Nat) (ts :: List Ty) (k :: Kind) -> shiftKind c (substParamsKind ts k) :~: substParamsKind (shiftTys c ts) k"
        , "shiftParamsKindU c ts k = shiftParamsDK Zero c ts k"
        , "shiftParamsU :: foreach (c :: Nat) (ts :: List Ty) (f :: Ty) -> shiftTy c (substParams ts f) :~: substParams (shiftTys c ts) f"
        , "shiftParamsU c ts f = shiftParamsDTy Zero c ts f"
        , "shiftParamsListU :: foreach (c :: Nat) (ts :: List Ty) (us :: List Ty) -> shiftTys c (substParamsList ts us) :~: substParamsList (shiftTys c ts) us"
        , "shiftParamsListU c ts us = shiftParamsDTys Zero c ts us\n"
        ]

genSubstParams :: String
genSubstParams =
    intercalate "\n" (concatMap perSort allSorts ++ wrappers)
  where
    perSort sort =
        [ "substParamsDU" ++ sort ++ " :: foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Ty) (t :: " ++ typeOf sort ++ ") -> " ++ substFn sort ++ " (addNat d c) (cohEvidence k0 e0) (" ++ paramFn sort ++ " d ts t) :~: " ++ paramFn sort ++ " d (substTys (addNat d c) (cohEvidence k0 e0) ts) t"
        ]
            ++ body
            ++ [""]
      where
        body = case lookup sort listElem of
            Just el ->
                [ "substParamsDU" ++ sort ++ " _ _ _ _ _ _ [] = Refl"
                , "substParamsDU" ++ sort ++ " d c k0 e0 ur ts (a : as) = " ++ nestRefl ["substParamsDU" ++ el ++ " d c k0 e0 ur ts a", "substParamsDU" ++ sort ++ " d c k0 e0 ur ts as"]
                ]
            Nothing -> varLine ++ map ctorLine (ctorsOf sort)
        varLine = case sort of
            "Ty" -> ["substParamsDUTy d c k0 e0 _ ts (TVar x) = substNthTy (addNat d c) (cohEvidence k0 e0) ts x"]
            "Co" -> ["substParamsDUCo d c k0 e0 _ _ (CoVar x) = substCoVarBelow d c (cohEvidence k0 e0) x"]
            "RCo" -> ["substParamsDURCo d c k0 e0 _ _ (RCoVar x) = substRCoVarBelow d c (cohEvidence k0 e0) x"]
            "E" -> ["substParamsDUE d c k0 e0 ur ts (EVar x) = case substUnreflect (addNat d c) k0 e0 (nthTy ts x) ur of\n    Refl -> case substNthTy (addNat d c) (cohEvidence k0 e0) ts x of\n        Refl -> Refl"]
            _ -> []
        ctorLine (ctor, fields) =
            let indexed = zip [0 :: Int ..] fields
                pats = [if isStatic fs then "_" else "a" ++ show k | (k, (fs, _)) <- indexed]
                fieldCalls =
                    [ "substParamsDU" ++ fs ++ " " ++ fmt (underBinders b) "{d} c {k0} {e0} {ur} {ts}" ++ " a" ++ show k
                    | (k, (fs, b)) <- indexed
                    , not (isStatic fs)
                    ]
                prefix =
                    concat
                        [ let env = underBinders lvl
                           in [ fmt env "shiftCohEvidence Zero {k0} {e0}"
                              , fmt env "shiftSubstTys Zero (addNat {d} c) LEZero (cohEvidence {k0} {e0}) {ts}"
                              ]
                        | lvl <- [0 .. maxDepth fields - 1]
                        ]
                calls = prefix ++ fieldCalls
                px = conApp ctor pats
                hdr = if null calls then "_ _ _ _ _ _" else "d c k0 e0 ur ts"
             in "substParamsDU" ++ sort ++ " " ++ hdr ++ " " ++ px ++ " = " ++ nestRefl calls
    wrappers =
        [ "-- | Top-level wrappers for 'substParamsDU'."
        , "substParamsKindU :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Ty) (k :: Kind) -> substKind c (cohEvidence k0 e0) (substParamsKind ts k) :~: substParamsKind (substTys c (cohEvidence k0 e0) ts) k"
        , "substParamsKindU c k0 e0 ur ts k = substParamsDUK Zero c k0 e0 ur ts k"
        , "substParamsU :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Ty) (f :: Ty) -> substTy c (cohEvidence k0 e0) (substParams ts f) :~: substParams (substTys c (cohEvidence k0 e0) ts) f"
        , "substParamsU c k0 e0 ur ts f = substParamsDUTy Zero c k0 e0 ur ts f"
        , "substParamsListU :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Ty) (us :: List Ty) -> substTys c (cohEvidence k0 e0) (substParamsList ts us) :~: substParamsList (substTys c (cohEvidence k0 e0) ts) us"
        , "substParamsListU c k0 e0 ur ts us = substParamsDUTys Zero c k0 e0 ur ts us\n"
        ]

genSubstParamsInst :: String
genSubstParamsInst = intercalate "\n" (concatMap perSort allSorts)
  where
    perSort sort =
        [ "substParamsInstD" ++ sort ++ " :: foreach (d :: Nat) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Ty) (t :: " ++ typeOf sort ++ ") -> " ++ substFn sort ++ " d (cohRepl " ++ unitCo ++ " e0) (" ++ paramFn sort ++ " (Succ d) ts t) :~: " ++ paramFn sort ++ " d (substTys d (cohRepl " ++ unitCo ++ " e0) ts) t"
        ]
            ++ body
            ++ [""]
      where
        body = case lookup sort listElem of
            Just el ->
                [ "substParamsInstD" ++ sort ++ " _ _ _ _ [] = Refl"
                , "substParamsInstD" ++ sort ++ " d e0 ur ts (a : as) = " ++ nestRefl ["substParamsInstD" ++ el ++ " d e0 ur ts a", "substParamsInstD" ++ sort ++ " d e0 ur ts as"]
                ]
            Nothing -> varLine ++ map ctorLine (ctorsOf sort)
        varLine = case sort of
            "Ty" -> ["substParamsInstDTy d e0 _ ts (TVar x) = substNthTy d (cohRepl " ++ unitCo ++ " e0) ts x"]
            "Co" -> ["substParamsInstDCo d e0 _ _ (CoVar x) = substCoVarBelowDec d e0 x"]
            "RCo" -> ["substParamsInstDRCo d e0 _ _ (RCoVar x) = substRCoVarBelowDec d e0 x"]
            "E" -> ["substParamsInstDE d e0 ur ts (EVar x) = case substUnreflect d (RANom " ++ unitCo ++ ") e0 (nthTy ts x) ur of\n    Refl -> case substNthTy d (cohRepl " ++ unitCo ++ " e0) ts x of\n        Refl -> Refl"]
            _ -> []
        ctorLine (ctor, fields) =
            let indexed = zip [0 :: Int ..] fields
                pats = [if isStatic fs then "_" else "a" ++ show k | (k, (fs, _)) <- indexed]
                fieldCalls =
                    [ "substParamsInstD" ++ fs ++ " " ++ fmt (underBinders b) "{d} {e0} {ur} {ts}" ++ " a" ++ show k
                    | (k, (fs, b)) <- indexed
                    , not (isStatic fs)
                    ]
                prefix =
                    concat
                        [ let env = underBinders lvl
                           in [ fmt env ("shiftCohRepl Zero " ++ unitCo ++ " {e0}")
                              , fmt env ("shiftSubstTys Zero {d} LEZero (cohRepl " ++ unitCo ++ " {e0}) {ts}")
                              ]
                        | lvl <- [0 .. maxDepth fields - 1]
                        ]
                calls = prefix ++ fieldCalls
                px = conApp ctor pats
                hdr = if null calls then "_ _ _ _" else "d e0 ur ts"
             in "substParamsInstD" ++ sort ++ " " ++ hdr ++ " " ++ px ++ " = " ++ nestRefl calls

genSubstParamsShift :: String
genSubstParamsShift =
    intercalate "\n" (concatMap perSort allSorts ++ wrappers)
  where
    perSort sort =
        [ "substParamsShiftD" ++ sort ++ " :: foreach (d :: Nat) (c :: Nat) (u :: Ty) (ts :: List Ty) (ts' :: List Ty) (t :: " ++ typeOf sort ++ ") -> InsertList (addNat d c) u ts ts' -> " ++ paramFn sort ++ " d ts' (" ++ shiftFn sort ++ " (addNat d c) t) :~: " ++ paramFn sort ++ " d ts t"
        ]
            ++ body
            ++ [""]
      where
        body = case lookup sort listElem of
            Just el ->
                [ "substParamsShiftD" ++ sort ++ " _ _ _ _ _ [] _ = Refl"
                , "substParamsShiftD" ++ sort ++ " d c u ts ts' (a : as) ins = " ++ nestRefl ["substParamsShiftD" ++ el ++ " d c u ts ts' a ins", "substParamsShiftD" ++ sort ++ " d c u ts ts' as ins"]
                ]
            Nothing -> varLine ++ map ctorLine (ctorsOf sort)
        varLine = case sort of
            "Ty" -> ["substParamsShiftDTy d c _ ts ts' (TVar x) ins = insertNthTy (addNat d c) ts ts' x ins"]
            "Co" -> ["substParamsShiftDCo d c _ _ _ (CoVar x) _ = coVarBelowShift d c x"]
            "RCo" -> ["substParamsShiftDRCo d c _ _ _ (RCoVar x) _ = rcoVarBelowShift d c x"]
            "E" -> ["substParamsShiftDE d c _ ts ts' (EVar x) ins = case insertNthTy (addNat d c) ts ts' x ins of\n    Refl -> Refl"]
            _ -> []
        ctorLine (ctor, fields) =
            let indexed = zip [0 :: Int ..] fields
                pats = [if isStatic fs then "_" else "a" ++ show k | (k, (fs, _)) <- indexed]
                calls =
                    [ let env = underBinders b
                       in "substParamsShiftD" ++ fs ++ " " ++ fmt env "{d} c {u} {ts} {ts2}" ++ " a" ++ show k ++ fmt env " {ins}"
                    | (k, (fs, b)) <- indexed
                    , not (isStatic fs)
                    ]
                px = conApp ctor pats
             in if null calls
                    then "substParamsShiftD" ++ sort ++ " _ _ _ _ _ " ++ px ++ " _ = Refl"
                    else "substParamsShiftD" ++ sort ++ " d c u ts ts' " ++ px ++ " ins = " ++ nestRefl calls
    wrappers =
        [ "substParamsShiftKind :: foreach (c :: Nat) (u :: Ty) (ts :: List Ty) (ts' :: List Ty) (k :: Kind) -> InsertList c u ts ts' -> substParamsKind ts' (shiftKind c k) :~: substParamsKind ts k"
        , "substParamsShiftKind c u ts ts' k ins = substParamsShiftDK Zero c u ts ts' k ins"
        , "substParamsShiftTy :: foreach (c :: Nat) (u :: Ty) (ts :: List Ty) (ts' :: List Ty) (t :: Ty) -> InsertList c u ts ts' -> substParams ts' (shiftTy c t) :~: substParams ts t"
        , "substParamsShiftTy c u ts ts' t ins = substParamsShiftDTy Zero c u ts ts' t ins"
        , "substParamsShiftTys :: foreach (c :: Nat) (u :: Ty) (ts :: List Ty) (ts' :: List Ty) (us :: List Ty) -> InsertList c u ts ts' -> substParamsList ts' (shiftTys c us) :~: substParamsList ts us"
        , "substParamsShiftTys c u ts ts' us ins = substParamsShiftDTys Zero c u ts ts' us ins\n"
        ]

genShiftComp :: String
genShiftComp = intercalate "\n" (concatMap perSort allSorts)
  where
    perSort sort =
        [ "substParamsShiftCompD" ++ sort ++ " :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (ts :: List Ty) (ts' :: List Ty) (t :: " ++ typeOf sort ++ ") -> ShiftIns c ts ts' -> " ++ paramFn sort ++ " (Succ d) ts' (" ++ shiftFn sort ++ " c t) :~: " ++ shiftFn sort ++ " c (" ++ paramFn sort ++ " d ts t)"
        ]
            ++ body
            ++ [""]
      where
        body = case lookup sort listElem of
            Just el ->
                [ "substParamsShiftCompD" ++ sort ++ " _ _ _ _ _ [] _ = Refl"
                , "substParamsShiftCompD" ++ sort ++ " c d le ts ts' (a : as) si = " ++ nestRefl ["substParamsShiftCompD" ++ el ++ " c d le ts ts' a si", "substParamsShiftCompD" ++ sort ++ " c d le ts ts' as si"]
                ]
            Nothing -> varLine ++ map ctorLine (ctorsOf sort)
        varLine = case sort of
            "Ty" -> ["substParamsShiftCompDTy c _ _ ts ts' (TVar x) si = shiftInsNth c ts ts' x si"]
            "Co" -> ["substParamsShiftCompDCo c d le _ _ (CoVar x) _ = case shiftCoVarBelowLe c d le x of\n    Refl -> Refl"]
            "RCo" -> ["substParamsShiftCompDRCo c d le _ _ (RCoVar x) _ = case shiftRCoVarBelowLe c d le x of\n    Refl -> Refl"]
            "E" -> ["substParamsShiftCompDE c _ _ ts ts' (EVar x) si = case shiftInsNth c ts ts' x si of\n    Refl -> case shiftUnreflect c (nthTy ts x) of\n        Refl -> Refl"]
            _ -> []
        ctorLine (ctor, fields) =
            let indexed = zip [0 :: Int ..] fields
                pats = [if isStatic fs then "_" else "a" ++ show k | (k, (fs, _)) <- indexed]
                calls =
                    [ let env = underBinders b
                       in "substParamsShiftCompD" ++ fs ++ " " ++ fmt env "{c} {d} {le} {ts} {ts2}" ++ " a" ++ show k ++ fmt env " {si}"
                    | (k, (fs, b)) <- indexed
                    , not (isStatic fs)
                    ]
                px = conApp ctor pats
             in if null calls
                    then "substParamsShiftCompD" ++ sort ++ " _ _ _ _ _ " ++ px ++ " _ = Refl"
                    else "substParamsShiftCompD" ++ sort ++ " c d le ts ts' " ++ px ++ " si = " ++ nestRefl calls

genComp :: String
genComp =
    intercalate "\n" (concatMap perSort allSorts ++ wrappers)
  where
    perSort sort =
        [ "substParamsCompD" ++ sort ++ " :: foreach (d :: Nat) (ts :: List Ty) (us :: List Ty) (t :: " ++ typeOf sort ++ ") -> " ++ paramFn sort ++ " d ts (" ++ paramFn sort ++ " d us t) :~: " ++ paramFn sort ++ " d (substParamsListD d ts us) t"
        ]
            ++ body
            ++ [""]
      where
        body = case lookup sort listElem of
            Just el ->
                [ "substParamsCompD" ++ sort ++ " _ _ _ [] = Refl"
                , "substParamsCompD" ++ sort ++ " d ts us (a : as) = " ++ nestRefl ["substParamsCompD" ++ el ++ " d ts us a", "substParamsCompD" ++ sort ++ " d ts us as"]
                ]
            Nothing -> varLine ++ map ctorLine (ctorsOf sort)
        varLine = case sort of
            "Ty" -> ["substParamsCompDTy d ts us (TVar x) = substParamsNthD d ts us x"]
            "Co" -> ["substParamsCompDCo d ts _ (CoVar x) = coVarBelowIdem d ts x"]
            "RCo" -> ["substParamsCompDRCo d ts _ (RCoVar x) = rcoVarBelowIdem d ts x"]
            "E" -> ["substParamsCompDE d ts us (EVar x) = case substParamsUnreflectD d ts (nthTy us x) of\n    Refl -> case substParamsNthD d ts us x of\n        Refl -> Refl"]
            _ -> []
        ctorLine (ctor, fields) =
            let indexed = zip [0 :: Int ..] fields
                pats = [if isStatic fs then "_" else "a" ++ show k | (k, (fs, _)) <- indexed]
                fieldCalls =
                    [ "substParamsCompD" ++ fs ++ " " ++ fmt (underBinders b) "{d} {ts} {us}" ++ " a" ++ show k
                    | (k, (fs, b)) <- indexed
                    , not (isStatic fs)
                    ]
                suffix =
                    [ fmt (underBinders lvl) "substParamsShiftCompDTys Zero {d} LEZero {ts} (TVar Zero : shiftTys Zero {ts}) {us} SIZ"
                    | lvl <- [0 .. maxDepth fields - 1]
                    ]
                calls = fieldCalls ++ suffix
                px = conApp ctor pats
                hdr = if null calls then "_ _ _" else "d ts us"
             in "substParamsCompD" ++ sort ++ " " ++ hdr ++ " " ++ px ++ " = " ++ nestRefl calls
    wrappers =
        [ "substParamsKindComp :: foreach (ts :: List Ty) (us :: List Ty) (k :: Kind) -> substParamsKind ts (substParamsKind us k) :~: substParamsKind (substParamsList ts us) k"
        , "substParamsKindComp ts us k = substParamsCompDK Zero ts us k"
        , "substParamsComp :: foreach (ts :: List Ty) (us :: List Ty) (f :: Ty) -> substParams ts (substParams us f) :~: substParams (substParamsList ts us) f"
        , "substParamsComp ts us f = substParamsCompDTy Zero ts us f"
        , "substParamsListComp :: foreach (ts :: List Ty) (us :: List Ty) (vs :: List Ty) -> substParamsList ts (substParamsList us vs) :~: substParamsList (substParamsList ts us) vs"
        , "substParamsListComp ts us vs = substParamsCompDTys Zero ts us vs\n"
        ]

genEqIter :: String
genEqIter =
    intercalate "\n" (concatMap iterDistSort allSorts ++ concatMap scopedIterSort allSorts ++ wrappers)
  where
    iterDistSort sort = case lookup sort listElem of
        Just el ->
            [ "iterDistNil" ++ sort ++ " :: foreach (d :: Nat) (ts :: List Ty) -> " ++ it ++ " d ts [] :~: []"
            , "iterDistNil" ++ sort ++ " _ [] = Refl"
            , "iterDistNil" ++ sort ++ " d (_ : ts) = case iterDistNil" ++ sort ++ " (Succ d) ts of\n    Refl -> Refl\n"
            , "iterDistCons" ++ sort ++ " :: foreach (d :: Nat) (ts :: List Ty) (a :: " ++ typeOf el ++ ") (as :: " ++ typeOf sort ++ ") -> " ++ it ++ " d ts (a : as) :~: " ++ iterFn el ++ " d ts a : " ++ it ++ " d ts as"
            , "iterDistCons" ++ sort ++ " _ [] _ _ = Refl"
            , "iterDistCons" ++ sort ++ " d (_ : ts) a as = case iterDistCons" ++ sort ++ " (Succ d) ts a as of\n    Refl -> Refl\n"
            ]
        Nothing -> concatMap iterDistCtor (ctorsOf sort)
      where
        it = iterFn sort
        iterDistCtor (ctor, []) =
            [ "iterDist" ++ ctor ++ " :: foreach (d :: Nat) (ts :: List Ty) -> " ++ it ++ " d ts " ++ ctor ++ " :~: " ++ ctor
            , "iterDist" ++ ctor ++ " _ [] = Refl"
            , "iterDist" ++ ctor ++ " d (_ : ts) = case iterDist" ++ ctor ++ " (Succ d) ts of\n    Refl -> Refl\n"
            ]
        iterDistCtor (ctor, fields) =
            let indexed = zip [0 :: Int ..] fields
                vs = ["a" ++ show k | (k, _) <- indexed]
                ftypes = ["(a" ++ show k ++ " :: " ++ typeOf fs ++ ")" | (k, (fs, _)) <- indexed]
                rhsArgs =
                    [ if isStatic fs
                        then "a" ++ show k
                        else "(" ++ iterFn fs ++ " " ++ lookupErr "d" "d" (underBinders b) ++ " ts a" ++ show k ++ ")"
                    | (k, (fs, b)) <- indexed
                    ]
                wilds = unwords (replicate (length vs) "_")
                vList = unwords vs
             in [ "iterDist" ++ ctor ++ " :: foreach (d :: Nat) (ts :: List Ty) " ++ unwords ftypes ++ " -> " ++ it ++ " d ts (" ++ ctor ++ " " ++ vList ++ ") :~: " ++ ctor ++ " " ++ unwords rhsArgs
                , "iterDist" ++ ctor ++ " _ [] " ++ wilds ++ " = Refl"
                , "iterDist" ++ ctor ++ " d (_ : ts) " ++ vList ++ " = case iterDist" ++ ctor ++ " (Succ d) ts " ++ vList ++ " of\n    Refl -> Refl\n"
                ]

    scope = "(I.Bounds d (addNat d (lenTys ts)))"

    scopedIterSort sort =
        entryLines
            ++ [ fn ++ " :: foreach (d :: Nat) (ts :: List Ty) (t :: " ++ indexed ++ ") -> AllCanon ts -> " ++ paramFn sort ++ " d (idVarsPrefix d ts) " ++ v ++ " :~: " ++ iterFn sort ++ " d ts " ++ v
               ]
            ++ body
            ++ [""]
      where
        raw = typeOf sort
        fn = "scopedIter" ++ sort
        v = "(I.forget" ++ sort ++ " t)"
        indexed = case lookup sort listElem of
            Just el -> "List (I." ++ typeOf el ++ " " ++ scope ++ ")"
            Nothing -> "I." ++ raw ++ " " ++ scope
        entryLines
            | sort `elem` ["K", "Ty"] =
                let entry = if sort == "Ty" then "substParamsEqIterTyD" else "substParamsEqIterK"
                 in [ entry ++ " :: foreach (d :: Nat) (ts :: List Ty) (t :: " ++ raw ++ ") -> AllCanon ts -> I.Image" ++ sort ++ " (I.Bounds d (addNat d (lenTys ts))) t -> " ++ paramFn sort ++ " d (idVarsPrefix d ts) t :~: " ++ iterFn sort ++ " d ts t"
                    , entry ++ " d ts _ ac (I.Image" ++ sort ++ " (Is t) Refl) = " ++ fn ++ " d ts t ac\n"
                    ]
            | otherwise = []
        body = case lookup sort listElem of
            Just el ->
                [ fn ++ " d ts [] _ = case iterDistNil" ++ sort ++ " d ts of\n    Refl -> Refl"
                , fn ++ " d ts (x : xs) ac = " ++ nestRefl ["scopedIter" ++ el ++ " d ts x ac", fn ++ " d ts xs ac", "iterDistCons" ++ sort ++ " d ts (I.forget" ++ el ++ " x) (I.forget" ++ sort ++ " xs)"]
                ]
            Nothing -> varLine ++ map ctorLine (ctorsOf sort)
        varLine = case sort of
            "Ty" -> [fn ++ " d ts (I.TVar i) ac = substParamsEqIterVar d ts (finToNat i) ac (I.finiteBound i)"]
            "Co" -> [fn ++ " d ts (I.CoVar i) _ = substParamsEqIterCoVar d ts (finToNat i) (I.finiteBound i)"]
            "RCo" -> [fn ++ " d ts (I.RCoVar i) _ = substParamsEqIterRCoVar d ts (finToNat i) (I.finiteBound i)"]
            "E" -> [fn ++ " d ts (I.EVar i) _ = substParamsEqIterEVar d ts (finToNat i) (I.finiteBound i)"]
            _ -> []
        ctorLine (ctor, fields) =
            let args = ["x" ++ show k | k <- [0 .. length fields - 1]]
                fieldCalls =
                    [ "scopedIter" ++ fs ++ " " ++ lookupErr "d" "d" (underBinders depth) ++ " ts " ++ x ++ " ac"
                    | (x, (fs, depth)) <- zip args fields
                    , not (isStatic fs)
                    ]
                projection =
                    [ if isStatic fs then x else "(I.forget" ++ fs ++ " " ++ x ++ ")"
                    | (x, (fs, _)) <- zip args fields
                    ]
                canon = if null fieldCalls then "_" else "ac"
                distCall = unwords (("iterDist" ++ ctor ++ " d ts") : projection)
                pat = conApp ("I." ++ ctor) args
             in fn ++ " d ts " ++ pat ++ " " ++ canon ++ " = " ++ nestRefl (fieldCalls ++ [distCall])

    wrappers =
        [ "-- | Top-level equivalence of 'substParamsKind' and 'iterSubstKind' on scoped kinds."
        , "substParamsEqIterKind :: foreach (ts :: List Ty) (k :: Kind) -> AllCanon ts -> I.ImageK (I.Bounds Zero (lenTys ts)) k -> substParamsKind ts k :~: iterSubstKind Zero ts k"
        , "substParamsEqIterKind ts k ac sc = substParamsEqIterK Zero ts k ac sc\n"
        , "-- | Top-level equivalence of 'substParams' and 'iterSubstTy' on scoped types."
        , "substParamsEqIterTy :: foreach (ts :: List Ty) (t :: Ty) -> AllCanon ts -> I.ImageTy (I.Bounds Zero (lenTys ts)) t -> substParams ts t :~: iterSubstTy Zero ts t"
        , "substParamsEqIterTy ts t ac sc = substParamsEqIterTyD Zero ts t ac sc\n"
        ]

prelude :: String
prelude =
    unlines
        [ "{-# LANGUAGE AllowAmbiguousTypes #-}"
        , "{-# LANGUAGE DependentTypes #-}"
        , "{-# LANGUAGE NoListTuplePuns #-}"
        , "{-# OPTIONS_GHC -Werror=incomplete-patterns #-}"
        , ""
        , "{- | Commutation lemmas for parameter substitution ('substParamsD') across"
        , "all syntax categories, and equivalence with iterated single-variable"
        , "substitution ('iterSubstTy') on finite syntax ('DHCore.Dep.Indexed')."
        , ""
        , "scripts/gen-dep.hs params generates this module from the table of"
        , "constructors."
        , "-}"
        , "module DHCore.Dep.Params ("
        , "    shiftCohRepl (..),"
        , "    shiftUR (..),"
        , "    shiftUnreflect (..),"
        , "    shiftUnreflects (..),"
        , "    substUnreflect (..),"
        , "    substUnreflects (..),"
        , "    shiftNthTy (..),"
        , "    substNthTy (..),"
        , "    shiftParamsKindU (..),"
        , "    shiftParamsU (..),"
        , "    shiftParamsListU (..),"
        , "    substParamsKindU (..),"
        , "    substParamsU (..),"
        , "    substParamsListU (..),"
        , "    substParamsInstDK (..),"
        , "    InsertList (..),"
        , "    insertListShift (..),"
        , "    insertNthTy (..),"
        , "    substParamsShiftKind (..),"
        , "    substParamsShiftTy (..),"
        , "    substParamsShiftTys (..),"
        , "    substParamsKindComp (..),"
        , "    substParamsComp (..),"
        , "    substParamsListComp (..),"
        , "    lenTys (..),"
        , "    AllCanon (..),"
        , "    substParamsEqIterKind (..),"
        , "    substParamsEqIterTy (..),"
        , "    shiftReplNCoh (..),"
        , "    addNatZeroR (..),"
        , "    addNatSuccR (..),"
        , ") where"
        , ""
        , "import DHCore.Arith"
        , "import DHCore.Dep.Lemmas"
        , "import DHCore.Dep.Reflect (shiftCohRepl (..), shiftCohEvidence (..), shiftReflect (..))"
        , "import qualified DHCore.Dep.Indexed as I"
        , "import DHCore.Dep.Sig (Is(..))"
        , "import Data.Fin.Dependent (finToNat(..))"
        , "import DHCore.Dep.Syntax"
        , "import DHCore.Type (shiftVar (..), thick (..))"
        , "import Data.Kind (Type)"
        , "import Data.Nat.Dependent (Nat (..))"
        , "import Data.Type.Equality ((:~:) (Refl))"
        , "import GHC.List (List)"
        , ""
        , "-- | Right unit of 'addNat'."
        , "addNatZeroR :: foreach (d :: Nat) -> addNat d Zero :~: d"
        , "addNatZeroR Zero = Refl"
        , "addNatZeroR (Succ d) = case addNatZeroR d of"
        , "    Refl -> Refl"
        , ""
        , "-- | Right successor law for 'addNat'."
        , "addNatSuccR :: foreach (d :: Nat) (n :: Nat) -> addNat d (Succ n) :~: Succ (addNat d n)"
        , "addNatSuccR Zero _ = Refl"
        , "addNatSuccR (Succ d) n = case addNatSuccR d n of"
        , "    Refl -> Refl"
        , ""
        , "-- | Length of a list of types."
        , "lenTys :: List Ty -> Nat"
        , "lenTys [] = Zero"
        , "lenTys (_ : ts) = Succ (lenTys ts)"
        , ""
        , "-- | Shifting preserves 'tagsTmTys'."
        , "tagsTmTysShift :: foreach (c :: Nat) (ts :: List Ty) -> tagsTmTys (shiftTys c ts) :~: tagsTmTys ts"
        , "tagsTmTysShift _ [] = Refl"
        , "tagsTmTysShift c (_ : ts) = case tagsTmTysShift c ts of"
        , "    Refl -> Refl"
        , ""
        , "-- | Substitution preserves 'tagsTmTys'."
        , "tagsTmTysSubst :: foreach (c :: Nat) (s :: Repl) (ts :: List Ty) -> tagsTmTys (substTys c s ts) :~: tagsTmTys ts"
        , "tagsTmTysSubst _ _ [] = Refl"
        , "tagsTmTysSubst c s (_ : ts) = case tagsTmTysSubst c s ts of"
        , "    Refl -> Refl"
        , ""
        , "-- | Parameter substitution preserves 'tagsTmTys'."
        , "tagsTmTysSubstParamsD :: foreach (d :: Nat) (ts :: List Ty) (fs :: List Ty) -> tagsTmTys (substParamsListD d ts fs) :~: tagsTmTys fs"
        , "tagsTmTysSubstParamsD _ _ [] = Refl"
        , "tagsTmTysSubstParamsD d ts (_ : fs) = case tagsTmTysSubstParamsD d ts fs of"
        , "    Refl -> Refl"
        , ""
        , "-- | Iterated shifting of a coherent replacement keeps it coherent."
        , "shiftReplNCoh ::"
        , "    foreach (n :: Nat) (k0 :: RArg) (e0 :: Expr) ->"
        , "    shiftReplN n (cohEvidence k0 e0) :~: cohEvidence (shiftEvidenceN n k0) (shiftEN n e0)"
        , "shiftReplNCoh Zero _ _ = Refl"
        , "shiftReplNCoh (Succ n) k0 e0 = case shiftReplNCoh n k0 e0 of"
        , "    Refl -> shiftCohEvidence Zero (shiftEvidenceN n k0) (shiftEN n e0)"
        , ""
        , "-- | A shift moves into the canonical expression of a type."
        , "shiftUnreflect :: foreach (c :: Nat) (t :: Ty) -> shiftE c (unreflect t) :~: unreflect (shiftTy c t)"
        , "shiftUnreflect _ (TVar _) = Refl"
        , "shiftUnreflect _ (TArr _ _ _) = Refl"
        , "shiftUnreflect _ (TAll _ _ _) = Refl"
        , "shiftUnreflect _ (TExists _ _ _) = Refl"
        , "shiftUnreflect _ (TPi _ _ _) = Refl"
        , "shiftUnreflect _ (TCoArr _ _ _) = Refl"
        , "shiftUnreflect _ (TCoArrR _ _ _) = Refl"
        , "shiftUnreflect _ (TCon _) = Refl"
        , "shiftUnreflect _ TMatchability = Refl"
        , "shiftUnreflect _ (TPrim _) = Refl"
        , "shiftUnreflect _ (THidden _) = Refl"
        , "shiftUnreflect _ (TFam _ _) = Refl"
        , "shiftUnreflect _ (TApp _ _) = Refl"
        , "shiftUnreflect _ (TCast _ _) = Refl"
        , "shiftUnreflect _ (TCo _) = Refl"
        , "shiftUnreflect c (TPro _ _ _ fs) = case tagsTmTysShift c fs of"
        , "    Refl -> case shiftUnreflects c fs of"
        , "        Refl -> Refl"
        , "shiftUnreflect _ (TTm _) = Refl"
        , ""
        , "-- | 'shiftUnreflect' on a list of types."
        , "shiftUnreflects :: foreach (c :: Nat) (ts :: List Ty) -> shiftEs c (unreflects ts) :~: unreflects (shiftTys c ts)"
        , "shiftUnreflects _ [] = Refl"
        , "shiftUnreflects c (t : ts) = case shiftUnreflect c t of"
        , "    Refl -> case shiftUnreflects c ts of"
        , "        Refl -> Refl"
        , ""
        , "-- | Shifting preserves canonical unreflection."
        , "shiftUR ::"
        , "    foreach (c :: Nat) (e0 :: Expr) ->"
        , "    unreflect (reflect e0) :~: e0 ->"
        , "    unreflect (reflect (shiftE c e0)) :~: shiftE c e0"
        , "shiftUR c e0 ur = case shiftReflect c e0 of"
        , "    Refl -> case shiftUnreflect c (reflect e0) of"
        , "        Refl -> case ur of"
        , "            Refl -> Refl"
        , ""
        , "-- | Variable case of 'substUnreflect'."
        , "unreflectVar ::"
        , "    foreach (k0 :: RArg) (e0 :: Expr) (m :: Maybe Nat) ->"
        , "    unreflect (reflect e0) :~: e0 ->"
        , "    substEVar (cohEvidence k0 e0) m :~: unreflect (substVar (cohEvidence k0 e0) m)"
        , "unreflectVar _ _ (Just _) _ = Refl"
        , "unreflectVar _ _ Nothing ur = case ur of"
        , "    Refl -> Refl"
        , ""
        , "-- | A coherent substitution moves into the canonical expression of a type."
        , "substUnreflect ::"
        , "    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (t :: Ty) ->"
        , "    unreflect (reflect e0) :~: e0 ->"
        , "    substE c (cohEvidence k0 e0) (unreflect t) :~: unreflect (substTy c (cohEvidence k0 e0) t)"
        , "substUnreflect c k0 e0 (TVar x) ur = unreflectVar k0 e0 (thick c x) ur"
        , "substUnreflect _ _ _ (TArr _ _ _) _ = Refl"
        , "substUnreflect _ _ _ (TAll _ _ _) _ = Refl"
        , "substUnreflect _ _ _ (TExists _ _ _) _ = Refl"
        , "substUnreflect _ _ _ (TPi _ _ _) _ = Refl"
        , "substUnreflect _ _ _ (TCoArr _ _ _) _ = Refl"
        , "substUnreflect _ _ _ (TCoArrR _ _ _) _ = Refl"
        , "substUnreflect _ _ _ (TCon _) _ = Refl"
        , "substUnreflect _ _ _ TMatchability _ = Refl"
        , "substUnreflect _ _ _ (TPrim _) _ = Refl"
        , "substUnreflect _ _ _ (THidden _) _ = Refl"
        , "substUnreflect _ _ _ (TFam _ _) _ = Refl"
        , "substUnreflect _ _ _ (TApp _ _) _ = Refl"
        , "substUnreflect _ _ _ (TCast _ _) _ = Refl"
        , "substUnreflect _ _ _ (TCo _) _ = Refl"
        , "substUnreflect c k0 e0 (TPro _ _ _ fs) ur = case tagsTmTysSubst c (cohEvidence k0 e0) fs of"
        , "    Refl -> case substUnreflects c k0 e0 fs ur of"
        , "        Refl -> Refl"
        , "substUnreflect _ _ _ (TTm _) _ = Refl"
        , ""
        , "-- | 'substUnreflect' on a list of types."
        , "substUnreflects ::"
        , "    foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) (ts :: List Ty) ->"
        , "    unreflect (reflect e0) :~: e0 ->"
        , "    substEs c (cohEvidence k0 e0) (unreflects ts) :~: unreflects (substTys c (cohEvidence k0 e0) ts)"
        , "substUnreflects _ _ _ [] _ = Refl"
        , "substUnreflects c k0 e0 (t : ts) ur = case substUnreflect c k0 e0 t ur of"
        , "    Refl -> case substUnreflects c k0 e0 ts ur of"
        , "        Refl -> Refl"
        , ""
        , "-- | A shift moves into 'nthTy'."
        , "shiftNthTy :: foreach (c :: Nat) (ts :: List Ty) (x :: Nat) -> shiftTy c (nthTy ts x) :~: nthTy (shiftTys c ts) x"
        , "shiftNthTy _ [] _ = Refl"
        , "shiftNthTy _ (_ : _) Zero = Refl"
        , "shiftNthTy c (_ : ts) (Succ x) = shiftNthTy c ts x"
        , ""
        , "-- | A substitution moves into 'nthTy'."
        , "substNthTy :: foreach (c :: Nat) (s :: Repl) (ts :: List Ty) (x :: Nat) -> substTy c s (nthTy ts x) :~: nthTy (substTys c s ts) x"
        , "substNthTy _ _ [] _ = Refl"
        , "substNthTy _ _ (_ : _) Zero = Refl"
        , "substNthTy c s (_ : ts) (Succ x) = substNthTy c s ts x"
        , ""
        ]
        ++ coercionVariables
            ( unlines
                [ "-- | Shifting above @d@ preserves '@below@'."
                , "shift@co@VarBelow :: foreach (d :: Nat) (c :: Nat) (x :: Nat) -> shift@co@ (addNat d c) (@below@ d x) :~: @below@ d x"
                , "shift@co@VarBelow Zero _ _ = Refl"
                , "shift@co@VarBelow (Succ _) _ Zero = Refl"
                , "shift@co@VarBelow (Succ d) c (Succ x) = shift@co@VarBelowStep d c x (ltNat x d) Refl"
                , ""
                , "shift@co@VarBelowStep ::"
                , "    foreach (d :: Nat) (c :: Nat) (x :: Nat) (b :: Bool) ->"
                , "    ltNat x d :~: b ->"
                , "    shift@co@ (Succ (addNat d c)) (@below@Flag b (Succ x)) :~: @below@Flag b (Succ x)"
                , "shift@co@VarBelowStep d c x True eq = case ltNatToLT x d eq of"
                , "    lt -> case shiftVarLt (addNat d c) x (ltLeTrans lt (leAddNat d c)) of"
                , "        Refl -> Refl"
                , "shift@co@VarBelowStep _ _ _ False _ = Refl"
                , ""
                ]
            )
        ++ unlines
            [ "-- | Extract 'LTNat' from @ltNat x d :~: True@."
            , "ltNatToLT :: foreach (x :: Nat) (d :: Nat) -> ltNat x d :~: True -> LTNat x d"
            , "ltNatToLT _ Zero eq = case eq of {}"
            , "ltNatToLT Zero (Succ _) Refl = ltZeroSucc"
            , "ltNatToLT (Succ x) (Succ d) eq = LESucc (ltNatToLT x d eq)"
            , ""
            , "-- | @d <= addNat d c@."
            , "leAddNat :: foreach (d :: Nat) (c :: Nat) -> LE d (addNat d c)"
            , "leAddNat Zero _ = LEZero"
            , "leAddNat (Succ d) c = LESucc (leAddNat d c)"
            , ""
            ]
        ++ coercionVariables
            ( unlines
                [ "-- | Substituting above @d@ preserves '@below@'."
                , "subst@co@VarBelow :: foreach (d :: Nat) (c :: Nat) (s :: Repl) (x :: Nat) -> subst@co@ (addNat d c) s (@below@ d x) :~: @below@ d x"
                , "subst@co@VarBelow Zero _ _ _ = Refl"
                , "subst@co@VarBelow (Succ _) _ _ Zero = Refl"
                , "subst@co@VarBelow (Succ d) c s (Succ x) = subst@co@VarBelowStep d c s x (ltNat x d) Refl"
                , ""
                , "subst@co@VarBelowStep ::"
                , "    foreach (d :: Nat) (c :: Nat) (s :: Repl) (x :: Nat) (b :: Bool) ->"
                , "    ltNat x d :~: b ->"
                , "    subst@co@ (Succ (addNat d c)) s (@below@Flag b (Succ x)) :~: @below@Flag b (Succ x)"
                , "subst@co@VarBelowStep d c _ x True eq = case ltNatToLT x d eq of"
                , "    lt -> case thickLt (addNat d c) x (ltLeTrans lt (leAddNat d c)) of"
                , "        Refl -> Refl"
                , "subst@co@VarBelowStep _ _ _ _ False _ = Refl"
                , ""
                , "-- | Substituting closed reflexive junk at @d@ decrements '@below@' from @Succ d@ to @d@."
                , "subst@co@VarBelowDec ::"
                , "    foreach (d :: Nat) (e0 :: Expr) (x :: Nat) ->"
                , "    subst@co@ d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (@below@ (Succ d) x) :~: @below@ d x"
                , "subst@co@VarBelowDec Zero _ Zero = Refl"
                , "subst@co@VarBelowDec Zero _ (Succ _) = Refl"
                , "subst@co@VarBelowDec (Succ _) _ Zero = Refl"
                , "subst@co@VarBelowDec (Succ d) e0 (Succ x) = subst@co@VarBelowDecStep d e0 x (ltNat x d) (ltNat x (Succ d)) Refl Refl"
                , ""
                , "subst@co@VarBelowDecStep ::"
                , "    foreach (d :: Nat) (e0 :: Expr) (x :: Nat) (b1 :: Bool) (b2 :: Bool) ->"
                , "    ltNat x d :~: b1 ->"
                , "    ltNat x (Succ d) :~: b2 ->"
                , "    subst@co@ (Succ d) (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (@below@Flag b2 (Succ x))"
                , "        :~: @below@Flag b1 (Succ x)"
                , "subst@co@VarBelowDecStep d _ x True True eq1 _ = case ltNatToLT x d eq1 of"
                , "    lt -> case thickLt d x lt of"
                , "        Refl -> Refl"
                , "subst@co@VarBelowDecStep d _ x False True eq1 eq2 = case ltNatEq d x eq1 eq2 of"
                , "    Refl -> case thickEq x of"
                , "        Refl -> Refl"
                , "subst@co@VarBelowDecStep _ _ _ False False _ _ = Refl"
                , "subst@co@VarBelowDecStep d _ x True False eq1 eq2 = case ltNatTrue x (Succ d) (ltSuccR (ltNatToLT x d eq1)) of"
                , "    eqT -> case eqT of"
                , "        Refl -> case eq2 of {}"
                , ""
                ]
            )
        ++ unlines
            [ "-- | @x < d@ implies @ltNat x d = True@."
            , "ltNatTrue :: foreach (x :: Nat) (d :: Nat) -> LTNat x d -> ltNat x d :~: True"
            , "ltNatTrue _ Zero lt = case lt of {}"
            , "ltNatTrue Zero (Succ _) _ = Refl"
            , "ltNatTrue (Succ x) (Succ d) lt = ltNatTrue x d (invLTSucc lt)"
            , ""
            , "-- | @not (x < d)@ and @x < Succ d@ imply @x = d@."
            , "ltNatEq :: foreach (d :: Nat) (x :: Nat) -> ltNat x d :~: False -> ltNat x (Succ d) :~: True -> x :~: d"
            , "ltNatEq Zero Zero _ _ = Refl"
            , "ltNatEq Zero (Succ _) _ eq2 = case eq2 of {}"
            , "ltNatEq (Succ _) Zero eq1 _ = case eq1 of {}"
            , "ltNatEq (Succ d) (Succ x) eq1 eq2 = case ltNatEq d x eq1 eq2 of"
            , "    Refl -> Refl"
            , ""
            ]
        ++ coercionVariables
            ( unlines
                [ "-- | Shifting an index above @d@ does not affect '@below@'."
                , "@below@Shift :: foreach (d :: Nat) (c :: Nat) (x :: Nat) -> @below@ d (shiftVar (addNat d c) x) :~: @below@ d x"
                , "@below@Shift Zero _ _ = Refl"
                , "@below@Shift (Succ _) _ Zero = Refl"
                , "@below@Shift (Succ d) c (Succ x) = @below@ShiftStep d c x (ltNat x d) Refl"
                , ""
                , "@below@ShiftStep ::"
                , "    foreach (d :: Nat) (c :: Nat) (x :: Nat) (b :: Bool) ->"
                , "    ltNat x d :~: b ->"
                , "    @below@Flag (ltNat (shiftVar (addNat d c) x) d) (Succ (shiftVar (addNat d c) x)) :~: @below@Flag b (Succ x)"
                , "@below@ShiftStep d c x True eq = case ltNatToLT x d eq of"
                , "    lt -> case shiftVarLt (addNat d c) x (ltLeTrans lt (leAddNat d c)) of"
                , "        Refl -> case eq of"
                , "            Refl -> Refl"
                , "@below@ShiftStep d c x False eq = case dich (addNat d c) x of"
                , "    DichGt lt -> case shiftVarLt (addNat d c) x lt of"
                , "        Refl -> case eq of"
                , "            Refl -> Refl"
                , "    DichLe ge -> case shiftVarGe (addNat d c) x ge of"
                , "        Refl -> case ltNatGeFalse (Succ x) d (leSuccR (leTrans (leAddNat d c) ge)) of"
                , "            Refl -> Refl"
                , ""
                ]
            )
        ++ unlines
            [ "-- | @d <= x@ implies @ltNat x d = False@."
            , "ltNatGeFalse :: foreach (x :: Nat) (d :: Nat) -> LE d x -> ltNat x d :~: False"
            , "ltNatGeFalse _ Zero _ = Refl"
            , "ltNatGeFalse Zero (Succ _) le = case le of {}"
            , "ltNatGeFalse (Succ x) (Succ d) (LESucc le) = ltNatGeFalse x d le"
            , ""
            ]
        ++ coercionVariables
            ( unlines
                [ "-- | Shifting at @c <= d@ commutes with '@below@' while incrementing @d@."
                , "shift@co@VarBelowLe ::"
                , "    foreach (c :: Nat) (d :: Nat) ->"
                , "    LE c d ->"
                , "    foreach (x :: Nat) ->"
                , "    shift@co@ c (@below@ d x) :~: @below@ (Succ d) (shiftVar c x)"
                , "shift@co@VarBelowLe Zero d _ x = shift@co@VarBelowZero d x (ltNat x d) Refl"
                , "shift@co@VarBelowLe (Succ _) Zero le _ = case le of {}"
                , "shift@co@VarBelowLe (Succ _) (Succ _) _ Zero = Refl"
                , "shift@co@VarBelowLe (Succ c) (Succ d) (LESucc le) (Succ x) ="
                , "    shift@co@VarBelowLeStep c d le x (ltNat x d) Refl"
                , ""
                , "shift@co@VarBelowZero ::"
                , "    foreach (d :: Nat) (x :: Nat) (b :: Bool) ->"
                , "    ltNat x d :~: b ->"
                , "    shift@co@ Zero (@below@Flag b x) :~: @below@Flag b (Succ x)"
                , "shift@co@VarBelowZero _ _ True _ = Refl"
                , "shift@co@VarBelowZero _ _ False _ = Refl"
                , ""
                , "shift@co@VarBelowLeStep ::"
                , "    foreach (c :: Nat) (d :: Nat) ->"
                , "    LE c d ->"
                , "    foreach (x :: Nat) (b :: Bool) ->"
                , "    ltNat x d :~: b ->"
                , "    shift@co@ (Succ c) (@below@Flag b (Succ x)) :~: @below@Flag (ltNat (shiftVar c x) (Succ d)) (Succ (shiftVar c x))"
                , "shift@co@VarBelowLeStep c d le x True eq = case ltNatToLT x d eq of"
                , "    lt -> case shiftVarLtBound c d le x lt of"
                , "        lt' -> case ltNatTrue (shiftVar c x) (Succ d) lt' of"
                , "            Refl -> Refl"
                , "shift@co@VarBelowLeStep c d le x False eq = case dich c x of"
                , "    DichGt lt -> case shiftVarLt c x lt of"
                , "        Refl -> case ltNatTrue x d (ltLeTrans lt le) of"
                , "            eqT -> case eqT of"
                , "                Refl -> case eq of {}"
                , "    DichLe ge -> case shiftVarGe c x ge of"
                , "        Refl -> case eq of"
                , "            Refl -> Refl"
                , ""
                ]
            )
        ++ unlines
            [ "shiftVarLtBound :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (x :: Nat) -> LTNat x d -> LTNat (shiftVar c x) (Succ d)"
            , "shiftVarLtBound c _ _ x lt = case dich c x of"
            , "    DichGt ltc -> case shiftVarLt c x ltc of"
            , "        Refl -> ltSuccR lt"
            , "    DichLe ge -> case shiftVarGe c x ge of"
            , "        Refl -> LESucc lt"
            , ""
            ]
        ++ coercionVariables
            ( unlines
                [ "-- | 'substParams@co@D' is idempotent on '@below@'."
                , "@below@Idem :: foreach (d :: Nat) (ts :: List Ty) (x :: Nat) -> substParams@co@D d ts (@below@ d x) :~: @below@ d x"
                , "@below@Idem d ts x = @below@IdemStep d ts x (ltNat x d) Refl"
                , ""
                , "@below@IdemStep ::"
                , "    foreach (d :: Nat) (ts :: List Ty) (x :: Nat) (b :: Bool) ->"
                , "    ltNat x d :~: b ->"
                , "    substParams@co@D d ts (@below@Flag b x) :~: @below@Flag b x"
                , "@below@IdemStep d _ x True eq = case eq of"
                , "    Refl -> Refl"
                , "@below@IdemStep _ _ _ False _ = Refl"
                , ""
                ]
            )
        ++ unlines
            [ "-- | Insertion of one type @u@ at position @c@ in a parameter list."
            , "type InsertList :: Nat -> Ty -> List Ty -> List Ty -> Type"
            , "data InsertList c u ts ts' where"
            , "    InsLZ :: InsertList Zero u ts (u : ts)"
            , "    InsLS :: InsertList c u ts ts' -> InsertList (Succ c) u (t : ts) (t : ts')"
            , ""
            , "-- | Shifting preserves 'InsertList'."
            , "insertListShift ::"
            , "    foreach (c :: Nat) (u :: Ty) (ts :: List Ty) (ts' :: List Ty) ->"
            , "    InsertList c u ts ts' ->"
            , "    InsertList c (shiftTy Zero u) (shiftTys Zero ts) (shiftTys Zero ts')"
            , "insertListShift Zero _ _ _ InsLZ = InsLZ"
            , "insertListShift (Succ c) u (_ : ts) (_ : ts') (InsLS ins) = InsLS (insertListShift c u ts ts' ins)"
            , ""
            , "-- | Looking up a shifted index in an inserted list returns the original entry."
            , "insertNthTy ::"
            , "    foreach (c :: Nat) (ts :: List Ty) (ts' :: List Ty) (x :: Nat) ->"
            , "    InsertList c u ts ts' ->"
            , "    nthTy ts' (shiftVar c x) :~: nthTy ts x"
            , "insertNthTy Zero _ _ _ InsLZ = Refl"
            , "insertNthTy (Succ _) (_ : _) (_ : _) Zero (InsLS _) = Refl"
            , "insertNthTy (Succ c) (_ : ts) (_ : ts') (Succ x) (InsLS ins) = insertNthTy c ts ts' x ins"
            , ""
            , "-- | Retained copy of a type list."
            , "type IsList :: List Ty -> Type"
            , "data IsList ts where"
            , "    IsList :: foreach (ts :: List Ty) -> IsList ts"
            , ""
            , "-- | Extension of a parameter list by shifting at @c@ and inserting @TVar c@."
            , "type ShiftIns :: Nat -> List Ty -> List Ty -> Type"
            , "data ShiftIns c ts ts' where"
            , "    SIZ :: ShiftIns Zero ts (TVar Zero : shiftTys Zero ts)"
            , "    SIS ::"
            , "        IsList ts ->"
            , "        IsList ts' ->"
            , "        ShiftIns c ts ts' ->"
            , "        ShiftIns (Succ c) (TVar Zero : shiftTys Zero ts) (TVar Zero : shiftTys Zero ts')"
            , ""
            , "-- | Lookup law for 'ShiftIns'."
            , "shiftInsNth ::"
            , "    foreach (c :: Nat) (ts :: List Ty) (ts' :: List Ty) (x :: Nat) ->"
            , "    ShiftIns c ts ts' ->"
            , "    nthTy ts' (shiftVar c x) :~: shiftTy c (nthTy ts x)"
            , "shiftInsNth Zero ts _ x SIZ = case shiftNthTy Zero ts x of"
            , "    Refl -> Refl"
            , "shiftInsNth (Succ _) _ _ Zero (SIS _ _ _) = Refl"
            , "shiftInsNth (Succ c) _ _ (Succ x) (SIS (IsList ts) (IsList ts') si) ="
            , "    case shiftNthTy Zero ts' (shiftVar c x) of"
            , "        Refl -> case shiftInsNth c ts ts' x si of"
            , "            Refl -> case shiftNthTy Zero ts x of"
            , "                Refl -> case shiftShiftTy (LEZero :: LE Zero c) (nthTy ts x) of"
            , "                    Refl -> Refl"
            , ""
            , "-- | 'substParamsD' distributes over 'nthTy'."
            , "substParamsNthD ::"
            , "    foreach (d :: Nat) (ts :: List Ty) (us :: List Ty) (x :: Nat) ->"
            , "    substParamsD d ts (nthTy us x) :~: nthTy (substParamsListD d ts us) x"
            , "substParamsNthD _ _ [] _ = Refl"
            , "substParamsNthD _ _ (_ : _) Zero = Refl"
            , "substParamsNthD d ts (_ : us) (Succ x) = substParamsNthD d ts us x"
            , ""
            , "-- | 'substParamsED' commutes with 'unreflect'."
            , "substParamsUnreflectD ::"
            , "    foreach (d :: Nat) (ts :: List Ty) (u :: Ty) ->"
            , "    substParamsED d ts (unreflect u) :~: unreflect (substParamsD d ts u)"
            , "substParamsUnreflectD _ _ (TVar _) = Refl"
            , "substParamsUnreflectD _ _ (TArr _ _ _) = Refl"
            , "substParamsUnreflectD _ _ (TAll _ _ _) = Refl"
            , "substParamsUnreflectD _ _ (TExists _ _ _) = Refl"
            , "substParamsUnreflectD _ _ (TPi _ _ _) = Refl"
            , "substParamsUnreflectD _ _ (TCoArr _ _ _) = Refl"
            , "substParamsUnreflectD _ _ (TCoArrR _ _ _) = Refl"
            , "substParamsUnreflectD _ _ (TCon _) = Refl"
            , "substParamsUnreflectD _ _ TMatchability = Refl"
            , "substParamsUnreflectD _ _ (TPrim _) = Refl"
            , "substParamsUnreflectD _ _ (THidden _) = Refl"
            , "substParamsUnreflectD _ _ (TFam _ _) = Refl"
            , "substParamsUnreflectD _ _ (TApp _ _) = Refl"
            , "substParamsUnreflectD _ _ (TCast _ _) = Refl"
            , "substParamsUnreflectD _ _ (TCo _) = Refl"
            , "substParamsUnreflectD d ts (TPro _ _ _ fs) = case tagsTmTysSubstParamsD d ts fs of"
            , "    Refl -> case substParamsUnreflectsD d ts fs of"
            , "        Refl -> Refl"
            , "substParamsUnreflectD _ _ (TTm _) = Refl"
            , ""
            , "substParamsUnreflectsD ::"
            , "    foreach (d :: Nat) (ts :: List Ty) (fs :: List Ty) ->"
            , "    substParamsEsD d ts (unreflects fs) :~: unreflects (substParamsListD d ts fs)"
            , "substParamsUnreflectsD _ _ [] = Refl"
            , "substParamsUnreflectsD d ts (f : fs) = case substParamsUnreflectD d ts f of"
            , "    Refl -> case substParamsUnreflectsD d ts fs of"
            , "        Refl -> Refl"
            , ""
            , "-- | Every type in a parameter list is canonical (@reflect (unreflect t) = t@)."
            , "type AllCanon :: List Ty -> Type"
            , "data AllCanon ts where"
            , "    ACNil :: AllCanon []"
            , "    ACCons :: reflect (unreflect t) :~: t -> AllCanon ts -> AllCanon (t : ts)"
            , ""
            , "-- | 'iterSubstTy' above @Zero@ keeps @TVar Zero@."
            , "iterSubstVarZero :: foreach (c :: Nat) (ts :: List Ty) -> iterSubstTy (Succ c) ts (TVar Zero) :~: TVar Zero"
            , "iterSubstVarZero _ [] = Refl"
            , "iterSubstVarZero c (_ : ts) = case iterSubstVarZero (Succ c) ts of"
            , "    Refl -> Refl"
            , ""
            , "-- | 'iterSubstE' above @Zero@ keeps @EVar Zero@."
            , "iterSubstEVarZero :: foreach (c :: Nat) (ts :: List Ty) -> iterSubstE (Succ c) ts (EVar Zero) :~: EVar Zero"
            , "iterSubstEVarZero _ [] = Refl"
            , "iterSubstEVarZero c (_ : ts) = case iterSubstEVarZero (Succ c) ts of"
            , "    Refl -> Refl"
            , ""
            ]
        ++ coercionVariables
            ( unlines
                [ "-- | 'iterSubst@co@' at @d@ keeps any @@co@Var x@ with @x < d@."
                , "iterSubst@co@VarBelow :: foreach (d :: Nat) (ts :: List Ty) (x :: Nat) -> LTNat x d -> iterSubst@co@ d ts (@co@Var x) :~: @co@Var x"
                , "iterSubst@co@VarBelow _ [] _ _ = Refl"
                , "iterSubst@co@VarBelow d (_ : ts) x lt = case iterSubst@co@VarBelow (Succ d) ts x (ltSuccR lt) of"
                , "    Refl -> case thickLt d x lt of"
                , "        Refl -> Refl"
                , ""
                ]
            )
        ++ unlines
            [ "-- | 'iterSubstTy' commutes with @shiftTy Zero@."
            , "iterSubstShiftTy ::"
            , "    foreach (c :: Nat) (ts :: List Ty) (t :: Ty) ->"
            , "    iterSubstTy (Succ c) ts (shiftTy Zero t) :~: shiftTy Zero (iterSubstTy c ts t)"
            , "iterSubstShiftTy _ [] _ = Refl"
            , "iterSubstShiftTy c (u : ts) t = case iterSubstShiftTy (Succ c) ts t of"
            , "    Refl -> case shiftSubstTy Zero c LEZero (shiftReplN c (typeRepl u)) (iterSubstTy (Succ c) ts t) of"
            , "        Refl -> Refl"
            , ""
            , "-- | 'iterSubstE' commutes with @shiftE Zero@."
            , "iterSubstShiftE ::"
            , "    foreach (c :: Nat) (ts :: List Ty) (e :: Expr) ->"
            , "    iterSubstE (Succ c) ts (shiftE Zero e) :~: shiftE Zero (iterSubstE c ts e)"
            , "iterSubstShiftE _ [] _ = Refl"
            , "iterSubstShiftE c (u : ts) e = case iterSubstShiftE (Succ c) ts e of"
            , "    Refl -> case shiftSubstE Zero c LEZero (shiftReplN c (typeRepl u)) (iterSubstE (Succ c) ts e) of"
            , "        Refl -> Refl"
            , ""
            , "-- | Type-variable case of 'substParamsEqIter'."
            , "substParamsEqIterVar ::"
            , "    foreach (d :: Nat) (ts :: List Ty) (x :: Nat) ->"
            , "    AllCanon ts ->"
            , "    LTNat x (addNat d (lenTys ts)) ->"
            , "    nthTy (idVarsPrefix d ts) x :~: iterSubstTy d ts (TVar x)"
            , "substParamsEqIterVar Zero [] _ _ lt = case lt of {}"
            , "substParamsEqIterVar Zero (u : us) Zero (ACCons canon _) _ = case iterSubstVarZero Zero us of"
            , "    Refl -> case canon of"
            , "        Refl -> Refl"
            , "substParamsEqIterVar Zero (u : us) (Succ y) (ACCons _ ac) lt ="
            , "    case iterSubstShiftTy Zero us (TVar y) of"
            , "        Refl -> case substShiftTy Zero (typeRepl u) (iterSubstTy Zero us (TVar y)) of"
            , "            Refl -> substParamsEqIterVar Zero us y ac (invLTSucc lt)"
            , "substParamsEqIterVar (Succ d) ts Zero _ _ = case iterSubstVarZero d ts of"
            , "    Refl -> Refl"
            , "substParamsEqIterVar (Succ d) ts (Succ y) ac lt ="
            , "    case shiftNthTy Zero (idVarsPrefix d ts) y of"
            , "        Refl -> case iterSubstShiftTy d ts (TVar y) of"
            , "            Refl -> case substParamsEqIterVar d ts y ac (invLTSucc lt) of"
            , "                Refl -> Refl"
            , ""
            , "-- | Expression-variable case of 'substParamsEqIter'."
            , "substParamsEqIterEVar ::"
            , "    foreach (d :: Nat) (ts :: List Ty) (x :: Nat) ->"
            , "    LTNat x (addNat d (lenTys ts)) ->"
            , "    unreflect (nthTy (idVarsPrefix d ts) x) :~: iterSubstE d ts (EVar x)"
            , "substParamsEqIterEVar Zero [] _ lt = case lt of {}"
            , "substParamsEqIterEVar Zero (_ : us) Zero _ = case iterSubstEVarZero Zero us of"
            , "    Refl -> Refl"
            , "substParamsEqIterEVar Zero (u : us) (Succ y) lt ="
            , "    case iterSubstShiftE Zero us (EVar y) of"
            , "        Refl -> case substShiftE Zero (typeRepl u) (iterSubstE Zero us (EVar y)) of"
            , "            Refl -> substParamsEqIterEVar Zero us y (invLTSucc lt)"
            , "substParamsEqIterEVar (Succ d) ts Zero _ = case iterSubstEVarZero d ts of"
            , "    Refl -> Refl"
            , "substParamsEqIterEVar (Succ d) ts (Succ y) lt ="
            , "    case shiftNthTy Zero (idVarsPrefix d ts) y of"
            , "        Refl -> case shiftUnreflect Zero (nthTy (idVarsPrefix d ts) y) of"
            , "            Refl -> case iterSubstShiftE d ts (EVar y) of"
            , "                Refl -> case substParamsEqIterEVar d ts y (invLTSucc lt) of"
            , "                    Refl -> Refl"
            , ""
            ]
        ++ coercionVariables
            ( unlines
                [ "-- | Coercion-variable case of 'substParamsEqIter'."
                , "substParamsEqIter@co@Var ::"
                , "    foreach (d :: Nat) (ts :: List Ty) (x :: Nat) ->"
                , "    LTNat x d ->"
                , "    @below@ d x :~: iterSubst@co@ d ts (@co@Var x)"
                , "substParamsEqIter@co@Var d ts x lt = case ltNatTrue x d lt of"
                , "    Refl -> case iterSubst@co@VarBelow d ts x lt of"
                , "        Refl -> Refl"
                ]
            )
        ++ "\n"
