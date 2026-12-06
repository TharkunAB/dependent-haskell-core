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
        [ "shiftParamsD" ++ sort ++ " :: foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (t :: " ++ typeOf sort ++ ") -> " ++ shiftFn sort ++ " (addNat d c) (" ++ paramFn sort ++ " d ts t) :~: " ++ paramFn sort ++ " d (shiftArgs (addNat d c) ts) t"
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
            "Ty" -> ["shiftParamsDTy d c ts (TVar x) = shiftArgTyAt (addNat d c) ts x"]
            "Co" -> ["shiftParamsDCo d c ts (CoVar x) = shiftCoVarBelow d c ts x"]
            "RCo" -> ["shiftParamsDRCo d c ts (RCoVar x) = shiftRCoVarBelow d c ts x"]
            "E" -> ["shiftParamsDE d c ts (EVar x) = case shiftUnreflect (addNat d c) (argTy (argAt ts x)) of\n    Refl -> case shiftArgTyAt (addNat d c) ts x of\n        Refl -> Refl"]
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
                    [ fmt (underBinders lvl) "shiftShiftArgs (LEZero :: LE Zero (addNat {d} c)) {ts}"
                    | lvl <- [0 .. maxDepth fields - 1]
                    ]
                calls = prefix ++ fieldCalls
                px = conApp ctor pats
                hdr = if null calls then "_ _ _" else "d c ts"
             in "shiftParamsD" ++ sort ++ " " ++ hdr ++ " " ++ px ++ " = " ++ nestRefl calls
    wrappers =
        [ "-- | Top-level wrappers for 'shiftParamsD' with an environment of type entries."
        , "shiftParamsKindU :: foreach (c :: Nat) (ts :: List Ty) (k :: Kind) -> shiftKind c (substParamsKind ts k) :~: substParamsKind (shiftTys c ts) k"
        , "shiftParamsKindU c ts k = case shiftParamsDK Zero c (tyArgs ts) k of\n    Refl -> case shiftTyArgs c ts of\n        Refl -> Refl"
        , "shiftParamsU :: foreach (c :: Nat) (ts :: List Ty) (f :: Ty) -> shiftTy c (substParams ts f) :~: substParams (shiftTys c ts) f"
        , "shiftParamsU c ts f = case shiftParamsDTy Zero c (tyArgs ts) f of\n    Refl -> case shiftTyArgs c ts of\n        Refl -> Refl"
        , "shiftParamsListU :: foreach (c :: Nat) (ts :: List Ty) (us :: List Ty) -> shiftTys c (substParamsList ts us) :~: substParamsList (shiftTys c ts) us"
        , "shiftParamsListU c ts us = case shiftParamsDTys Zero c (tyArgs ts) us of\n    Refl -> case shiftTyArgs c ts of\n        Refl -> Refl\n"
        ]

genSubstParams :: String
genSubstParams =
    intercalate "\n" (concatMap perSort allSorts ++ wrappers)
  where
    perSort sort =
        [ "substParamsDU" ++ sort ++ " :: foreach (d :: Nat) (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) (t :: " ++ typeOf sort ++ ") -> " ++ substFn sort ++ " (addNat d c) (cohEvidence k0 e0) (" ++ paramFn sort ++ " d ts t) :~: " ++ paramFn sort ++ " d (substArgs (addNat d c) (cohEvidence k0 e0) ts) t"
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
            "Ty" -> ["substParamsDUTy d c k0 e0 _ ts (TVar x) = substArgTyAt (addNat d c) (cohEvidence k0 e0) ts x"]
            "Co" -> ["substParamsDUCo d c k0 e0 _ ts (CoVar x) = substCoVarBelow d c (cohEvidence k0 e0) ts x"]
            "RCo" -> ["substParamsDURCo d c k0 e0 _ ts (RCoVar x) = substRCoVarBelow d c (cohEvidence k0 e0) ts x"]
            "E" -> ["substParamsDUE d c k0 e0 ur ts (EVar x) = case substUnreflect (addNat d c) k0 e0 (argTy (argAt ts x)) ur of\n    Refl -> case substArgTyAt (addNat d c) (cohEvidence k0 e0) ts x of\n        Refl -> Refl"]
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
                              , fmt env "shiftSubstArgs Zero (addNat {d} c) LEZero (cohEvidence {k0} {e0}) {ts}"
                              ]
                        | lvl <- [0 .. maxDepth fields - 1]
                        ]
                calls = prefix ++ fieldCalls
                px = conApp ctor pats
                hdr = if null calls then "_ _ _ _ _ _" else "d c k0 e0 ur ts"
             in "substParamsDU" ++ sort ++ " " ++ hdr ++ " " ++ px ++ " = " ++ nestRefl calls
    wrappers =
        [ "-- | Top-level wrappers for 'substParamsDU' with an environment of type entries."
        , "substParamsKindU :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Ty) (k :: Kind) -> substKind c (cohEvidence k0 e0) (substParamsKind ts k) :~: substParamsKind (substTys c (cohEvidence k0 e0) ts) k"
        , "substParamsKindU c k0 e0 ur ts k = case substParamsDUK Zero c k0 e0 ur (tyArgs ts) k of\n    Refl -> case substTyArgs c (cohEvidence k0 e0) ts of\n        Refl -> Refl"
        , "substParamsU :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Ty) (f :: Ty) -> substTy c (cohEvidence k0 e0) (substParams ts f) :~: substParams (substTys c (cohEvidence k0 e0) ts) f"
        , "substParamsU c k0 e0 ur ts f = case substParamsDUTy Zero c k0 e0 ur (tyArgs ts) f of\n    Refl -> case substTyArgs c (cohEvidence k0 e0) ts of\n        Refl -> Refl"
        , "substParamsListU :: foreach (c :: Nat) (k0 :: RArg) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Ty) (us :: List Ty) -> substTys c (cohEvidence k0 e0) (substParamsList ts us) :~: substParamsList (substTys c (cohEvidence k0 e0) ts) us"
        , "substParamsListU c k0 e0 ur ts us = case substParamsDUTys Zero c k0 e0 ur (tyArgs ts) us of\n    Refl -> case substTyArgs c (cohEvidence k0 e0) ts of\n        Refl -> Refl\n"
        ]

genSubstParamsInst :: String
genSubstParamsInst = intercalate "\n" (concatMap perSort allSorts)
  where
    perSort sort =
        [ "substParamsInstD" ++ sort ++ " :: foreach (d :: Nat) (e0 :: Expr) -> unreflect (reflect e0) :~: e0 -> foreach (ts :: List Arg) -> argCo (argAt ts d) :~: " ++ unitCo ++ " -> foreach (t :: " ++ typeOf sort ++ ") -> " ++ substFn sort ++ " d (cohRepl " ++ unitCo ++ " e0) (" ++ paramFn sort ++ " (Succ d) ts t) :~: " ++ paramFn sort ++ " d (substArgs d (cohRepl " ++ unitCo ++ " e0) ts) t"
        ]
            ++ body
            ++ [""]
      where
        body = case lookup sort listElem of
            Just el ->
                [ "substParamsInstD" ++ sort ++ " _ _ _ _ _ [] = Refl"
                , "substParamsInstD" ++ sort ++ " d e0 ur ts te (a : as) = " ++ nestRefl ["substParamsInstD" ++ el ++ " d e0 ur ts te a", "substParamsInstD" ++ sort ++ " d e0 ur ts te as"]
                ]
            Nothing -> varLine ++ map ctorLine (ctorsOf sort)
        varLine = case sort of
            "Ty" -> ["substParamsInstDTy d e0 _ ts _ (TVar x) = substArgTyAt d (cohRepl " ++ unitCo ++ " e0) ts x"]
            "Co" -> ["substParamsInstDCo d e0 _ ts te (CoVar x) = substCoVarBelowDec d e0 ts x te"]
            "RCo" -> ["substParamsInstDRCo d e0 _ ts te (RCoVar x) = substRCoVarBelowDec d e0 ts x te"]
            "E" -> ["substParamsInstDE d e0 ur ts _ (EVar x) = case substUnreflect d (RANom " ++ unitCo ++ ") e0 (argTy (argAt ts x)) ur of\n    Refl -> case substArgTyAt d (cohRepl " ++ unitCo ++ " e0) ts x of\n        Refl -> Refl"]
            _ -> []
        ctorLine (ctor, fields) =
            let indexed = zip [0 :: Int ..] fields
                pats = [if isStatic fs then "_" else "a" ++ show k | (k, (fs, _)) <- indexed]
                fieldCalls =
                    [ "substParamsInstD" ++ fs ++ " " ++ fmt (underBinders b) "{d} {e0} {ur} {ts} {te}" ++ " a" ++ show k
                    | (k, (fs, b)) <- indexed
                    , not (isStatic fs)
                    ]
                prefix =
                    concat
                        [ let env = underBinders lvl
                           in [ fmt env ("shiftCohRepl Zero " ++ unitCo ++ " {e0}")
                              , fmt env ("shiftSubstArgs Zero {d} LEZero (cohRepl " ++ unitCo ++ " {e0}) {ts}")
                              ]
                        | lvl <- [0 .. maxDepth fields - 1]
                        ]
                calls = prefix ++ fieldCalls
                px = conApp ctor pats
                hdr = if null calls then "_ _ _ _ _" else "d e0 ur ts te"
             in "substParamsInstD" ++ sort ++ " " ++ hdr ++ " " ++ px ++ " = " ++ nestRefl calls

genSubstParamsShift :: String
genSubstParamsShift =
    intercalate "\n" (concatMap perSort allSorts ++ wrappers)
  where
    perSort sort =
        [ "substParamsShiftD" ++ sort ++ " :: foreach (d :: Nat) (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (t :: " ++ typeOf sort ++ ") -> InsertList (addNat d c) u ts ts' -> " ++ paramFn sort ++ " d ts' (" ++ shiftFn sort ++ " (addNat d c) t) :~: " ++ paramFn sort ++ " d ts t"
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
            "Ty" -> ["substParamsShiftDTy d c _ ts ts' (TVar x) ins = case insertArgAt (addNat d c) ts ts' x ins of\n    Refl -> Refl"]
            "Co" -> ["substParamsShiftDCo d c _ ts ts' (CoVar x) ins = coVarBelowShift d c ts ts' x ins"]
            "RCo" -> ["substParamsShiftDRCo d c _ ts ts' (RCoVar x) ins = rcoVarBelowShift d c ts ts' x ins"]
            "E" -> ["substParamsShiftDE d c _ ts ts' (EVar x) ins = case insertArgAt (addNat d c) ts ts' x ins of\n    Refl -> Refl"]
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
        [ "substParamsShiftKind :: foreach (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (k :: Kind) -> InsertList c u ts ts' -> substParamsKindD Zero ts' (shiftKind c k) :~: substParamsKindD Zero ts k"
        , "substParamsShiftKind c u ts ts' k ins = substParamsShiftDK Zero c u ts ts' k ins"
        , "substParamsShiftTy :: foreach (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (t :: Ty) -> InsertList c u ts ts' -> substParamsD Zero ts' (shiftTy c t) :~: substParamsD Zero ts t"
        , "substParamsShiftTy c u ts ts' t ins = substParamsShiftDTy Zero c u ts ts' t ins"
        , "substParamsShiftTys :: foreach (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) (us :: List Ty) -> InsertList c u ts ts' -> substParamsListD Zero ts' (shiftTys c us) :~: substParamsListD Zero ts us"
        , "substParamsShiftTys c u ts ts' us ins = substParamsShiftDTys Zero c u ts ts' us ins\n"
        ]

genShiftComp :: String
genShiftComp = intercalate "\n" (concatMap perSort allSorts ++ argLines)
  where
    argLines =
        [ "substParamsShiftCompDArg :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (ts :: List Arg) (ts' :: List Arg) (t :: Arg) -> ShiftIns c ts ts' -> substParamsArgD (Succ d) ts' (shiftArg c t) :~: shiftArg c (substParamsArgD d ts t)"
        , "substParamsShiftCompDArg c d le ts ts' (ArgTy a) si = case substParamsShiftCompDTy c d le ts ts' a si of\n    Refl -> Refl"
        , "substParamsShiftCompDArg c d le ts ts' (ArgCo a) si = case substParamsShiftCompDCo c d le ts ts' a si of\n    Refl -> Refl"
        , ""
        , "substParamsShiftCompDArgs :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (ts :: List Arg) (ts' :: List Arg) (t :: List Arg) -> ShiftIns c ts ts' -> substParamsArgsD (Succ d) ts' (shiftArgs c t) :~: shiftArgs c (substParamsArgsD d ts t)"
        , "substParamsShiftCompDArgs _ _ _ _ _ [] _ = Refl"
        , "substParamsShiftCompDArgs c d le ts ts' (a : as) si = case substParamsShiftCompDArg c d le ts ts' a si of\n    Refl -> case substParamsShiftCompDArgs c d le ts ts' as si of\n        Refl -> Refl"
        , ""
        ]
    perSort sort =
        [ "substParamsShiftCompD" ++ sort ++ " :: foreach (c :: Nat) (d :: Nat) -> LE c d -> foreach (ts :: List Arg) (ts' :: List Arg) (t :: " ++ typeOf sort ++ ") -> ShiftIns c ts ts' -> " ++ paramFn sort ++ " (Succ d) ts' (" ++ shiftFn sort ++ " c t) :~: " ++ shiftFn sort ++ " c (" ++ paramFn sort ++ " d ts t)"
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
            "Ty" -> ["substParamsShiftCompDTy c _ _ ts ts' (TVar x) si = case shiftInsArgAt c ts ts' x si of\n    Refl -> argTyShift c (argAt ts x)"]
            "Co" -> ["substParamsShiftCompDCo c d le ts ts' (CoVar x) si = case shiftCoVarBelowLe c d le ts ts' x si of\n    Refl -> Refl"]
            "RCo" -> ["substParamsShiftCompDRCo c d le ts ts' (RCoVar x) si = case shiftRCoVarBelowLe c d le ts ts' x si of\n    Refl -> Refl"]
            "E" -> ["substParamsShiftCompDE c _ _ ts ts' (EVar x) si = case shiftInsArgAt c ts ts' x si of\n    Refl -> case argTyShift c (argAt ts x) of\n        Refl -> case shiftUnreflect c (argTy (argAt ts x)) of\n            Refl -> Refl"]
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
        [ "substParamsCompD" ++ sort ++ " :: foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (t :: " ++ typeOf sort ++ ") -> " ++ paramFn sort ++ " d ts (" ++ paramFn sort ++ " d us t) :~: " ++ paramFn sort ++ " d (substParamsArgsD d ts us) t"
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
            "Ty" -> ["substParamsCompDTy d ts us (TVar x) = substParamsArgTyAt d ts us x"]
            "Co" -> ["substParamsCompDCo d ts us (CoVar x) = coVarBelowIdem d ts us x"]
            "RCo" -> ["substParamsCompDRCo d ts us (RCoVar x) = rcoVarBelowIdem d ts us x"]
            "E" -> ["substParamsCompDE d ts us (EVar x) = case substParamsUnreflectD d ts (argTy (argAt us x)) of\n    Refl -> case substParamsArgTyAt d ts us x of\n        Refl -> Refl"]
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
                    [ fmt (underBinders lvl) "substParamsShiftCompDArgs Zero {d} LEZero {ts} (ArgTy (TVar Zero) : shiftArgs Zero {ts}) {us} SIZ"
                    | lvl <- [0 .. maxDepth fields - 1]
                    ]
                calls = fieldCalls ++ suffix
                px = conApp ctor pats
                hdr = if null calls then "_ _ _" else "d ts us"
             in "substParamsCompD" ++ sort ++ " " ++ hdr ++ " " ++ px ++ " = " ++ nestRefl calls
    wrappers =
        [ "substParamsKindComp :: foreach (ts :: List Arg) (us :: List Arg) (k :: Kind) -> substParamsKindD Zero ts (substParamsKindD Zero us k) :~: substParamsKindD Zero (substParamsArgsD Zero ts us) k"
        , "substParamsKindComp ts us k = substParamsCompDK Zero ts us k"
        , "substParamsComp :: foreach (ts :: List Arg) (us :: List Arg) (f :: Ty) -> substParamsD Zero ts (substParamsD Zero us f) :~: substParamsD Zero (substParamsArgsD Zero ts us) f"
        , "substParamsComp ts us f = substParamsCompDTy Zero ts us f"
        , "substParamsListComp :: foreach (ts :: List Arg) (us :: List Arg) (vs :: List Ty) -> substParamsListD Zero ts (substParamsListD Zero us vs) :~: substParamsListD Zero (substParamsArgsD Zero ts us) vs"
        , "substParamsListComp ts us vs = substParamsCompDTys Zero ts us vs\n"
        ]

genEqIter :: String
genEqIter =
    intercalate "\n" (concatMap iterDistSort allSorts ++ concatMap scopedIterSort allSorts ++ wrappers)
  where
    iterDistSort sort = case lookup sort listElem of
        Just el ->
            [ "iterDistNil" ++ sort ++ " :: foreach (d :: Nat) (ts :: List Arg) -> " ++ it ++ " d ts [] :~: []"
            , "iterDistNil" ++ sort ++ " _ [] = Refl"
            , "iterDistNil" ++ sort ++ " d (_ : ts) = case iterDistNil" ++ sort ++ " (Succ d) ts of\n    Refl -> Refl\n"
            , "iterDistCons" ++ sort ++ " :: foreach (d :: Nat) (ts :: List Arg) (a :: " ++ typeOf el ++ ") (as :: " ++ typeOf sort ++ ") -> " ++ it ++ " d ts (a : as) :~: " ++ iterFn el ++ " d ts a : " ++ it ++ " d ts as"
            , "iterDistCons" ++ sort ++ " _ [] _ _ = Refl"
            , "iterDistCons" ++ sort ++ " d (_ : ts) a as = case iterDistCons" ++ sort ++ " (Succ d) ts a as of\n    Refl -> Refl\n"
            ]
        Nothing -> concatMap iterDistCtor (ctorsOf sort)
      where
        it = iterFn sort
        iterDistCtor (ctor, []) =
            [ "iterDist" ++ ctor ++ " :: foreach (d :: Nat) (ts :: List Arg) -> " ++ it ++ " d ts " ++ ctor ++ " :~: " ++ ctor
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
             in [ "iterDist" ++ ctor ++ " :: foreach (d :: Nat) (ts :: List Arg) " ++ unwords ftypes ++ " -> " ++ it ++ " d ts (" ++ ctor ++ " " ++ vList ++ ") :~: " ++ ctor ++ " " ++ unwords rhsArgs
                , "iterDist" ++ ctor ++ " _ [] " ++ wilds ++ " = Refl"
                , "iterDist" ++ ctor ++ " d (_ : ts) " ++ vList ++ " = case iterDist" ++ ctor ++ " (Succ d) ts " ++ vList ++ " of\n    Refl -> Refl\n"
                ]

    scope = "(I.Bounds (addNat d (lenArgs ts)) (addNat d (lenArgs ts)))"

    scopedIterSort sort =
        entryLines
            ++ [ fn ++ " :: foreach (d :: Nat) (ts :: List Arg) (t :: " ++ indexed ++ ") -> AllCanonArgs ts -> " ++ paramFn sort ++ " d (idVarsPrefix d ts) " ++ v ++ " :~: " ++ iterFn sort ++ " d ts " ++ v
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
                 in [ entry ++ " :: foreach (d :: Nat) (ts :: List Arg) (t :: " ++ raw ++ ") -> AllCanonArgs ts -> I.Image" ++ sort ++ " (I.Bounds (addNat d (lenArgs ts)) (addNat d (lenArgs ts))) t -> " ++ paramFn sort ++ " d (idVarsPrefix d ts) t :~: " ++ iterFn sort ++ " d ts t"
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
        [ "-- | Top-level equivalence of 'substParamsKindD' and 'iterSubstKind' on scoped kinds."
        , "substParamsEqIterKind :: foreach (ts :: List Arg) (k :: Kind) -> AllCanonArgs ts -> I.ImageK (I.Bounds (lenArgs ts) (lenArgs ts)) k -> substParamsKindD Zero ts k :~: iterSubstKind Zero ts k"
        , "substParamsEqIterKind ts k ac sc = substParamsEqIterK Zero ts k ac sc\n"
        , "-- | Top-level equivalence of 'substParamsD' and 'iterSubstTy' on scoped types."
        , "substParamsEqIterTy :: foreach (ts :: List Arg) (t :: Ty) -> AllCanonArgs ts -> I.ImageTy (I.Bounds (lenArgs ts) (lenArgs ts)) t -> substParamsD Zero ts t :~: iterSubstTy Zero ts t"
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
        , "    shiftArgTyAt (..),"
        , "    substArgTyAt (..),"
        , "    shiftArgCoAt (..),"
        , "    substArgCoAt (..),"
        , "    argCoTyArgs (..),"
        , "    shiftTyArgs (..),"
        , "    substTyArgs (..),"
        , "    shiftShiftArgs (..),"
        , "    shiftSubstArgs (..),"
        , "    substShiftArgs (..),"
        , "    shiftParamsDK (..),"
        , "    shiftParamsDTy (..),"
        , "    shiftParamsDTys (..),"
        , "    substParamsDUK (..),"
        , "    substParamsDUTy (..),"
        , "    substParamsDUTys (..),"
        , "    shiftParamsKindU (..),"
        , "    shiftParamsU (..),"
        , "    shiftParamsListU (..),"
        , "    substParamsKindU (..),"
        , "    substParamsU (..),"
        , "    substParamsListU (..),"
        , "    substParamsInstDK (..),"
        , "    InsertList (..),"
        , "    insertListShift (..),"
        , "    insertArgAt (..),"
        , "    substParamsShiftKind (..),"
        , "    substParamsShiftTy (..),"
        , "    substParamsShiftTys (..),"
        , "    substParamsKindComp (..),"
        , "    substParamsComp (..),"
        , "    substParamsListComp (..),"
        , "    lenTys (..),"
        , "    AllCanon (..),"
        , "    AllCanonArgs (..),"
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
        , "tagsTmTysSubstParamsD :: foreach (d :: Nat) (ts :: List Arg) (fs :: List Ty) -> tagsTmTys (substParamsListD d ts fs) :~: tagsTmTys fs"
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
        , "-- | A shift moves into the type of an entry."
        , "shiftArgTyAt :: foreach (c :: Nat) (ts :: List Arg) (x :: Nat) -> shiftTy c (argTy (argAt ts x)) :~: argTy (argAt (shiftArgs c ts) x)"
        , "shiftArgTyAt _ [] _ = Refl"
        , "shiftArgTyAt _ (ArgTy _ : _) Zero = Refl"
        , "shiftArgTyAt _ (ArgCo _ : _) Zero = Refl"
        , "shiftArgTyAt c (_ : ts) (Succ x) = shiftArgTyAt c ts x"
        , ""
        , "-- | A shift moves into the coercion of an entry."
        , "shiftArgCoAt :: foreach (c :: Nat) (ts :: List Arg) (x :: Nat) -> shiftCo c (argCo (argAt ts x)) :~: argCo (argAt (shiftArgs c ts) x)"
        , "shiftArgCoAt _ [] _ = Refl"
        , "shiftArgCoAt _ (ArgTy _ : _) Zero = Refl"
        , "shiftArgCoAt _ (ArgCo _ : _) Zero = Refl"
        , "shiftArgCoAt c (_ : ts) (Succ x) = shiftArgCoAt c ts x"
        , ""
        , "-- | A substitution moves into the type of an entry."
        , "substArgTyAt :: foreach (c :: Nat) (s :: Repl) (ts :: List Arg) (x :: Nat) -> substTy c s (argTy (argAt ts x)) :~: argTy (argAt (substArgs c s ts) x)"
        , "substArgTyAt _ _ [] _ = Refl"
        , "substArgTyAt _ _ (ArgTy _ : _) Zero = Refl"
        , "substArgTyAt _ _ (ArgCo _ : _) Zero = Refl"
        , "substArgTyAt c s (_ : ts) (Succ x) = substArgTyAt c s ts x"
        , ""
        , "-- | A substitution moves into the coercion of an entry."
        , "substArgCoAt :: foreach (c :: Nat) (s :: Repl) (ts :: List Arg) (x :: Nat) -> substCo c s (argCo (argAt ts x)) :~: argCo (argAt (substArgs c s ts) x)"
        , "substArgCoAt _ _ [] _ = Refl"
        , "substArgCoAt _ _ (ArgTy _ : _) Zero = Refl"
        , "substArgCoAt _ _ (ArgCo _ : _) Zero = Refl"
        , "substArgCoAt c s (_ : ts) (Succ x) = substArgCoAt c s ts x"
        , ""
        , "-- | A shift moves into the entry at a position."
        , "shiftArgAt :: foreach (c :: Nat) (ts :: List Arg) (x :: Nat) -> argAt (shiftArgs c ts) x :~: shiftArg c (argAt ts x)"
        , "shiftArgAt _ [] _ = Refl"
        , "shiftArgAt _ (_ : _) Zero = Refl"
        , "shiftArgAt c (_ : ts) (Succ x) = shiftArgAt c ts x"
        , ""
        , "-- | The type of a shifted entry."
        , "argTyShift :: foreach (c :: Nat) (a :: Arg) -> argTy (shiftArg c a) :~: shiftTy c (argTy a)"
        , "argTyShift _ (ArgTy _) = Refl"
        , "argTyShift _ (ArgCo _) = Refl"
        , ""
        , "-- | The coercion of a shifted entry."
        , "argCoShift :: foreach (c :: Nat) (a :: Arg) -> argCo (shiftArg c a) :~: shiftCo c (argCo a)"
        , "argCoShift _ (ArgTy _) = Refl"
        , "argCoShift _ (ArgCo _) = Refl"
        , ""
        , "-- | Shifting keeps a type entry at position @x@ a type entry."
        , "typeEntryShift :: foreach (ts :: List Arg) (x :: Nat) -> argCo (argAt ts x) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) -> argCo (argAt (shiftArgs Zero ts) x) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))"
        , "typeEntryShift ts x te = case shiftArgCoAt Zero ts x of"
        , "    Refl -> case te of"
        , "        Refl -> Refl"
        , ""
        , "-- | An environment of type entries has no coercion entry."
        , "argCoTyArgs :: foreach (ts :: List Ty) (x :: Nat) -> argCo (argAt (tyArgs ts) x) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero))))"
        , "argCoTyArgs [] _ = Refl"
        , "argCoTyArgs (_ : _) Zero = Refl"
        , "argCoTyArgs (_ : ts) (Succ x) = argCoTyArgs ts x"
        , ""
        , "-- | 'tyArgs' commutes with shifting."
        , "shiftTyArgs :: foreach (c :: Nat) (ts :: List Ty) -> shiftArgs c (tyArgs ts) :~: tyArgs (shiftTys c ts)"
        , "shiftTyArgs _ [] = Refl"
        , "shiftTyArgs c (_ : ts) = case shiftTyArgs c ts of"
        , "    Refl -> Refl"
        , ""
        , "-- | 'tyArgs' commutes with substitution."
        , "substTyArgs :: foreach (c :: Nat) (s :: Repl) (ts :: List Ty) -> substArgs c s (tyArgs ts) :~: tyArgs (substTys c s ts)"
        , "substTyArgs _ _ [] = Refl"
        , "substTyArgs c s (_ : ts) = case substTyArgs c s ts of"
        , "    Refl -> Refl"
        , ""
        , "-- | 'shiftShiftTy' on an entry."
        , "shiftShiftArg :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (a :: Arg) -> shiftArg (Succ c) (shiftArg i a) :~: shiftArg i (shiftArg c a)"
        , "shiftShiftArg le (ArgTy t) = case shiftShiftTy le t of"
        , "    Refl -> Refl"
        , "shiftShiftArg le (ArgCo co) = case shiftShiftCo le co of"
        , "    Refl -> Refl"
        , ""
        , "-- | 'shiftShiftArg' on each entry of a list."
        , "shiftShiftArgs :: forall (i :: Nat) (c :: Nat). LE i c -> foreach (ts :: List Arg) -> shiftArgs (Succ c) (shiftArgs i ts) :~: shiftArgs i (shiftArgs c ts)"
        , "shiftShiftArgs _ [] = Refl"
        , "shiftShiftArgs le (a : as) = case shiftShiftArg le a of"
        , "    Refl -> case shiftShiftArgs le as of"
        , "        Refl -> Refl"
        , ""
        , "-- | 'shiftSubstTy' on an entry."
        , "shiftSubstArg :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (a :: Arg) -> substArg (Succ c) (shiftRepl i s) (shiftArg i a) :~: shiftArg i (substArg c s a)"
        , "shiftSubstArg i c le s (ArgTy t) = case shiftSubstTy i c le s t of"
        , "    Refl -> Refl"
        , "shiftSubstArg i c le s (ArgCo co) = case shiftSubstCo i c le s co of"
        , "    Refl -> Refl"
        , ""
        , "-- | 'shiftSubstArg' on each entry of a list."
        , "shiftSubstArgs :: foreach (i :: Nat) (c :: Nat) -> LE i c -> foreach (s :: Repl) (ts :: List Arg) -> substArgs (Succ c) (shiftRepl i s) (shiftArgs i ts) :~: shiftArgs i (substArgs c s ts)"
        , "shiftSubstArgs _ _ _ _ [] = Refl"
        , "shiftSubstArgs i c le s (a : as) = case shiftSubstArg i c le s a of"
        , "    Refl -> case shiftSubstArgs i c le s as of"
        , "        Refl -> Refl"
        , ""
        , "-- | 'substShiftTy' on an entry."
        , "substShiftArg :: foreach (c :: Nat) (s :: Repl) (a :: Arg) -> substArg c s (shiftArg c a) :~: a"
        , "substShiftArg c s (ArgTy t) = case substShiftTy c s t of"
        , "    Refl -> Refl"
        , "substShiftArg c s (ArgCo co) = case substShiftCo c s co of"
        , "    Refl -> Refl"
        , ""
        , "-- | 'substShiftArg' on each entry of a list."
        , "substShiftArgs :: foreach (c :: Nat) (s :: Repl) (ts :: List Arg) -> substArgs c s (shiftArgs c ts) :~: ts"
        , "substShiftArgs _ _ [] = Refl"
        , "substShiftArgs c s (a : as) = case substShiftArg c s a of"
        , "    Refl -> case substShiftArgs c s as of"
        , "        Refl -> Refl"
        , ""
        ]
        ++ coercionVariables
            ( unlines
                [ "-- | A shift above @d@ moves into '@below@'."
                , "shift@co@VarBelow :: foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (x :: Nat) -> shift@co@ (addNat d c) (@below@ d ts x) :~: @below@ d (shiftArgs (addNat d c) ts) x"
                , "shift@co@VarBelow d c ts x = shift@co@VarBelowStep d c ts x (ltNat x d) Refl"
                , ""
                , "shift@co@VarBelowStep ::"
                , "    foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (x :: Nat) (b :: Bool) ->"
                , "    ltNat x d :~: b ->"
                , "    shift@co@ (addNat d c) (@below@Flag b ts x) :~: @below@Flag b (shiftArgs (addNat d c) ts) x"
                , "shift@co@VarBelowStep d c _ x True eq = case ltNatToLT x d eq of"
                , "    lt -> case shiftVarLt (addNat d c) x (ltLeTrans lt (leAddNat d c)) of"
                , "        Refl -> Refl"
                , "shift@co@VarBelowStep d c ts x False _ = case shiftArgCoAt (addNat d c) ts x of"
                , "    Refl -> Refl"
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
                [ "-- | A substitution above @d@ moves into '@below@'."
                , "subst@co@VarBelow :: foreach (d :: Nat) (c :: Nat) (s :: Repl) (ts :: List Arg) (x :: Nat) -> subst@co@ (addNat d c) s (@below@ d ts x) :~: @below@ d (substArgs (addNat d c) s ts) x"
                , "subst@co@VarBelow d c s ts x = subst@co@VarBelowStep d c s ts x (ltNat x d) Refl"
                , ""
                , "subst@co@VarBelowStep ::"
                , "    foreach (d :: Nat) (c :: Nat) (s :: Repl) (ts :: List Arg) (x :: Nat) (b :: Bool) ->"
                , "    ltNat x d :~: b ->"
                , "    subst@co@ (addNat d c) s (@below@Flag b ts x) :~: @below@Flag b (substArgs (addNat d c) s ts) x"
                , "subst@co@VarBelowStep d c _ _ x True eq = case ltNatToLT x d eq of"
                , "    lt -> case thickLt (addNat d c) x (ltLeTrans lt (leAddNat d c)) of"
                , "        Refl -> Refl"
                , "subst@co@VarBelowStep d c s ts x False _ = case substArgCoAt (addNat d c) s ts x of"
                , "    Refl -> Refl"
                , ""
                , "{- | Substituting closed reflexive junk at @d@ moves '@below@' from @Succ d@"
                , "to @d@, if the entry at @d@ is a type entry."
                , "-}"
                , "subst@co@VarBelowDec ::"
                , "    foreach (d :: Nat) (e0 :: Expr) (ts :: List Arg) (x :: Nat) ->"
                , "    argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) ->"
                , "    subst@co@ d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (@below@ (Succ d) ts x) :~: @below@ d (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) x"
                , "subst@co@VarBelowDec d e0 ts x te = subst@co@VarBelowDecStep d e0 ts x (ltNat x d) (ltNat x (Succ d)) Refl Refl te"
                , ""
                , "subst@co@VarBelowDecStep ::"
                , "    foreach (d :: Nat) (e0 :: Expr) (ts :: List Arg) (x :: Nat) (b1 :: Bool) (b2 :: Bool) ->"
                , "    ltNat x d :~: b1 ->"
                , "    ltNat x (Succ d) :~: b2 ->"
                , "    argCo (argAt ts d) :~: (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) ->"
                , "    subst@co@ d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) (@below@Flag b2 ts x)"
                , "        :~: @below@Flag b1 (substArgs d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts) x"
                , "subst@co@VarBelowDecStep d _ _ x True True eq1 _ _ = case ltNatToLT x d eq1 of"
                , "    lt -> case thickLt d x lt of"
                , "        Refl -> Refl"
                , "subst@co@VarBelowDecStep d e0 ts x False True eq1 eq2 te = case ltNatEq d x eq1 eq2 of"
                , "    Refl -> case thickEq x of"
                , "        Refl -> case substArgCoAt d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts x of"
                , "            Refl -> case te of"
                , "                Refl -> Refl"
                , "subst@co@VarBelowDecStep d e0 ts x False False _ _ _ = case substArgCoAt d (cohRepl (CoRefl (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))) e0) ts x of"
                , "    Refl -> Refl"
                , "subst@co@VarBelowDecStep d _ _ x True False eq1 eq2 _ = case ltNatTrue x (Succ d) (ltSuccR (ltNatToLT x d eq1)) of"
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
                [ "-- | Shifting an index above @d@ into an inserted environment does not affect '@below@'."
                , "@below@Shift ::"
                , "    foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->"
                , "    InsertList (addNat d c) u ts ts' ->"
                , "    @below@ d ts' (shiftVar (addNat d c) x) :~: @below@ d ts x"
                , "@below@Shift d c ts ts' x ins = @below@ShiftStep d c ts ts' x ins (ltNat x d) Refl"
                , ""
                , "@below@ShiftStep ::"
                , "    foreach (d :: Nat) (c :: Nat) (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->"
                , "    InsertList (addNat d c) u ts ts' ->"
                , "    foreach (b :: Bool) ->"
                , "    ltNat x d :~: b ->"
                , "    @below@Flag (ltNat (shiftVar (addNat d c) x) d) ts' (shiftVar (addNat d c) x) :~: @below@Flag b ts x"
                , "@below@ShiftStep d c _ _ x _ True eq = case ltNatToLT x d eq of"
                , "    lt -> case shiftVarLt (addNat d c) x (ltLeTrans lt (leAddNat d c)) of"
                , "        Refl -> case eq of"
                , "            Refl -> Refl"
                , "@below@ShiftStep d c ts ts' x ins False eq = case dich (addNat d c) x of"
                , "    DichGt lt -> case shiftVarLt (addNat d c) x lt of"
                , "        Refl -> case eq of"
                , "            Refl -> case insertArgAt (addNat d c) ts ts' x ins of"
                , "                Refl -> Refl"
                , "    DichLe ge -> case shiftVarGe (addNat d c) x ge of"
                , "        Refl -> case ltNatGeFalse (Succ x) d (leSuccR (leTrans (leAddNat d c) ge)) of"
                , "            Refl -> case insertArgAt (addNat d c) ts ts' x ins of"
                , "                Refl -> Refl"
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
                , "    foreach (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->"
                , "    ShiftIns c ts ts' ->"
                , "    shift@co@ c (@below@ d ts x) :~: @below@ (Succ d) ts' (shiftVar c x)"
                , "shift@co@VarBelowLe c d le ts ts' x si = shift@co@VarBelowLeStep c d le ts ts' x si (ltNat x d) Refl"
                , ""
                , "shift@co@VarBelowLeStep ::"
                , "    foreach (c :: Nat) (d :: Nat) ->"
                , "    LE c d ->"
                , "    foreach (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->"
                , "    ShiftIns c ts ts' ->"
                , "    foreach (b :: Bool) ->"
                , "    ltNat x d :~: b ->"
                , "    shift@co@ c (@below@Flag b ts x) :~: @below@Flag (ltNat (shiftVar c x) (Succ d)) ts' (shiftVar c x)"
                , "shift@co@VarBelowLeStep c d le _ _ x _ True eq = case ltNatToLT x d eq of"
                , "    lt -> case ltNatTrue (shiftVar c x) (Succ d) (shiftVarLtBound c d le x lt) of"
                , "        Refl -> Refl"
                , "shift@co@VarBelowLeStep c d le ts ts' x si False eq = case dich c x of"
                , "    DichGt lt -> case ltNatTrue x d (ltLeTrans lt le) of"
                , "        eqT -> case eqT of"
                , "            Refl -> case eq of {}"
                , "    DichLe ge -> case shiftVarGe c x ge of"
                , "        Refl -> case eq of"
                , "            Refl -> case shiftInsArgAt c ts ts' x si of"
                , "                Refl -> case argCoShift c (argAt ts x) of"
                , "                    Refl -> Refl"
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
                [ "-- | 'substParams@co@D' moves into '@below@'."
                , "@below@Idem :: foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (x :: Nat) -> substParams@co@D d ts (@below@ d us x) :~: @below@ d (substParamsArgsD d ts us) x"
                , "@below@Idem d ts us x = @below@IdemStep d ts us x (ltNat x d) Refl"
                , ""
                , "@below@IdemStep ::"
                , "    foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (x :: Nat) (b :: Bool) ->"
                , "    ltNat x d :~: b ->"
                , "    substParams@co@D d ts (@below@Flag b us x) :~: @below@Flag b (substParamsArgsD d ts us) x"
                , "@below@IdemStep _ _ _ _ True eq = case eq of"
                , "    Refl -> Refl"
                , "@below@IdemStep d ts us x False _ = case substParamsArgCoAt d ts us x of"
                , "    Refl -> Refl"
                , ""
                ]
            )
        ++ unlines
            [ "-- | Insertion of one entry @u@ at position @c@ in a parameter environment."
            , "type InsertList :: Nat -> Arg -> List Arg -> List Arg -> Type"
            , "data InsertList c u ts ts' where"
            , "    InsLZ :: InsertList Zero u ts (u : ts)"
            , "    InsLS :: InsertList c u ts ts' -> InsertList (Succ c) u (t : ts) (t : ts')"
            , ""
            , "-- | Shifting preserves 'InsertList'."
            , "insertListShift ::"
            , "    foreach (c :: Nat) (u :: Arg) (ts :: List Arg) (ts' :: List Arg) ->"
            , "    InsertList c u ts ts' ->"
            , "    InsertList c (shiftArg Zero u) (shiftArgs Zero ts) (shiftArgs Zero ts')"
            , "insertListShift Zero _ _ _ InsLZ = InsLZ"
            , "insertListShift (Succ c) u (_ : ts) (_ : ts') (InsLS ins) = InsLS (insertListShift c u ts ts' ins)"
            , ""
            , "-- | Looking up a shifted index in an inserted environment returns the original entry."
            , "insertArgAt ::"
            , "    foreach (c :: Nat) (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->"
            , "    InsertList c u ts ts' ->"
            , "    argAt ts' (shiftVar c x) :~: argAt ts x"
            , "insertArgAt Zero _ _ _ InsLZ = Refl"
            , "insertArgAt (Succ _) (_ : _) (_ : _) Zero (InsLS _) = Refl"
            , "insertArgAt (Succ c) (_ : ts) (_ : ts') (Succ x) (InsLS ins) = insertArgAt c ts ts' x ins"
            , ""
            , "-- | Retained copy of a parameter environment."
            , "type IsList :: List Arg -> Type"
            , "data IsList ts where"
            , "    IsList :: foreach (ts :: List Arg) -> IsList ts"
            , ""
            , "-- | Extension of a parameter environment by shifting at @c@ and inserting @TVar c@."
            , "type ShiftIns :: Nat -> List Arg -> List Arg -> Type"
            , "data ShiftIns c ts ts' where"
            , "    SIZ :: ShiftIns Zero ts (ArgTy (TVar Zero) : shiftArgs Zero ts)"
            , "    SIS ::"
            , "        IsList ts ->"
            , "        IsList ts' ->"
            , "        ShiftIns c ts ts' ->"
            , "        ShiftIns (Succ c) (ArgTy (TVar Zero) : shiftArgs Zero ts) (ArgTy (TVar Zero) : shiftArgs Zero ts')"
            , ""
            , "-- | Lookup law for 'ShiftIns'."
            , "shiftInsArgAt ::"
            , "    foreach (c :: Nat) (ts :: List Arg) (ts' :: List Arg) (x :: Nat) ->"
            , "    ShiftIns c ts ts' ->"
            , "    argAt ts' (shiftVar c x) :~: shiftArg c (argAt ts x)"
            , "shiftInsArgAt Zero ts _ x SIZ = shiftArgAt Zero ts x"
            , "shiftInsArgAt (Succ _) _ _ Zero (SIS _ _ _) = Refl"
            , "shiftInsArgAt (Succ c) _ _ (Succ x) (SIS (IsList ts) (IsList ts') si) ="
            , "    case shiftArgAt Zero ts' (shiftVar c x) of"
            , "        Refl -> case shiftInsArgAt c ts ts' x si of"
            , "            Refl -> case shiftArgAt Zero ts x of"
            , "                Refl -> case shiftShiftArg (LEZero :: LE Zero c) (argAt ts x) of"
            , "                    Refl -> Refl"
            , ""
            , "-- | 'substParamsD' moves into the type of an entry."
            , "substParamsArgTyAt ::"
            , "    foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (x :: Nat) ->"
            , "    substParamsD d ts (argTy (argAt us x)) :~: argTy (argAt (substParamsArgsD d ts us) x)"
            , "substParamsArgTyAt _ _ [] _ = Refl"
            , "substParamsArgTyAt _ _ (ArgTy _ : _) Zero = Refl"
            , "substParamsArgTyAt _ _ (ArgCo _ : _) Zero = Refl"
            , "substParamsArgTyAt d ts (_ : us) (Succ x) = substParamsArgTyAt d ts us x"
            , ""
            , "-- | 'substParamsCoD' moves into the coercion of an entry."
            , "substParamsArgCoAt ::"
            , "    foreach (d :: Nat) (ts :: List Arg) (us :: List Arg) (x :: Nat) ->"
            , "    substParamsCoD d ts (argCo (argAt us x)) :~: argCo (argAt (substParamsArgsD d ts us) x)"
            , "substParamsArgCoAt _ _ [] _ = Refl"
            , "substParamsArgCoAt _ _ (ArgTy _ : _) Zero = Refl"
            , "substParamsArgCoAt _ _ (ArgCo _ : _) Zero = Refl"
            , "substParamsArgCoAt d ts (_ : us) (Succ x) = substParamsArgCoAt d ts us x"
            , ""
            , "-- | 'substParamsED' commutes with 'unreflect'."
            , "substParamsUnreflectD ::"
            , "    foreach (d :: Nat) (ts :: List Arg) (u :: Ty) ->"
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
            , "    foreach (d :: Nat) (ts :: List Arg) (fs :: List Ty) ->"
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
            , "-- | Every type entry in a parameter environment is canonical (@reflect (unreflect t) = t@)."
            , "type AllCanonArgs :: List Arg -> Type"
            , "data AllCanonArgs ts where"
            , "    ACANil :: AllCanonArgs []"
            , "    ACATy :: reflect (unreflect t) :~: t -> AllCanonArgs ts -> AllCanonArgs (ArgTy t : ts)"
            , "    ACACo :: AllCanonArgs ts -> AllCanonArgs (ArgCo co : ts)"
            , ""
            , "-- | 'iterSubstTy' above @Zero@ keeps @TVar Zero@."
            , "iterSubstVarZero :: foreach (c :: Nat) (ts :: List Arg) -> iterSubstTy (Succ c) ts (TVar Zero) :~: TVar Zero"
            , "iterSubstVarZero _ [] = Refl"
            , "iterSubstVarZero c (_ : ts) = case iterSubstVarZero (Succ c) ts of"
            , "    Refl -> Refl"
            , ""
            , "-- | 'iterSubstE' above @Zero@ keeps @EVar Zero@."
            , "iterSubstEVarZero :: foreach (c :: Nat) (ts :: List Arg) -> iterSubstE (Succ c) ts (EVar Zero) :~: EVar Zero"
            , "iterSubstEVarZero _ [] = Refl"
            , "iterSubstEVarZero c (_ : ts) = case iterSubstEVarZero (Succ c) ts of"
            , "    Refl -> Refl"
            , ""
            ]
        ++ coercionVariables
            ( unlines
                [ "-- | 'iterSubst@co@' at @d@ keeps any @@co@Var x@ with @x < d@."
                , "iterSubst@co@VarBelow :: foreach (d :: Nat) (ts :: List Arg) (x :: Nat) -> LTNat x d -> iterSubst@co@ d ts (@co@Var x) :~: @co@Var x"
                , "iterSubst@co@VarBelow _ [] _ _ = Refl"
                , "iterSubst@co@VarBelow d (_ : ts) x lt = case iterSubst@co@VarBelow (Succ d) ts x (ltSuccR lt) of"
                , "    Refl -> case thickLt d x lt of"
                , "        Refl -> Refl"
                , ""
                , "-- | 'iterSubst@co@' commutes with @shift@co@ Zero@."
                , "iterSubstShift@co@ ::"
                , "    foreach (c :: Nat) (ts :: List Arg) (k :: @co@) ->"
                , "    iterSubst@co@ (Succ c) ts (shift@co@ Zero k) :~: shift@co@ Zero (iterSubst@co@ c ts k)"
                , "iterSubstShift@co@ _ [] _ = Refl"
                , "iterSubstShift@co@ c (u : ts) k = case iterSubstShift@co@ (Succ c) ts k of"
                , "    Refl -> case shiftSubst@co@ Zero c LEZero (shiftReplN c (argRepl u)) (iterSubst@co@ (Succ c) ts k) of"
                , "        Refl -> Refl"
                , ""
                , "-- | Shifting '@below@' at @Zero@ under one bound variable."
                , "@below@ShiftZero ::"
                , "    foreach (d :: Nat) (ts :: List Arg) (y :: Nat) ->"
                , "    @below@ (Succ d) (ArgTy (TVar Zero) : shiftArgs Zero ts) (Succ y) :~: shift@co@ Zero (@below@ d ts y)"
                , "@below@ShiftZero d ts y = @below@ShiftZeroStep d ts y (ltNat y d) Refl"
                , ""
                , "@below@ShiftZeroStep ::"
                , "    foreach (d :: Nat) (ts :: List Arg) (y :: Nat) (b :: Bool) ->"
                , "    ltNat y d :~: b ->"
                , "    @below@Flag b (ArgTy (TVar Zero) : shiftArgs Zero ts) (Succ y) :~: shift@co@ Zero (@below@Flag b ts y)"
                , "@below@ShiftZeroStep _ _ _ True _ = Refl"
                , "@below@ShiftZeroStep _ ts y False _ = case shiftArgCoAt Zero ts y of"
                , "    Refl -> Refl"
                , ""
                ]
            )
        ++ unlines
            [ "-- | 'iterSubstTy' commutes with @shiftTy Zero@."
            , "iterSubstShiftTy ::"
            , "    foreach (c :: Nat) (ts :: List Arg) (t :: Ty) ->"
            , "    iterSubstTy (Succ c) ts (shiftTy Zero t) :~: shiftTy Zero (iterSubstTy c ts t)"
            , "iterSubstShiftTy _ [] _ = Refl"
            , "iterSubstShiftTy c (u : ts) t = case iterSubstShiftTy (Succ c) ts t of"
            , "    Refl -> case shiftSubstTy Zero c LEZero (shiftReplN c (argRepl u)) (iterSubstTy (Succ c) ts t) of"
            , "        Refl -> Refl"
            , ""
            , "-- | 'iterSubstE' commutes with @shiftE Zero@."
            , "iterSubstShiftE ::"
            , "    foreach (c :: Nat) (ts :: List Arg) (e :: Expr) ->"
            , "    iterSubstE (Succ c) ts (shiftE Zero e) :~: shiftE Zero (iterSubstE c ts e)"
            , "iterSubstShiftE _ [] _ = Refl"
            , "iterSubstShiftE c (u : ts) e = case iterSubstShiftE (Succ c) ts e of"
            , "    Refl -> case shiftSubstE Zero c LEZero (shiftReplN c (argRepl u)) (iterSubstE (Succ c) ts e) of"
            , "        Refl -> Refl"
            , ""
            , "-- | Type-variable case of 'substParamsEqIter'."
            , "substParamsEqIterVar ::"
            , "    foreach (d :: Nat) (ts :: List Arg) (x :: Nat) ->"
            , "    AllCanonArgs ts ->"
            , "    LTNat x (addNat d (lenArgs ts)) ->"
            , "    argTy (argAt (idVarsPrefix d ts) x) :~: iterSubstTy d ts (TVar x)"
            , "substParamsEqIterVar Zero [] _ _ lt = case lt of {}"
            , "substParamsEqIterVar Zero (ArgTy u : us) Zero (ACATy canon _) _ = case iterSubstVarZero Zero us of"
            , "    Refl -> case canon of"
            , "        Refl -> Refl"
            , "substParamsEqIterVar Zero (ArgCo _ : us) Zero (ACACo _) _ = case iterSubstVarZero Zero us of"
            , "    Refl -> Refl"
            , "substParamsEqIterVar Zero (ArgTy u : us) (Succ y) (ACATy _ ac) lt ="
            , "    case iterSubstShiftTy Zero us (TVar y) of"
            , "        Refl -> case substShiftTy Zero (typeRepl u) (iterSubstTy Zero us (TVar y)) of"
            , "            Refl -> substParamsEqIterVar Zero us y ac (invLTSucc lt)"
            , "substParamsEqIterVar Zero (ArgCo co : us) (Succ y) (ACACo ac) lt ="
            , "    case iterSubstShiftTy Zero us (TVar y) of"
            , "        Refl -> case substShiftTy Zero (coerRepl co) (iterSubstTy Zero us (TVar y)) of"
            , "            Refl -> substParamsEqIterVar Zero us y ac (invLTSucc lt)"
            , "substParamsEqIterVar (Succ d) ts Zero _ _ = case iterSubstVarZero d ts of"
            , "    Refl -> Refl"
            , "substParamsEqIterVar (Succ d) ts (Succ y) ac lt ="
            , "    case shiftArgTyAt Zero (idVarsPrefix d ts) y of"
            , "        Refl -> case iterSubstShiftTy d ts (TVar y) of"
            , "            Refl -> case substParamsEqIterVar d ts y ac (invLTSucc lt) of"
            , "                Refl -> Refl"
            , ""
            , "-- | Expression-variable case of 'substParamsEqIter'."
            , "substParamsEqIterEVar ::"
            , "    foreach (d :: Nat) (ts :: List Arg) (x :: Nat) ->"
            , "    LTNat x (addNat d (lenArgs ts)) ->"
            , "    unreflect (argTy (argAt (idVarsPrefix d ts) x)) :~: iterSubstE d ts (EVar x)"
            , "substParamsEqIterEVar Zero [] _ lt = case lt of {}"
            , "substParamsEqIterEVar Zero (ArgTy _ : us) Zero _ = case iterSubstEVarZero Zero us of"
            , "    Refl -> Refl"
            , "substParamsEqIterEVar Zero (ArgCo _ : us) Zero _ = case iterSubstEVarZero Zero us of"
            , "    Refl -> Refl"
            , "substParamsEqIterEVar Zero (u : us) (Succ y) lt ="
            , "    case iterSubstShiftE Zero us (EVar y) of"
            , "        Refl -> case substShiftE Zero (argRepl u) (iterSubstE Zero us (EVar y)) of"
            , "            Refl -> substParamsEqIterEVar Zero us y (invLTSucc lt)"
            , "substParamsEqIterEVar (Succ d) ts Zero _ = case iterSubstEVarZero d ts of"
            , "    Refl -> Refl"
            , "substParamsEqIterEVar (Succ d) ts (Succ y) lt ="
            , "    case shiftArgTyAt Zero (idVarsPrefix d ts) y of"
            , "        Refl -> case shiftUnreflect Zero (argTy (argAt (idVarsPrefix d ts) y)) of"
            , "            Refl -> case iterSubstShiftE d ts (EVar y) of"
            , "                Refl -> case substParamsEqIterEVar d ts y (invLTSucc lt) of"
            , "                    Refl -> Refl"
            , ""
            ]
        ++ coercionVariables
            ( unlines
                [ "-- | Coercion-variable case of 'substParamsEqIter'."
                , "substParamsEqIter@co@Var ::"
                , "    foreach (d :: Nat) (ts :: List Arg) (x :: Nat) ->"
                , "    LTNat x (addNat d (lenArgs ts)) ->"
                , "    @below@ d (idVarsPrefix d ts) x :~: iterSubst@co@ d ts (@co@Var x)"
                , "substParamsEqIter@co@Var Zero [] _ lt = case lt of {}"
                , "substParamsEqIter@co@Var Zero (ArgTy _ : us) Zero _ = case iterSubst@co@VarBelow (Succ Zero) us Zero ltZeroSucc of"
                , "    Refl -> Refl"
                , "substParamsEqIter@co@Var Zero (ArgCo _ : us) Zero _ = case iterSubst@co@VarBelow (Succ Zero) us Zero ltZeroSucc of"
                , "    Refl -> Refl"
                , "substParamsEqIter@co@Var Zero (u : us) (Succ y) lt ="
                , "    case iterSubstShift@co@ Zero us (@co@Var y) of"
                , "        Refl -> case substShift@co@ Zero (argRepl u) (iterSubst@co@ Zero us (@co@Var y)) of"
                , "            Refl -> substParamsEqIter@co@Var Zero us y (invLTSucc lt)"
                , "substParamsEqIter@co@Var (Succ d) ts Zero _ = case iterSubst@co@VarBelow (Succ d) ts Zero ltZeroSucc of"
                , "    Refl -> Refl"
                , "substParamsEqIter@co@Var (Succ d) ts (Succ y) lt ="
                , "    case @below@ShiftZero d (idVarsPrefix d ts) y of"
                , "        Refl -> case iterSubstShift@co@ d ts (@co@Var y) of"
                , "            Refl -> case substParamsEqIter@co@Var d ts y (invLTSucc lt) of"
                , "                Refl -> Refl"
                ]
            )
        ++ "\n"
