{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Mutation and pretty-printing helpers for dependent Core expressions and
types. This module depends only on the kernel syntax and has no GHC API
dependency.
-}
module DHCoreHost.Mutate (
    isReflKernelKCo,
    isReflKernelCo,
    isReflKernelRCo,
    mutate,
    mutateLinear,
    prettyTy,
) where

import Control.Applicative ((<|>))
import DHCore.Dep.Prim (PrimTy (..), UnliftedRep (..), litType)
import DHCore.Dep.Syntax (
    Co (..),
    ConSpine (..),
    ExistsFlag (..),
    Expr (..),
    KCo (..),
    Kind (..),
    MatchFlag (..),
    RArg (..),
    RCo (..),
    RetVis (..),
    SizeSubEv (..),
    SubMultCo (..),
    TermMode (..),
    Ty (..),
    shiftE,
    shiftTy,
    tConSpine,
    unmatchableTy,
 )
import DHCoreHost.Prim (charLit, intLit)
import Data.Nat.Dependent (Nat (..), natToInt)

-- | Whether a kind coercion is structurally reflexive.
isReflKernelKCo :: [Nat] -> KCo -> Bool
isReflKernelKCo rvs kco = case kco of
    KCoRefl _ -> True
    KCoSym k -> isReflKernelKCo rvs k
    KCoTrans k1 k2 -> isReflKernelKCo rvs k1 && isReflKernelKCo rvs k2
    KCoTy c -> isReflKernelCo rvs c
    KCoFunK cm k1 k2 -> isReflKernelCo rvs cm && isReflKernelKCo rvs k1 && isReflKernelKCo (map Succ rvs) k2
    KCoCoFun e1 e2 kb -> isReflKernelCo rvs e1 && isReflKernelCo rvs e2 && isReflKernelKCo (map Succ rvs) kb
    KCoAllDom r -> isReflKernelRCo rvs r

{- | Whether a nominal coercion is structurally reflexive in the given set of
reflexive coercion variable indices (so flipping it with 'CoSym' preserves
its type).
-}
isReflKernelCo :: [Nat] -> Co -> Bool
isReflKernelCo rvs co = case co of
    CoRefl _ -> True
    CoVar x -> x `elem` rvs
    CoSym c -> isReflKernelCo rvs c
    CoTrans c1 c2 -> isReflKernelCo rvs c1 && isReflKernelCo rvs c2
    CoFamily _ _ _ _ -> False
    CoFamilyCong _ cs -> all (isReflKernelCo rvs) cs
    CoCon _ cs -> all (isReflKernelCo rvs) cs
    CoApp c1 c2 -> isReflKernelCo rvs c1 && isReflKernelCo rvs c2
    CoCApp c0 c1 c2 -> isReflKernelCo rvs c0 && c1 == c2
    CoAppL c -> isReflKernelCo rvs c
    CoAppR c -> isReflKernelCo rvs c
    CoPro _ _ _ cs -> all (isReflKernelCo rvs) cs
    CoCase _ r s cs -> all (isReflKernelCo rvs) (r : s : cs)
    CoCaseR _ i k1 k2 r s cs -> k1 == k2 && all (isReflKernelCo rvs) (i : r : s : cs)
    CoCall _ cs -> all (isReflKernelCo rvs) cs
    CoFunExt _ _ _ _ -> False
    CoMultMul c1 c2 -> isReflKernelCo rvs c1 && isReflKernelCo rvs c2
    CoSelMult c -> isReflKernelCo rvs c
    CoSelMultR r -> isReflKernelRCo rvs r
    CoSizeUp c -> isReflKernelCo rvs c
    CoSizeUpDom c -> isReflKernelCo rvs c
    CoSizeMax c1 c2 -> isReflKernelCo rvs c1 && isReflKernelCo rvs c2
    CoSizeFin c -> isReflKernelCo rvs c
    CoSizeFinDom c -> isReflKernelCo rvs c
    CoSizeLt _ c1 c2 -> isReflKernelCo rvs c1 && isReflKernelCo rvs c2
    CoSizeLe _ c1 c2 -> isReflKernelCo rvs c1 && isReflKernelCo rvs c2
    CoSizeOrdL c -> isReflKernelCo rvs c
    CoSizeOrdR c -> isReflKernelCo rvs c
    CoSizeSub c1 c2 -> isReflKernelCo rvs c1 && isReflKernelCo rvs c2
    CoSizeSubL c -> isReflKernelCo rvs c
    CoSizeSubR c -> isReflKernelCo rvs c
    CoDelayed _ c1 c2 -> isReflKernelCo rvs c1 && isReflKernelCo rvs c2
    CoDelayedSize r -> isReflKernelRCo rvs r
    CoDelayedFn r -> isReflKernelRCo rvs r
    CoSizeArr c1 c2 -> isReflKernelCo rvs c1 && isReflKernelCo rvs c2
    CoSizeArrDom r -> isReflKernelRCo rvs r
    CoSizeArrCod c -> isReflKernelCo rvs c
    CoArr _ _ cpi c1 c2 -> isReflKernelCo rvs cpi && isReflKernelCo rvs c1 && isReflKernelCo rvs c2
    CoAll _ _ _ c -> isReflKernelCo (map Succ rvs) c
    CoAllD _ cm k c -> isReflKernelCo rvs cm && isReflKernelKCo rvs k && isReflKernelCo (map Succ rvs) c
    CoExists _ c -> isReflKernelCo rvs c
    CoPi _ vl vr _ _ c -> vl == vr && isReflKernelCo (map Succ rvs) c
    CoPiD _ vl vr cpi c1 c2 -> vl == vr && isReflKernelCo rvs cpi && isReflKernelCo rvs c1 && isReflKernelCo (map Succ rvs) c2
    CoCoArr e1 e2 b -> isReflKernelCo rvs e1 && isReflKernelCo rvs e2 && isReflKernelCo (map Succ rvs) b
    CoPiDom c -> isReflKernelCo rvs c
    CoNth _ c -> isReflKernelCo rvs c
    CoDom c -> isReflKernelCo rvs c
    CoCod c -> isReflKernelCo rvs c
    CoInst c arg -> isReflKernelCo rvs c && isReflKernelCo rvs arg
    CoInstR c arg -> isReflKernelCo rvs c && isReflKernelCo rvs arg
    CoCoInst c c1 c2 -> isReflKernelCo rvs c && c1 == c2
    CoGRefl _ _ -> False
    CoGReflFun _ _ -> False
    CoKindDom k -> isReflKernelKCo rvs k
    CoTLam _ kco cb -> isReflKernelKCo rvs kco && isReflKernelCo (map Succ rvs) cb
    CoAbsurd dr c1 c2 -> isReflKernelCo rvs dr && c1 == c2
    _ -> False

{- | Whether a representational coercion is structurally reflexive (so flipping
it with 'RCoSym' preserves its type).
-}
isReflKernelRCo :: [Nat] -> RCo -> Bool
isReflKernelRCo rvs rco = case rco of
    RCoVar x -> x `elem` rvs
    RCoRefl _ -> True
    RCoSub c -> isReflKernelCo rvs c
    RCoSym c -> isReflKernelRCo rvs c
    RCoTrans c1 c2 -> isReflKernelRCo rvs c1 && isReflKernelRCo rvs c2
    RCoArr _ _ cpi c1 c2 -> isReflKernelCo rvs cpi && isReflKernelRCo rvs c1 && isReflKernelRCo rvs c2
    RCoAll _ _ _ c -> isReflKernelRCo (map Succ rvs) c
    RCoAllD _ cm k c -> isReflKernelCo rvs cm && isReflKernelKCo rvs k && isReflKernelRCo (map Succ rvs) c
    RCoExists _ c -> isReflKernelRCo rvs c
    RCoPi _ vl vr _ _ c -> vl == vr && isReflKernelRCo (map Succ rvs) c
    RCoPiD _ vl vr cpi c r -> vl == vr && isReflKernelCo rvs cpi && isReflKernelCo rvs c && isReflKernelRCo (map Succ rvs) r
    RCoCon _ rargs -> all isReflRArg rargs
    RCoApp r c -> isReflKernelRCo rvs r && isReflKernelCo rvs c
    RCoDom c -> isReflKernelRCo rvs c
    RCoCod c -> isReflKernelRCo rvs c
    RCoInst c _ -> isReflKernelRCo rvs c
    RCoInstK c _ -> isReflKernelRCo rvs c
    RCoInstArr c _ -> isReflKernelRCo rvs c
    RCoInstR c _ -> isReflKernelRCo rvs c
    RCoFunDom c -> isReflKernelRCo rvs c
    RCoFunInst c _ -> isReflKernelRCo rvs c
    RCoPiDom c -> isReflKernelRCo rvs c
    RCoSoloField c -> isReflKernelRCo rvs c
    RCoRCoArrL c -> isReflKernelRCo rvs c
    RCoRCoArrR c -> isReflKernelRCo rvs c
    RCoRCoInst c _ -> isReflKernelRCo rvs c
    RCoCoInst c _ -> isReflKernelRCo rvs c
    RCoSizeArr c r -> isReflKernelCo rvs c && isReflKernelRCo rvs r
    RCoSizeArrCod r -> isReflKernelRCo rvs r
    _ -> False
  where
    isReflRArg (RANom c) = isReflKernelCo rvs c
    isReflRArg (RARep c) = isReflKernelRCo rvs c
    isReflRArg (RAPhant t1 t2) = t1 == t2
    isReflRArg (RASizeOrd _) = True
    isReflRArg (RASizeSub _) = True

-- | Whether a directed sub-multiplicity coercion is structurally reflexive.
isReflKernelSubMultCo :: SubMultCo -> Bool
isReflKernelSubMultCo = \case
    SMCoRefl _ -> True
    SMCoOne _ _ w _ _ -> w == TMultOne
    SMCoArr _ _ _ sc1 sc2 -> isReflKernelSubMultCo sc1 && isReflKernelSubMultCo sc2
    SMCoAll _ _ _ sc -> isReflKernelSubMultCo sc
    SMCoPi _ _ _ _ sc -> isReflKernelSubMultCo sc
    SMCoTrans sc1 sc2 -> isReflKernelSubMultCo sc1 && isReflKernelSubMultCo sc2

{- | Change the first non-reflexive cast, coercion application or lambda, in
pre-order: a coercion becomes its symmetric coercion, and a lambda binder
type becomes @forall a. a@. Structurally reflexive coercions (including
coercion variables whose endpoints are equal) are passed over (their
symmetric coercions stay well typed). Any other cast in real Core is not
reflexive, so the change gives a type error.
-}
mutate :: Expr -> Maybe Expr
mutate = go []
  where
    go rvs expr = case expr of
        ECast e co
            | isReflKernelCo rvs co -> (\e' -> ECast e' co) <$> go rvs e
            | otherwise -> Just (ECast e (CoSym co))
        ECastR e rco
            | isReflKernelRCo rvs rco -> (\e' -> ECastR e' rco) <$> go rvs e
            | otherwise -> Just (ECastR e (RCoSym rco))
        ESubMult e sc
            | isReflKernelSubMultCo sc -> (\e' -> ESubMult e' sc) <$> go rvs e
            | otherwise -> ((\e' -> ESubMult e' sc) <$> go rvs e) <|> Just e
        ESizeOrdLam p b -> ESizeOrdLam p <$> go (map Succ rvs) b
        ESizeSubLam a b body -> ESizeSubLam a b <$> go (map Succ rvs) body
        ESizeOrdApp f ev -> (`ESizeOrdApp` ev) <$> go rvs f
        ESizeSubApp f ev -> (`ESizeSubApp` ev) <$> go rvs f
        EDelay s i fn e -> EDelay s i fn <$> go rvs e
        EForce j ev e -> EForce j ev <$> go rvs e
        ECoerceSize e ev -> case ev of
            SubRefl _ -> (`ECoerceSize` ev) <$> go rvs e
            _ -> ((`ECoerceSize` ev) <$> go rvs e) <|> Just e
        ECoApp f co
            | isReflKernelCo rvs co -> (\f' -> ECoApp f' co) <$> go rvs f
            | otherwise -> Just (ECoApp f (CoSym co))
        ECoAppR f co
            | isReflKernelRCo rvs co -> (\f' -> ECoAppR f' co) <$> go rvs f
            | otherwise -> Just (ECoAppR f (RCoSym co))
        ELam tm mp _ b -> Just (ELam tm mp (TAll ModeP unmatchableTy KType (TVar Zero)) b)
        EMatch _ -> Nothing
        EMultOne -> Nothing
        EMultMany -> Nothing
        EMultMul p q -> ((\p' -> EMultMul p' q) <$> go rvs p) <|> (EMultMul p <$> go rvs q)
        ESize0 -> Nothing
        ESizeUp e -> ESizeUp <$> go rvs e
        ESizeMax e1 e2 -> ((\e1' -> ESizeMax e1' e2) <$> go rvs e1) <|> (ESizeMax e1 <$> go rvs e2)
        ESizeFin e -> ESizeFin <$> go rvs e
        ESizeInfty -> Nothing
        EVar _ -> Nothing
        ELamR tm Specified mp a (ECoLam (TVar Zero) rhs body) ->
            ((\body' -> ELamR tm Specified mp a (ECoLam (TVar Zero) rhs body')) <$> go (map (Succ . Succ) rvs) body)
                <|> Just (ELamR tm Specified mp (TAll ModeP unmatchableTy KType (TVar Zero)) (ECoLam (TVar Zero) rhs body))
        ELamR tm vis mp _ b -> Just (ELamR tm vis mp (TAll ModeP unmatchableTy KType (TVar Zero)) b)
        EApp f e -> (\f' -> EApp f' e) <$> go rvs f <|> EApp f <$> go rvs e
        ETLam tm k b -> ETLam tm k <$> go (map Succ rvs) b
        ETApp e t -> (\e' -> ETApp e' t) <$> go rvs e
        ECoLam t1 t2 b ->
            let rvs' = if t1 == t2 then Zero : map Succ rvs else map Succ rvs
             in ECoLam t1 t2 <$> go rvs' b
        ECoLamR t1 t2 b ->
            let rvs' = if t1 == t2 then Zero : map Succ rvs else map Succ rvs
             in ECoLamR t1 t2 <$> go rvs' b
        ECon d i ts ord xs kos es -> ECon d i ts ord xs kos <$> mutateList rvs es
        ECaseMatch e r m u ->
            (\e' -> ECaseMatch e' r m u) <$> go rvs e
                <|> (\m' -> ECaseMatch e r m' u) <$> go rvs m
                <|> ECaseMatch e r m <$> go rvs u
        EIntAdd w a b ->
            (\a' -> EIntAdd w a' b) <$> go rvs a <|> EIntAdd w a <$> go rvs b
        ESolo field -> ESolo <$> go rvs field
        ECaseSolo p a ->
            (\p' -> ECaseSolo p' a) <$> go rvs p <|> ECaseSolo p <$> go rvs a
        ECaseLit e r keys arms def ->
            (\e' -> ECaseLit e' r keys arms def) <$> go rvs e
                <|> (\arms' -> ECaseLit e r keys arms' def) <$> mutateList (map Succ rvs) arms
                <|> ECaseLit e r keys arms <$> go (map Succ rvs) def
        ECase q e r alts -> (\e' -> ECase q e' r alts) <$> go rvs e <|> ECase q e r <$> mutateList rvs alts
        ECaseR q i e co r alts -> (\e' -> ECaseR q i e' co r alts) <$> go rvs e <|> ECaseR q i e co r <$> mutateList rvs alts
        EPack declared w e -> EPack declared w <$> go rvs e
        EUnpackCase schema p r arms ->
            (\p' -> EUnpackCase schema p' r arms) <$> go rvs p
                <|> EUnpackCase schema p r <$> mutateList (map Succ rvs) arms
        EUnpackNested schema p r arms ->
            (\p' -> EUnpackNested schema p' r arms) <$> go rvs p
                <|> EUnpackNested schema p r <$> mutateList (map (Succ . Succ) rvs) arms
        EUnpack q schema p r body ->
            (\p' -> EUnpack q schema p' r body) <$> go rvs p
                <|> EUnpack q schema p r <$> go (map (Succ . Succ) rvs) body
        EPrivateField{} -> Nothing
        EObservedCase schema orig cur r arms ->
            (EObservedCase schema orig cur r <$> mutateList (map (Succ . Succ) rvs) arms)
                <|> ((\q -> EObservedCase schema q q r arms) <$> go rvs orig)
        EObservedField{} -> Nothing
        EUnpackPack q declared w e body ->
            (\e' -> EUnpackPack q declared w e' body) <$> go rvs e
                <|> EUnpackPack q declared w e <$> go (map (Succ . Succ) rvs) body
        ELit l -> Just (ELit (case litType l of PInt -> charLit 'a'; _ -> intLit 0))
        ETy _ -> Nothing
        EAbsurd r _ -> Just (EAbsurd r (CoRefl (TCon Zero)))
        ELet mp a e b -> (\e' -> ELet mp a e' b) <$> go rvs e <|> ELet mp a e <$> go (map Succ rvs) b
        EFix a e -> EFix a <$> go (map Succ rvs) e
    mutateList _ [] = Nothing
    mutateList rvs (x : xs) = (: xs) <$> go rvs x <|> (x :) <$> mutateList rvs xs

{- | Inject an unrestricted @let@-alias of the first linear ('TMultOne') binder
in pre-order. The mutated term preserves kernel 'HasType' at the original type
when the binder is not reflected into a dependent type, while violating graded
linearity ('UsageOk') by scaling the linear variable by 'MMany'.
-}
mutateLinear :: Expr -> Maybe Expr
mutateLinear = go
  where
    dupZero a b = ELet TMultMany (shiftTy Zero a) (EVar Zero) (shiftE Zero b)
    go expr = case expr of
        ELam tm TMultOne a b -> Just (ELam tm TMultOne a (dupZero a b))
        ELam tm mp a b -> ELam tm mp a <$> go b
        ELet TMultOne a e b -> Just (ELet TMultOne a e (dupZero a b))
        ELet mp a e b -> (\e' -> ELet mp a e' b) <$> go e <|> ELet mp a e <$> go b
        ELamR tm vis mp a b -> ELamR tm vis mp a <$> go b
        ETLam tm k b -> ETLam tm k <$> go b
        ECoLam t1 t2 b -> ECoLam t1 t2 <$> go b
        ECoLamR t1 t2 b -> ECoLamR t1 t2 <$> go b
        EFix a e -> EFix a <$> go e
        EApp f e -> (\f' -> EApp f' e) <$> go f <|> EApp f <$> go e
        ETApp e t -> (`ETApp` t) <$> go e
        ECoApp f c -> (`ECoApp` c) <$> go f
        ECoAppR f c -> (`ECoAppR` c) <$> go f
        ECast e c -> (`ECast` c) <$> go e
        ECastR e c -> (`ECastR` c) <$> go e
        ESubMult e sc -> (`ESubMult` sc) <$> go e
        ESizeOrdLam p b -> ESizeOrdLam p <$> go b
        ESizeSubLam a b body -> ESizeSubLam a b <$> go body
        ESizeOrdApp f ev -> (`ESizeOrdApp` ev) <$> go f
        ESizeSubApp f ev -> (`ESizeSubApp` ev) <$> go f
        EDelay s i fn e -> EDelay s i fn <$> go e
        EForce j ev e -> EForce j ev <$> go e
        ECoerceSize e ev -> (`ECoerceSize` ev) <$> go e
        ECon d i ts ord xs kos es -> ECon d i ts ord xs kos <$> goList es
        ECase q e r alts -> (\e' -> ECase q e' r alts) <$> go e <|> ECase q e r <$> goList alts
        ECaseR q i e c r alts -> (\e' -> ECaseR q i e' c r alts) <$> go e <|> ECaseR q i e c r <$> goList alts
        ECaseMatch e r m u ->
            (\e' -> ECaseMatch e' r m u) <$> go e
                <|> (\m' -> ECaseMatch e r m' u) <$> go m
                <|> ECaseMatch e r m <$> go u
        EIntAdd w a b ->
            (\a' -> EIntAdd w a' b) <$> go a <|> EIntAdd w a <$> go b
        ESolo field -> ESolo <$> go field
        ECaseSolo p a ->
            (\p' -> ECaseSolo p' a) <$> go p <|> ECaseSolo p <$> go a
        ECaseLit e r ks arms def ->
            (\e' -> ECaseLit e' r ks arms def) <$> go e
                <|> (\arms' -> ECaseLit e r ks arms' def) <$> goList arms
                <|> ECaseLit e r ks arms <$> go def
        EPack d w e -> EPack d w <$> go e
        EUnpack q s p r b -> (\p' -> EUnpack q s p' r b) <$> go p <|> EUnpack q s p r <$> go b
        EUnpackPack q d w e b -> (\e' -> EUnpackPack q d w e' b) <$> go e <|> EUnpackPack q d w e <$> go b
        EUnpackCase s p r arms -> (\p' -> EUnpackCase s p' r arms) <$> go p <|> EUnpackCase s p r <$> goList arms
        EUnpackNested s p r arms -> (\p' -> EUnpackNested s p' r arms) <$> go p <|> EUnpackNested s p r <$> goList arms
        EObservedCase s o c r arms -> EObservedCase s o c r <$> goList arms
        EMultMul p q -> (\p' -> EMultMul p' q) <$> go p <|> EMultMul p <$> go q
        ESize0 -> Nothing
        ESizeUp e -> ESizeUp <$> go e
        ESizeMax e1 e2 -> (\e1' -> ESizeMax e1' e2) <$> go e1 <|> ESizeMax e1 <$> go e2
        ESizeFin e -> ESizeFin <$> go e
        ESizeInfty -> Nothing
        EVar _ -> Nothing
        EMatch _ -> Nothing
        EMultOne -> Nothing
        EMultMany -> Nothing
        EPrivateField{} -> Nothing
        EObservedField{} -> Nothing
        ELit _ -> Nothing
        ETy _ -> Nothing
        EAbsurd _ _ -> Nothing
    goList [] = Nothing
    goList (x : xs) = (: xs) <$> go x <|> (x :) <$> goList xs

-- | Print a type with de Bruijn indices.
prettyTy :: Ty -> String
prettyTy t = case t of
    TMatchability -> "Matchability"
    TMultiplicity -> "Multiplicity"
    TMultOne -> "One"
    TMultMany -> "Many"
    TSolo field -> "(# " ++ prettyTy field ++ " #)"
    TMultMul p q -> "(MultMul " ++ prettyTy p ++ " " ++ prettyTy q ++ ")"
    TSize -> "Size"
    TExtSize -> "ExtSize"
    TSize0 -> "Size0"
    TSizeUp i -> "(SizeUp " ++ prettyTy i ++ ")"
    TSizeMax i j -> "(SizeMax " ++ prettyTy i ++ " " ++ prettyTy j ++ ")"
    TSizeFin i -> "(Fin " ++ prettyTy i ++ ")"
    TSizeInfty -> "Infty"
    TSizeLt _ i j -> "(" ++ prettyTy i ++ " <# " ++ prettyTy j ++ ")"
    TSizeLe _ i j -> "(" ++ prettyTy i ++ " <=# " ++ prettyTy j ++ ")"
    TSizeSub a b -> "(SizeSub# " ++ prettyTy a ++ " " ++ prettyTy b ++ ")"
    TDelayed _ i fn -> "(Delayed " ++ prettyTy i ++ " " ++ prettyTy fn ++ ")"
    TSizeArr p b -> "(" ++ prettyTy p ++ " => " ++ prettyTy b ++ ")"
    TTm (EMatch Matchable) -> "M"
    TTm (EMatch Unmatchable) -> "U"
    TVar x -> "#" ++ show (natToInt x)
    TPrim PInt -> "Int#"
    TPrim PChar -> "Char#"
    TPrim PWord -> "Word#"
    TPrim PFloat -> "Float#"
    TPrim PDouble -> "Double#"
    TPrim PByteArray -> "ByteArray#"
    TPrim PUnit -> "Unit#"
    TArr tm m mp a b -> "(" ++ prettyTy a ++ modeSuffix tm ++ multSuffix mp ++ flag m ++ prettyTy b ++ ")"
    TAll tm m k b -> "(forall " ++ modePrefix tm ++ prettyKind k ++ forallFlag m ++ prettyTy b ++ ")"
    TExists f k b -> "(exists " ++ prettyKind k ++ separator f ++ prettyTy b ++ ")"
    TPi tm vis mp a b -> "(foreach " ++ modePrefix tm ++ binder vis mp (prettyTy a) ++ prettyTy b ++ ")"
    TCoArr t1 t2 b -> "(" ++ prettyTy t1 ++ " ~ " ++ prettyTy t2 ++ " => " ++ prettyTy b ++ ")"
    TCoArrR t1 t2 b -> "(" ++ prettyTy t1 ++ " ~R " ++ prettyTy t2 ++ " => " ++ prettyTy b ++ ")"
    TCon d -> "(T" ++ show (natToInt d) ++ ")"
    TFam f args -> "(F" ++ show (natToInt f) ++ concatMap ((' ' :) . prettyTy) args ++ ")"
    THidden _ -> "{hidden}"
    TApp f a -> case tConSpine t of
        IsConSpine d ts -> "(T" ++ show (natToInt d) ++ concatMap ((' ' :) . prettyTy) ts ++ ")"
        _ -> "(" ++ prettyTy f ++ " " ++ prettyTy a ++ ")"
    TCast u _ -> "(cast " ++ prettyTy u ++ ")"
    TCApp f _ -> "(" ++ prettyTy f ++ " {coercion})"
    TPro d i ts fs -> "('C" ++ show (natToInt d) ++ "_" ++ show (natToInt i) ++ concatMap ((" @" ++) . prettyTy) ts ++ concatMap ((' ' :) . prettyTy) fs ++ ")"
    TTm _ -> "{expression}"
  where
    multSuffix TMultMany = ""
    multSuffix TMultOne = " %1"
    multSuffix p = " %" ++ prettyTy p
    modeSuffix ModeP = ""
    modeSuffix ModeL = " %L"
    modePrefix ModeP = ""
    modePrefix ModeL = "%L "
    binder Required mp a = a ++ multSuffix mp ++ " -> "
    binder Dictionary _ a = "(" ++ a ++ ") => "
    binder Specified mp a = a ++ multSuffix mp ++ ". "
    binder Inferred mp a = "{" ++ a ++ multSuffix mp ++ "}. "
    separator ExplicitExists = " | "
    separator ImplicitExists = ". "
    prettyKind (KUnboxed IntRep) = "TYPE IntRep"
    prettyKind (KUnboxed WordRep) = "TYPE WordRep"
    prettyKind (KUnboxed FloatRep) = "TYPE FloatRep"
    prettyKind (KUnboxed DoubleRep) = "TYPE DoubleRep"
    prettyKind (KUnboxed BoxedUnliftedRep) = "TYPE UnliftedRep"
    prettyKind (KUnboxed ZeroBitRep) = "CONSTRAINT ZeroBitRep"
    prettyKind (KUnboxed LiftedSoloRep) = "TYPE LiftedSoloRep"
    prettyKind KType = "Type"
    prettyKind (KTy a) = prettyTy a
    prettyKind (KFun m k1 k2) = "(" ++ prettyKind k1 ++ flag m ++ prettyKind k2 ++ ")"
    prettyKind (KCoFun t1 t2 k) = "((" ++ prettyTy t1 ++ " ~ " ++ prettyTy t2 ++ ") => " ++ prettyKind k ++ ")"
    forallFlag (TTm (EMatch Unmatchable)) = ". "
    forallFlag m = " %" ++ prettyTy m ++ ". "
    flag m = " %" ++ prettyTy m ++ " -> "
