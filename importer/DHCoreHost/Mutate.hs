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
    Ty (..),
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
    CoCase r s cs -> all (isReflKernelCo rvs) (r : s : cs)
    CoCaseR i k1 k2 r s cs -> k1 == k2 && all (isReflKernelCo rvs) (i : r : s : cs)
    CoCall _ cs -> all (isReflKernelCo rvs) cs
    CoArr _ c1 c2 -> isReflKernelCo rvs c1 && isReflKernelCo rvs c2
    CoAll _ _ c -> isReflKernelCo (map Succ rvs) c
    CoAllD cm k c -> isReflKernelCo rvs cm && isReflKernelKCo rvs k && isReflKernelCo (map Succ rvs) c
    CoExists _ c -> isReflKernelCo rvs c
    CoPi vl vr _ c -> vl == vr && isReflKernelCo (map Succ rvs) c
    CoPiD vl vr c1 c2 -> vl == vr && isReflKernelCo rvs c1 && isReflKernelCo (map Succ rvs) c2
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
    CoTLam kco cb -> isReflKernelKCo rvs kco && isReflKernelCo (map Succ rvs) cb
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
    RCoArr _ c1 c2 -> isReflKernelRCo rvs c1 && isReflKernelRCo rvs c2
    RCoAll _ _ c -> isReflKernelRCo (map Succ rvs) c
    RCoAllD cm k c -> isReflKernelCo rvs cm && isReflKernelKCo rvs k && isReflKernelRCo (map Succ rvs) c
    RCoExists _ c -> isReflKernelRCo rvs c
    RCoPi vl vr _ c -> vl == vr && isReflKernelRCo (map Succ rvs) c
    RCoPiD vl vr c r -> vl == vr && isReflKernelCo rvs c && isReflKernelRCo (map Succ rvs) r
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
    RCoRCoArrL c -> isReflKernelRCo rvs c
    RCoRCoArrR c -> isReflKernelRCo rvs c
    RCoRCoInst c _ -> isReflKernelRCo rvs c
    RCoCoInst c _ -> isReflKernelRCo rvs c
    _ -> False
  where
    isReflRArg (RANom c) = isReflKernelCo rvs c
    isReflRArg (RARep c) = isReflKernelRCo rvs c
    isReflRArg (RAPhant t1 t2) = t1 == t2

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
        ECoApp f co
            | isReflKernelCo rvs co -> (\f' -> ECoApp f' co) <$> go rvs f
            | otherwise -> Just (ECoApp f (CoSym co))
        ECoAppR f co
            | isReflKernelRCo rvs co -> (\f' -> ECoAppR f' co) <$> go rvs f
            | otherwise -> Just (ECoAppR f (RCoSym co))
        ELam _ b -> Just (ELam (TAll unmatchableTy KType (TVar Zero)) b)
        EMatch _ -> Nothing
        EVar _ -> Nothing
        ELamR Specified a (ECoLam (TVar Zero) rhs body) ->
            ((\body' -> ELamR Specified a (ECoLam (TVar Zero) rhs body')) <$> go (map (Succ . Succ) rvs) body)
                <|> Just (ELamR Specified (TAll unmatchableTy KType (TVar Zero)) (ECoLam (TVar Zero) rhs body))
        ELamR vis _ b -> Just (ELamR vis (TAll unmatchableTy KType (TVar Zero)) b)
        EApp f e -> (\f' -> EApp f' e) <$> go rvs f <|> EApp f <$> go rvs e
        ETLam k b -> ETLam k <$> go (map Succ rvs) b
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
        ECaseLit e r keys arms def ->
            (\e' -> ECaseLit e' r keys arms def) <$> go rvs e
                <|> (\arms' -> ECaseLit e r keys arms' def) <$> mutateList (map Succ rvs) arms
                <|> ECaseLit e r keys arms <$> go (map Succ rvs) def
        ECase e r alts -> (\e' -> ECase e' r alts) <$> go rvs e <|> ECase e r <$> mutateList rvs alts
        ECaseR i e co r alts -> (\e' -> ECaseR i e' co r alts) <$> go rvs e <|> ECaseR i e co r <$> mutateList rvs alts
        EPack declared w e -> EPack declared w <$> go rvs e
        EUnpackCase schema p r arms ->
            (\p' -> EUnpackCase schema p' r arms) <$> go rvs p
                <|> EUnpackCase schema p r <$> mutateList (map Succ rvs) arms
        EUnpackNested schema p r arms ->
            (\p' -> EUnpackNested schema p' r arms) <$> go rvs p
                <|> EUnpackNested schema p r <$> mutateList (map (Succ . Succ) rvs) arms
        EUnpack schema p r body ->
            (\p' -> EUnpack schema p' r body) <$> go rvs p
                <|> EUnpack schema p r <$> go (map (Succ . Succ) rvs) body
        EPrivateField{} -> Nothing
        EObservedCase schema orig cur r arms ->
            (EObservedCase schema orig cur r <$> mutateList (map (Succ . Succ) rvs) arms)
                <|> ((\q -> EObservedCase schema q q r arms) <$> go rvs orig)
        EObservedField{} -> Nothing
        EUnpackPack declared w e body ->
            (\e' -> EUnpackPack declared w e' body) <$> go rvs e
                <|> EUnpackPack declared w e <$> go (map (Succ . Succ) rvs) body
        ELit l -> Just (ELit (case litType l of PInt -> charLit 'a'; _ -> intLit 0))
        ETy _ -> Nothing
        EAbsurd r _ -> Just (EAbsurd r (CoRefl (TCon Zero)))
        ELet a e b -> (\e' -> ELet a e' b) <$> go rvs e <|> ELet a e <$> go (map Succ rvs) b
        EFix a e -> EFix a <$> go (map Succ rvs) e
    mutateList _ [] = Nothing
    mutateList rvs (x : xs) = (: xs) <$> go rvs x <|> (x :) <$> mutateList rvs xs

-- | Print a type with de Bruijn indices.
prettyTy :: Ty -> String
prettyTy t = case t of
    TMatchability -> "Matchability"
    TTm (EMatch Matchable) -> "M"
    TTm (EMatch Unmatchable) -> "U"
    TVar x -> "#" ++ show (natToInt x)
    TPrim PInt -> "Int#"
    TPrim PChar -> "Char#"
    TPrim PWord -> "Word#"
    TPrim PFloat -> "Float#"
    TPrim PDouble -> "Double#"
    TPrim PByteArray -> "ByteArray#"
    TArr m a b -> "(" ++ prettyTy a ++ flag m ++ prettyTy b ++ ")"
    TAll m k b -> "(forall " ++ prettyKind k ++ forallFlag m ++ prettyTy b ++ ")"
    TExists f k b -> "(exists " ++ prettyKind k ++ separator f ++ prettyTy b ++ ")"
    TPi vis a b -> "(foreach " ++ binder vis (prettyTy a) ++ prettyTy b ++ ")"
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
    binder Required a = a ++ " -> "
    binder Dictionary a = "(" ++ a ++ ") => "
    binder Specified a = a ++ ". "
    binder Inferred a = "{" ++ a ++ "}. "
    separator ExplicitExists = " | "
    separator ImplicitExists = ". "
    prettyKind (KUnboxed IntRep) = "TYPE IntRep"
    prettyKind (KUnboxed WordRep) = "TYPE WordRep"
    prettyKind (KUnboxed FloatRep) = "TYPE FloatRep"
    prettyKind (KUnboxed DoubleRep) = "TYPE DoubleRep"
    prettyKind (KUnboxed BoxedUnliftedRep) = "TYPE UnliftedRep"
    prettyKind KType = "Type"
    prettyKind (KTy a) = prettyTy a
    prettyKind (KFun m k1 k2) = "(" ++ prettyKind k1 ++ flag m ++ prettyKind k2 ++ ")"
    prettyKind (KCoFun t1 t2 k) = "((" ++ prettyTy t1 ++ " ~ " ++ prettyTy t2 ++ ") => " ++ prettyKind k ++ ")"
    forallFlag (TTm (EMatch Unmatchable)) = ". "
    forallFlag m = " %" ++ prettyTy m ++ ". "
    flag m = " %" ++ prettyTy m ++ " -> "
