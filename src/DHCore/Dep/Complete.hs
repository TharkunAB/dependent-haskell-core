{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- A dependent case must list every constructor, also the ones that the types
-- exclude, and GHC warns about these alternatives.
{-# OPTIONS_GHC -Wno-inaccessible-code #-}

{- | Completeness of the rewrite relation for closed coercions, and the
consistency lemmas that progress and preservation use. See Note
[Consistency of the second kernel] in "DHCore.Dep.Consistency".
-}
module DHCore.Dep.Complete (
    typedNotTy (..),
    complete (..),
    closedFun (..),
    closedCon (..),
) where

import DHCore.Dep.Consistency
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | A typed expression is not 'ETy': 'ETy' has no typing rule.
typedNotTy :: HasType sig g e a -> isTyE e :~: False
typedNotTy (TyVar _) = Refl
typedNotTy (TyVarR _) = Refl
typedNotTy (TyVarTR _) = Refl
typedNotTy TyLam{} = Refl
typedNotTy TyLamR{} = Refl
typedNotTy TyApp{} = Refl
typedNotTy TyAppR{} = Refl
typedNotTy TyTLam{} = Refl
typedNotTy TyTApp{} = Refl
typedNotTy TyCoLam{} = Refl
typedNotTy TyCoApp{} = Refl
typedNotTy TyCast{} = Refl
typedNotTy TyCon{} = Refl
typedNotTy TyCase{} = Refl
typedNotTy TyCaseR{} = Refl
typedNotTy TyLet{} = Refl
typedNotTy TyFix{} = Refl
typedNotTy TyAbsurd{} = Refl

{- | Completeness (Pico: section 5.10.3, Lemma C.62): the two types of a
closed coercion are joinable under the rewrite relation.
-}
complete :: foreach (co :: Co) -> CoHas sig [] co t1 t2 -> Joinable sig t1 t2
complete (CoRefl _) CRefl = joinRefl
complete (CoSym co) (CSym c) = joinSym (complete co c)
complete (CoTrans c1 c2) (CTrans d1 d2) = joinTrans (complete c1 d1) (complete c2 d2)
complete (CoVar _) (CVar l) = case l of {}
complete (CoCon _ kos) (CCon cs) = joinConArgs (completeArgs kos cs)
complete (CoPro _ _ kos) (CPro cs) = joinProArgs (completeArgs kos cs)
complete (CoStep _ e') (CStep st de') = Join (RMore (RedTm st (reflectForm e' (typedNotTy de'))) RNone) RNone
complete (CoNth _ co) (CNthCon c l1 l2) = case joinCon (complete co c) of
    JoinCon args -> joinNth args l1 l2
complete (CoNth _ co) (CNthPro c l1 l2) = case complete co c of
    jn -> case joinPro jn of
        JoinPro args -> joinNth args l1 l2
complete (CoField _ _ xs co) (CField c _ _ _ fo) = case joinCon (complete co c) of
    JoinCon args -> joinParams fo (joinArgsAppend xs args)

-- | 'complete' on each coercion of a list.
completeArgs :: foreach (kos :: List Co) -> CoArgs sig [] kos ts1 ts2 -> JoinArgs sig ts1 ts2
completeArgs [] CoArgsNil = joinArgsNil
completeArgs (co : kos) (CoArgsCons c cs) = joinArgsCons (complete co c) (completeArgs kos cs)

-- | Joinable lists stay joinable with the same types appended.
joinArgsAppend :: foreach (xs :: List Ty) -> JoinArgs sig ts1 ts2 -> JoinArgs sig (appendTys ts1 xs) (appendTys ts2 xs)
joinArgsAppend _ (JoinArgs a b) = JoinArgs (starAppend a) (starAppend b)

-- | 'joinArgsAppend' for many steps.
starAppend :: RedStarArgs sig ts us -> RedStarArgs sig (appendTys ts xs) (appendTys us xs)
starAppend RANone = RANone
starAppend (RAMore r rest) = RAMore (redAppend r) (starAppend rest)

-- | 'joinArgsAppend' for one step.
redAppend :: RedArgs sig ts us -> RedArgs sig (appendTys ts xs) (appendTys us xs)
redAppend (RHead r) = RHead r
redAppend (RTail a) = RTail (redAppend a)

-- | A first-order field type at joinable arguments gives joinable types.
joinParams :: FoField f -> JoinArgs sig ts1 ts2 -> Joinable sig (substParams ts1 f) (substParams ts2 f)
joinParams (FoVar (IsNat p)) args = joinNthTy p args
joinParams (FoCon fos) args = joinConArgs (joinParamsList fos args)
joinParams (FoPro fos) args = joinProArgs (joinParamsList fos args)

-- | 'joinParams' on each type of a list.
joinParamsList :: FoFields us -> JoinArgs sig ts1 ts2 -> JoinArgs sig (substParamsList ts1 us) (substParamsList ts2 us)
joinParamsList FoNil _ = joinArgsNil
joinParamsList (FoCons fo fos) args = joinArgsCons (joinParams fo args) (joinParamsList fos args)

-- | The types at a position of joinable lists are joinable.
joinNthTy :: foreach (p :: Nat) -> JoinArgs sig ts1 ts2 -> Joinable sig (nthTy ts1 p) (nthTy ts2 p)
joinNthTy p (JoinArgs a b) = Join (starNth p a) (starNth p b)

-- | Steps of a list give steps of each position.
starNth :: foreach (p :: Nat) -> RedStarArgs sig ts us -> RedStar sig (nthTy ts p) (nthTy us p)
starNth _ RANone = RNone
starNth p (RAMore a rest) = optStarC (redNth p a) (starNth p rest)

-- | One step of a list gives zero or one step of each position.
redNth :: foreach (p :: Nat) -> RedArgs sig ts ts1 -> RedOptC sig (nthTy ts p) (nthTy ts1 p)
redNth Zero (RHead r) = ROneC r
redNth (Succ _) (RHead _) = RZeroC
redNth Zero (RTail _) = RZeroC
redNth (Succ p) (RTail a) = redNth p a

-- | Zero or one rewrite step.
data RedOptC sig t t' where
    RZeroC :: RedOptC sig t t
    ROneC :: Red sig t t' -> RedOptC sig t t'

-- | Zero or one step, then many steps.
optStarC :: RedOptC sig t1 t2 -> RedStar sig t2 t3 -> RedStar sig t1 t3
optStarC RZeroC s = s
optStarC (ROneC r) s = RMore r s

{- | Consistency for function types (Pico: section 5.10.4): a closed
coercion from a function type relates equal types.
-}
closedFun :: foreach (co :: Co) -> CoHas sig [] co t1 t2 -> Rigid t1 -> t2 :~: t1
closedFun co c rg = joinRigid rg (complete co c)

{- | Consistency for datatype types: a closed coercion from a datatype type
relates it to the same datatype, with joinable arguments.
-}
closedCon :: foreach (co :: Co) -> CoHas sig [] co (TCon d ts1) t2 -> JoinCon sig d ts1 t2
closedCon co c = joinCon (complete co c)
