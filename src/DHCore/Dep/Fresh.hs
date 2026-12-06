{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The judgment that a variable does not occur free, for the types,
coercions and expressions of the second kernel. The rules 'TyLam' and
'TyLet' of "DHCore.Dep.Typing" use it: in slice 1b a variable of an index
datatype type can occur in a type, and the body type of an ordinary
function must not mention its binder. The substitution lemma keeps this
side condition with 'freshSubstTy'.

scripts/gen-dep.hs fresh generates this module from a table of the
constructors.
-}
module DHCore.Dep.Fresh (
    module DHCore.Dep.Fresh,
    Neq (..),
) where

import DHCore.Dep.Syntax
import DHCore.Type (maybeSucc (..), shiftVar (..), thick (..))
import Data.Decision (Dec (..), absurd)
import Data.Kind (Type)
import Data.List.Thinning.Dependent (shiftVarMonoLtE, thickLtE)
import Data.Nat.Dependent (LE (..), LTNat, Nat (..))
import Data.Nat.Order.Dependent (Neq (..), decNeq, invLTSucc, ltZeroSucc)
import qualified Data.Nat.Order.Dependent as Ord
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

-- | Irreflexivity of 'Neq', polymorphic in the result type.
neqIrrefl :: Neq x x -> a
neqIrrefl p = absurd (Ord.neqIrrefl p)

-- | A shift keeps two variables different.
neqShift :: foreach (c :: Nat) -> Neq x y -> Neq (shiftVar c x) (shiftVar c y)
neqShift c (NeqLt p) = NeqLt (shiftVarMonoLtE c p)
neqShift c (NeqGt p) = NeqGt (shiftVarMonoLtE c p)

-- | The result of 'thick' at another variable.
type Thicked :: Nat -> Nat -> Type
data Thicked c y where
    Thicked :: thick c y :~: Just z -> Thicked c y

-- | A shift at @c@ moves every variable away from @c@.
neqShifted :: foreach (c :: Nat) (y :: Nat) -> Neq c (shiftVar c y)
neqShifted Zero _ = NeqLt ltZeroSucc
neqShifted (Succ _) Zero = NeqGt ltZeroSucc
neqShifted (Succ c) (Succ y) = case neqShifted c y of
    NeqLt p -> NeqLt (LESucc p)
    NeqGt p -> NeqGt (LESucc p)

-- | 'thick' keeps a variable that is not the cutoff.
neqThick :: Neq c y -> Thicked c y
neqThick (NeqLt (LESucc LEZero)) = Thicked Refl
neqThick (NeqLt (LESucc (LESucc p))) = case neqThick (NeqLt (LESucc p)) of
    Thicked Refl -> Thicked Refl
neqThick (NeqGt (LESucc LEZero)) = Thicked Refl
neqThick (NeqGt (LESucc (LESucc p))) = case neqThick (NeqGt (LESucc p)) of
    Thicked Refl -> Thicked Refl

-- | Decide whether two variables are different.
neqDec :: foreach (x :: Nat) (y :: Nat) -> Maybe (Neq x y)
neqDec x y = case decNeq x y of
    Yes n -> Just n
    No _ -> Nothing

-- | Two different variables, one level down.
neqPred :: Neq (Succ x) (Succ y) -> Neq x y
neqPred (NeqLt p) = NeqLt (invLTSucc p)
neqPred (NeqGt p) = NeqGt (invLTSucc p)

{- | The result of 'thick' at a variable different from @x@: the substituted
variable, or a variable different from @x@.
-}
type ThickNeq :: Nat -> Maybe Nat -> Type
data ThickNeq x r where
    TNNothing :: ThickNeq x Nothing
    TNJust :: Neq x z -> ThickNeq x (Just z)

-- | 'maybeSucc' never gives the variable zero.
thickNeqZero :: foreach (r :: Maybe Nat) -> ThickNeq Zero (maybeSucc r)
thickNeqZero Nothing = TNNothing
thickNeqZero (Just _) = TNJust (NeqLt ltZeroSucc)

-- | 'ThickNeq' one level up.
thickNeqSucc :: ThickNeq x r -> ThickNeq (Succ x) (maybeSucc r)
thickNeqSucc TNNothing = TNNothing
thickNeqSucc (TNJust (NeqLt p)) = TNJust (NeqLt (LESucc p))
thickNeqSucc (TNJust (NeqGt p)) = TNJust (NeqGt (LESucc p))

-- | A substitution at @c@ above @x@ keeps a variable different from @x@.
thickNeq :: forall x. foreach (c :: Nat) (y :: Nat) -> LTNat x c -> Neq x y -> ThickNeq x (thick c y)
thickNeq Zero _ lt _ = case lt of {}
thickNeq (Succ _) Zero _ n = TNJust n
thickNeq (Succ c) (Succ y) (LESucc LEZero) _ = thickNeqZero (thick c y)
thickNeq (Succ c) (Succ y) (LESucc (LESucc lt)) n = thickNeqSucc (thickNeq c y (LESucc lt) (neqPred n))

-- | The replacements of a substitution do not mention the variable @x@.
type FreshRepl :: Nat -> Repl -> Type
data FreshRepl x s where
    FreshRepl :: FreshTy x t -> FreshRArg x k -> FreshE x e -> FreshRepl x ('Repl t k e)

-- | 'freshShiftTy' for replacements, at the cutoff zero.
freshShiftRepl :: FreshRepl x s -> FreshRepl (Succ x) (shiftRepl Zero s)
freshShiftRepl (FreshRepl p q r) = FreshRepl (freshShiftTy Zero p) (freshShiftRArg Zero q) (freshShiftE Zero r)

-- | 'freshShiftedTy' for replacements, at the cutoff zero.
freshShiftedRepl :: foreach (s :: Repl) -> FreshRepl Zero (shiftRepl Zero s)
freshShiftedRepl (Repl t k e) = FreshRepl (freshShiftedTy Zero t) (freshShiftedRArg Zero k) (freshShiftedE Zero e)

-- | The reflexive fallback for an evidence projection is closed.
freshDummy :: FreshTy x (TAll (TTm (EMatch Unmatchable)) KType (TArr (TTm (EMatch Unmatchable)) (TVar Zero) (TVar Zero)))
freshDummy = FTyTAll (FTyTTm FEEMatch) FKKType (FTyTArr (FTyTTm FEEMatch) (FTyVar (NeqGt (LESucc LEZero))) (FTyVar (NeqGt (LESucc LEZero))))

-- | The variable case of 'freshSubstTy'.
freshVarTy :: FreshRepl x s -> ThickNeq x r -> FreshTy x (substVar s r)
freshVarTy (FreshRepl p _ _) TNNothing = p
freshVarTy _ (TNJust n) = FTyVar n

-- | The variable case of 'freshSubstCo'.
freshVarCo :: FreshRepl x s -> ThickNeq x r -> FreshCo x (substCoVar s r)
freshVarCo (FreshRepl _ (FRArgRANom p) _) TNNothing = p
freshVarCo (FreshRepl _ (FRArgRARep _) _) TNNothing = FCoCoRefl freshDummy
freshVarCo (FreshRepl _ (FRArgRAPhant _ _) _) TNNothing = FCoCoRefl freshDummy
freshVarCo _ (TNJust n) = FCoVar n

-- | The variable case of 'freshSubstRCo'.
freshVarRCo :: FreshRepl x s -> ThickNeq x r -> FreshRCo x (substRCoVar s r)
freshVarRCo (FreshRepl _ (FRArgRANom p) _) TNNothing = FRCoRCoSub p
freshVarRCo (FreshRepl _ (FRArgRARep p) _) TNNothing = p
freshVarRCo (FreshRepl _ (FRArgRAPhant _ _) _) TNNothing = FRCoRCoSub (FCoCoRefl freshDummy)
freshVarRCo _ (TNJust n) = FRCoVar n

-- | The variable case of 'freshSubstE'.
freshVarE :: FreshRepl x s -> ThickNeq x r -> FreshE x (substEVar s r)
freshVarE (FreshRepl _ _ p) TNNothing = p
freshVarE _ (TNJust n) = FEVar n

-- | See 'FreshTy'.
type FreshK :: Nat -> Kind -> Type
data FreshK x t where
    FKKType :: FreshK x KType
    FKKUnboxed :: FreshK x (KUnboxed a0)
    FKKTy :: FreshTy x a0 -> FreshK x (KTy a0)
    FKKFun :: FreshTy x a0 -> FreshK x a1 -> FreshK (Succ x) a2 -> FreshK x (KFun a0 a1 a2)

-- | @FreshTy x t@: the variable @x@ does not occur free in @t@.
type FreshTy :: Nat -> Ty -> Type
data FreshTy x t where
    FTyVar :: Neq x y -> FreshTy x (TVar y)
    FTyTMatchability :: FreshTy x TMatchability
    FTyTHidden :: FreshE x a0 -> FreshTy x (THidden a0)
    FTyTArr :: FreshTy x a0 -> FreshTy x a1 -> FreshTy x a2 -> FreshTy x (TArr a0 a1 a2)
    FTyTAll :: FreshTy x a0 -> FreshK x a1 -> FreshTy (Succ x) a2 -> FreshTy x (TAll a0 a1 a2)
    FTyTExists :: FreshK x a1 -> FreshTy (Succ x) a2 -> FreshTy x (TExists a0 a1 a2)
    FTyTPi :: FreshTy x a1 -> FreshTy (Succ x) a2 -> FreshTy x (TPi a0 a1 a2)
    FTyTCoArr :: FreshTy x a0 -> FreshTy x a1 -> FreshTy (Succ x) a2 -> FreshTy x (TCoArr a0 a1 a2)
    FTyTCoArrR :: FreshTy x a0 -> FreshTy x a1 -> FreshTy (Succ x) a2 -> FreshTy x (TCoArrR a0 a1 a2)
    FTyTCon :: FreshTy x (TCon a0)
    FTyTFam :: FreshTys x a1 -> FreshTy x (TFam a0 a1)
    FTyTPrim :: FreshTy x (TPrim a0)
    FTyTApp :: FreshTy x a0 -> FreshTy x a1 -> FreshTy x (TApp a0 a1)
    FTyTCast :: FreshTy x a0 -> FreshRCo x a1 -> FreshTy x (TCast a0 a1)
    FTyTCo :: FreshCo x a0 -> FreshTy x (TCo a0)
    FTyTPro :: FreshTys x a2 -> FreshTys x a3 -> FreshTy x (TPro a0 a1 a2 a3)
    FTyTTm :: FreshE x a0 -> FreshTy x (TTm a0)

-- | See 'FreshTy'.
type FreshTys :: Nat -> List Ty -> Type
data FreshTys x t where
    TysNil :: FreshTys x []
    TysCons :: FreshTy x a -> FreshTys x as -> FreshTys x (a : as)

-- | See 'FreshTy'.
type FreshCo :: Nat -> Co -> Type
data FreshCo x t where
    FCoVar :: Neq x y -> FreshCo x (CoVar y)
    FCoCoRefl :: FreshTy x a0 -> FreshCo x (CoRefl a0)
    FCoCoSym :: FreshCo x a0 -> FreshCo x (CoSym a0)
    FCoCoTrans :: FreshCo x a0 -> FreshCo x a1 -> FreshCo x (CoTrans a0 a1)
    FCoCoCon :: FreshCos x a1 -> FreshCo x (CoCon a0 a1)
    FCoCoFamily :: FreshTys x a2 -> FreshTys x a3 -> FreshCo x (CoFamily a0 a1 a2 a3)
    FCoCoFamilyCong :: FreshCos x a1 -> FreshCo x (CoFamilyCong a0 a1)
    FCoCoApp :: FreshCo x a0 -> FreshCo x a1 -> FreshCo x (CoApp a0 a1)
    FCoCoAppL :: FreshCo x a0 -> FreshCo x (CoAppL a0)
    FCoCoAppR :: FreshCo x a0 -> FreshCo x (CoAppR a0)
    FCoCoPro :: FreshTys x a2 -> FreshCos x a3 -> FreshCo x (CoPro a0 a1 a2 a3)
    FCoCoStep :: FreshE x a0 -> FreshE x a1 -> FreshCo x (CoStep a0 a1)
    FCoCoNth :: FreshCo x a1 -> FreshCo x (CoNth a0 a1)
    FCoCoField :: FreshTys x a2 -> FreshRArgs x a3 -> FreshEs x a4 -> FreshCo x a5 -> FreshCo x (CoField a0 a1 a2 a3 a4 a5)
    FCoCoCall :: FreshE x a0 -> FreshCos x a1 -> FreshCo x (CoCall a0 a1)
    FCoCoCase :: FreshCo x a0 -> FreshCo x a1 -> FreshCos x a2 -> FreshCo x (CoCase a0 a1 a2)
    FCoCoCaseR :: FreshCo x a0 -> FreshCo x a1 -> FreshCo x a2 -> FreshCo x a3 -> FreshCo x a4 -> FreshCos x a5 -> FreshCo x (CoCaseR a0 a1 a2 a3 a4 a5)
    FCoCoFieldR :: FreshTys x a2 -> FreshRArgs x a3 -> FreshEs x a4 -> FreshRCo x a5 -> FreshCo x (CoFieldR a0 a1 a2 a3 a4 a5)
    FCoCoCoArrL :: FreshRCo x a0 -> FreshCo x (CoCoArrL a0)
    FCoCoCoArrR :: FreshRCo x a0 -> FreshCo x (CoCoArrR a0)
    FCoCoAllDom :: FreshRCo x a0 -> FreshCo x (CoAllDom a0)
    FCoCoArr :: FreshTy x a0 -> FreshCo x a1 -> FreshCo x a2 -> FreshCo x (CoArr a0 a1 a2)
    FCoCoAllIndexDom :: FreshTy x a0 -> FreshTy x a1 -> FreshCo x a2 -> FreshTy x a3 -> FreshCo x (CoAllIndexDom a0 a1 a2 a3)
    FCoCoAllFunFlag :: FreshTy x a0 -> FreshCo x a1 -> FreshK x a2 -> FreshK (Succ x) a3 -> FreshTy x a4 -> FreshCo x (CoAllFunFlag a0 a1 a2 a3 a4)
    FCoCoAllFunBody :: FreshTy x a0 -> FreshCo x a1 -> FreshK x a2 -> FreshK (Succ x) a3 -> FreshTy (Succ x) a4 -> FreshCo x (CoAllFunBody a0 a1 a2 a3 a4)
    FCoCoAll :: FreshTy x a0 -> FreshK x a1 -> FreshCo (Succ x) a2 -> FreshCo x (CoAll a0 a1 a2)
    FCoCoExists :: FreshCo x a1 -> FreshCo x (CoExists a0 a1)
    FCoCoPi :: FreshTy x a2 -> FreshCo (Succ x) a3 -> FreshCo x (CoPi a0 a1 a2 a3)
    FCoCoPiD :: FreshCo x a2 -> FreshCo (Succ x) a3 -> FreshCo x (CoPiD a0 a1 a2 a3)
    FCoCoPiDom :: FreshCo x a0 -> FreshCo x (CoPiDom a0)
    FCoCoDom :: FreshCo x a0 -> FreshCo x (CoDom a0)
    FCoCoCod :: FreshCo x a0 -> FreshCo x (CoCod a0)
    FCoCoInst :: FreshCo x a0 -> FreshCo x a1 -> FreshCo x (CoInst a0 a1)
    FCoCoInstR :: FreshCo x a0 -> FreshCo x a1 -> FreshCo x (CoInstR a0 a1)
    FCoCoCoInst :: FreshCo x a0 -> FreshCo x a1 -> FreshCo x a2 -> FreshCo x (CoCoInst a0 a1 a2)
    FCoCoGRefl :: FreshTy x a0 -> FreshCo x a1 -> FreshCo x (CoGRefl a0 a1)
    FCoCoGReflFun :: FreshTy x a0 -> FreshRCo x a1 -> FreshCo x (CoGReflFun a0 a1)

-- | See 'FreshTy'.
type FreshCos :: Nat -> List Co -> Type
data FreshCos x t where
    CosNil :: FreshCos x []
    CosCons :: FreshCo x a -> FreshCos x as -> FreshCos x (a : as)

-- | See 'FreshTy'.
type FreshRCo :: Nat -> RCo -> Type
data FreshRCo x t where
    FRCoVar :: Neq x y -> FreshRCo x (RCoVar y)
    FRCoRCoRefl :: FreshTy x a0 -> FreshRCo x (RCoRefl a0)
    FRCoRCoReplay :: FreshTy x a0 -> FreshTy x a1 -> FreshE x a2 -> FreshE x a3 -> FreshRCo x (RCoReplay a0 a1 a2 a3)
    FRCoRCoPackPush :: FreshTy x a0 -> FreshTy x a1 -> FreshE x a2 -> FreshRCo x a3 -> FreshRCo x (RCoPackPush a0 a1 a2 a3)
    FRCoRCoSym :: FreshRCo x a0 -> FreshRCo x (RCoSym a0)
    FRCoRCoTrans :: FreshRCo x a0 -> FreshRCo x a1 -> FreshRCo x (RCoTrans a0 a1)
    FRCoRCoSub :: FreshCo x a0 -> FreshRCo x (RCoSub a0)
    FRCoRCoNew :: FreshTys x a1 -> FreshRCo x (RCoNew a0 a1)
    FRCoRCoArr :: FreshTy x a0 -> FreshRCo x a1 -> FreshRCo x a2 -> FreshRCo x (RCoArr a0 a1 a2)
    FRCoRCoAll :: FreshTy x a0 -> FreshK x a1 -> FreshRCo (Succ x) a2 -> FreshRCo x (RCoAll a0 a1 a2)
    FRCoRCoExists :: FreshRCo x a1 -> FreshRCo x (RCoExists a0 a1)
    FRCoRCoPi :: FreshTy x a2 -> FreshRCo (Succ x) a3 -> FreshRCo x (RCoPi a0 a1 a2 a3)
    FRCoRCoPiD :: FreshCo x a2 -> FreshRCo (Succ x) a3 -> FreshRCo x (RCoPiD a0 a1 a2 a3)
    FRCoRCoCon :: FreshRArgs x a1 -> FreshRCo x (RCoCon a0 a1)
    FRCoRCoApp :: FreshRCo x a0 -> FreshCo x a1 -> FreshRCo x (RCoApp a0 a1)
    FRCoRCoDom :: FreshRCo x a0 -> FreshRCo x (RCoDom a0)
    FRCoRCoCod :: FreshRCo x a0 -> FreshRCo x (RCoCod a0)
    FRCoRCoInst :: FreshRCo x a0 -> FreshTy x a1 -> FreshRCo x (RCoInst a0 a1)
    FRCoRCoInstK :: FreshRCo x a0 -> FreshTy x a1 -> FreshRCo x (RCoInstK a0 a1)
    FRCoRCoInstArr :: FreshRCo x a0 -> FreshTy x a1 -> FreshRCo x (RCoInstArr a0 a1)
    FRCoRCoFunDom :: FreshRCo x a0 -> FreshRCo x (RCoFunDom a0)
    FRCoRCoFunInst :: FreshRCo x a0 -> FreshE x a1 -> FreshRCo x (RCoFunInst a0 a1)
    FRCoRCoPiDom :: FreshRCo x a0 -> FreshRCo x (RCoPiDom a0)
    FRCoRCoInstR :: FreshRCo x a0 -> FreshE x a1 -> FreshRCo x (RCoInstR a0 a1)
    FRCoRCoCoInst :: FreshRCo x a0 -> FreshCo x a1 -> FreshRCo x (RCoCoInst a0 a1)
    FRCoRCoRCoArrL :: FreshRCo x a0 -> FreshRCo x (RCoRCoArrL a0)
    FRCoRCoRCoArrR :: FreshRCo x a0 -> FreshRCo x (RCoRCoArrR a0)
    FRCoRCoRCoInst :: FreshRCo x a0 -> FreshRCo x a1 -> FreshRCo x (RCoRCoInst a0 a1)
    FRCoRCoField :: FreshTys x a2 -> FreshRArgs x a3 -> FreshEs x a4 -> FreshRCo x a5 -> FreshRCo x (RCoField a0 a1 a2 a3 a4 a5)

-- | See 'FreshTy'.
type FreshRArg :: Nat -> RArg -> Type
data FreshRArg x t where
    FRArgRANom :: FreshCo x a0 -> FreshRArg x (RANom a0)
    FRArgRARep :: FreshRCo x a0 -> FreshRArg x (RARep a0)
    FRArgRAPhant :: FreshTy x a0 -> FreshTy x a1 -> FreshRArg x (RAPhant a0 a1)

-- | See 'FreshTy'.
type FreshRArgs :: Nat -> List RArg -> Type
data FreshRArgs x t where
    RArgsNil :: FreshRArgs x []
    RArgsCons :: FreshRArg x a -> FreshRArgs x as -> FreshRArgs x (a : as)

-- | See 'FreshTy'.
type FreshE :: Nat -> Expr -> Type
data FreshE x t where
    FEVar :: Neq x y -> FreshE x (EVar y)
    FEEMatch :: FreshE x (EMatch a0)
    FEELam :: FreshTy x a0 -> FreshE (Succ x) a1 -> FreshE x (ELam a0 a1)
    FEELamR :: FreshTy x a1 -> FreshE (Succ x) a2 -> FreshE x (ELamR a0 a1 a2)
    FEEApp :: FreshE x a0 -> FreshE x a1 -> FreshE x (EApp a0 a1)
    FEETLam :: FreshK x a0 -> FreshE (Succ x) a1 -> FreshE x (ETLam a0 a1)
    FEETApp :: FreshE x a0 -> FreshTy x a1 -> FreshE x (ETApp a0 a1)
    FEECoLam :: FreshTy x a0 -> FreshTy x a1 -> FreshE (Succ x) a2 -> FreshE x (ECoLam a0 a1 a2)
    FEECoLamR :: FreshTy x a0 -> FreshTy x a1 -> FreshE (Succ x) a2 -> FreshE x (ECoLamR a0 a1 a2)
    FEEPack :: FreshTy x a0 -> FreshTy x a1 -> FreshE x a2 -> FreshE x (EPack a0 a1 a2)
    FEEUnpack :: FreshTy x a0 -> FreshE x a1 -> FreshTy x a2 -> FreshE (Succ (Succ x)) a3 -> FreshE x (EUnpack a0 a1 a2 a3)
    FEEObservedCase :: FreshTy x a0 -> FreshE x a1 -> FreshE x a2 -> FreshTy x a3 -> FreshEs (Succ (Succ x)) a4 -> FreshE x (EObservedCase a0 a1 a2 a3 a4)
    FEEObservedField :: FreshTy x a0 -> FreshE x a1 -> FreshE x a2 -> FreshE x (EObservedField a0 a1 a2)
    FEEPrivateField :: FreshTy x a0 -> FreshE x a1 -> FreshE x a2 -> FreshE x (EPrivateField a0 a1 a2)
    FEEUnpackNested :: FreshTy x a0 -> FreshE x a1 -> FreshTy x a2 -> FreshEs (Succ (Succ x)) a3 -> FreshE x (EUnpackNested a0 a1 a2 a3)
    FEEUnpackCase :: FreshTy x a0 -> FreshE x a1 -> FreshTy x a2 -> FreshEs (Succ x) a3 -> FreshE x (EUnpackCase a0 a1 a2 a3)
    FEEUnpackPack :: FreshTy x a0 -> FreshTy x a1 -> FreshE x a2 -> FreshE (Succ (Succ x)) a3 -> FreshE x (EUnpackPack a0 a1 a2 a3)
    FEECoApp :: FreshE x a0 -> FreshCo x a1 -> FreshE x (ECoApp a0 a1)
    FEECoAppR :: FreshE x a0 -> FreshRCo x a1 -> FreshE x (ECoAppR a0 a1)
    FEECast :: FreshE x a0 -> FreshCo x a1 -> FreshE x (ECast a0 a1)
    FEECastR :: FreshE x a0 -> FreshRCo x a1 -> FreshE x (ECastR a0 a1)
    FEECon :: FreshTys x a2 -> FreshTys x a4 -> FreshRArgs x a5 -> FreshEs x a6 -> FreshE x (ECon a0 a1 a2 a3 a4 a5 a6)
    FEECaseLit :: FreshE x a0 -> FreshTy x a1 -> FreshEs (Succ x) a3 -> FreshE (Succ x) a4 -> FreshE x (ECaseLit a0 a1 a2 a3 a4)
    FEECase :: FreshE x a0 -> FreshTy x a1 -> FreshEs x a2 -> FreshE x (ECase a0 a1 a2)
    FEECaseMatch :: FreshE x a0 -> FreshTy x a1 -> FreshE x a2 -> FreshE x a3 -> FreshE x (ECaseMatch a0 a1 a2 a3)
    FEECaseR :: FreshTy x a0 -> FreshE x a1 -> FreshCo x a2 -> FreshTy x a3 -> FreshEs x a4 -> FreshE x (ECaseR a0 a1 a2 a3 a4)
    FEELet :: FreshTy x a0 -> FreshE x a1 -> FreshE (Succ x) a2 -> FreshE x (ELet a0 a1 a2)
    FEEFix :: FreshTy x a0 -> FreshE (Succ x) a1 -> FreshE x (EFix a0 a1)
    FEELit :: FreshE x (ELit a0)
    FEETy :: FreshTy x a0 -> FreshE x (ETy a0)
    FEEAbsurd :: FreshTy x a0 -> FreshCo x a1 -> FreshE x (EAbsurd a0 a1)

-- | See 'FreshTy'.
type FreshEs :: Nat -> List Expr -> Type
data FreshEs x t where
    EsNil :: FreshEs x []
    EsCons :: FreshE x a -> FreshEs x as -> FreshEs x (a : as)

-- | Two adjacent cutoffs act alike on every other variable.
adjacentShiftVar :: Neq c y -> shiftVar (Succ c) y :~: shiftVar c y
adjacentShiftVar (NeqLt (LESucc LEZero)) = Refl
adjacentShiftVar (NeqLt (LESucc (LESucc p))) = case adjacentShiftVar (NeqLt (LESucc p)) of Refl -> Refl
adjacentShiftVar (NeqGt (LESucc LEZero)) = Refl
adjacentShiftVar (NeqGt (LESucc (LESucc p))) = case adjacentShiftVar (NeqGt (LESucc p)) of Refl -> Refl

-- | Moving a shift across a fresh position preserves its result.
adjacentShiftK :: FreshK c t -> shiftKind (Succ c) t :~: shiftKind c t
adjacentShiftK FKKType = Refl
adjacentShiftK FKKUnboxed = Refl
adjacentShiftK (FKKTy p0) = case adjacentShiftTy p0 of
    Refl -> Refl
adjacentShiftK (FKKFun p0 p1 p2) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftK p1 of
        Refl -> case adjacentShiftK p2 of
            Refl -> Refl

-- | Moving a shift across a fresh position preserves its result.
adjacentShiftTy :: FreshTy c t -> shiftTy (Succ c) t :~: shiftTy c t
adjacentShiftTy (FTyVar neq) = case adjacentShiftVar neq of Refl -> Refl
adjacentShiftTy FTyTMatchability = Refl
adjacentShiftTy (FTyTHidden p0) = case adjacentShiftE p0 of
    Refl -> Refl
adjacentShiftTy (FTyTArr p0 p1 p2) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> case adjacentShiftTy p2 of
            Refl -> Refl
adjacentShiftTy (FTyTAll p0 p1 p2) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftK p1 of
        Refl -> case adjacentShiftTy p2 of
            Refl -> Refl
adjacentShiftTy (FTyTExists p1 p2) = case adjacentShiftK p1 of
    Refl -> case adjacentShiftTy p2 of
        Refl -> Refl
adjacentShiftTy (FTyTPi p1 p2) = case adjacentShiftTy p1 of
    Refl -> case adjacentShiftTy p2 of
        Refl -> Refl
adjacentShiftTy (FTyTCoArr p0 p1 p2) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> case adjacentShiftTy p2 of
            Refl -> Refl
adjacentShiftTy (FTyTCoArrR p0 p1 p2) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> case adjacentShiftTy p2 of
            Refl -> Refl
adjacentShiftTy FTyTCon = Refl
adjacentShiftTy (FTyTFam p1) = case adjacentShiftTys p1 of
    Refl -> Refl
adjacentShiftTy FTyTPrim = Refl
adjacentShiftTy (FTyTApp p0 p1) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> Refl
adjacentShiftTy (FTyTCast p0 p1) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftRCo p1 of
        Refl -> Refl
adjacentShiftTy (FTyTCo p0) = case adjacentShiftCo p0 of
    Refl -> Refl
adjacentShiftTy (FTyTPro p2 p3) = case adjacentShiftTys p2 of
    Refl -> case adjacentShiftTys p3 of
        Refl -> Refl
adjacentShiftTy (FTyTTm p0) = case adjacentShiftE p0 of
    Refl -> Refl

-- | Moving a shift across a fresh position preserves its result.
adjacentShiftTys :: FreshTys c t -> shiftTys (Succ c) t :~: shiftTys c t
adjacentShiftTys TysNil = Refl
adjacentShiftTys (TysCons p ps) = case adjacentShiftTy p of
    Refl -> case adjacentShiftTys ps of
        Refl -> Refl

-- | Moving a shift across a fresh position preserves its result.
adjacentShiftCo :: FreshCo c t -> shiftCo (Succ c) t :~: shiftCo c t
adjacentShiftCo (FCoVar neq) = case adjacentShiftVar neq of Refl -> Refl
adjacentShiftCo (FCoCoRefl p0) = case adjacentShiftTy p0 of
    Refl -> Refl
adjacentShiftCo (FCoCoSym p0) = case adjacentShiftCo p0 of
    Refl -> Refl
adjacentShiftCo (FCoCoTrans p0 p1) = case adjacentShiftCo p0 of
    Refl -> case adjacentShiftCo p1 of
        Refl -> Refl
adjacentShiftCo (FCoCoCon p1) = case adjacentShiftCos p1 of
    Refl -> Refl
adjacentShiftCo (FCoCoFamily p2 p3) = case adjacentShiftTys p2 of
    Refl -> case adjacentShiftTys p3 of
        Refl -> Refl
adjacentShiftCo (FCoCoFamilyCong p1) = case adjacentShiftCos p1 of
    Refl -> Refl
adjacentShiftCo (FCoCoApp p0 p1) = case adjacentShiftCo p0 of
    Refl -> case adjacentShiftCo p1 of
        Refl -> Refl
adjacentShiftCo (FCoCoAppL p0) = case adjacentShiftCo p0 of
    Refl -> Refl
adjacentShiftCo (FCoCoAppR p0) = case adjacentShiftCo p0 of
    Refl -> Refl
adjacentShiftCo (FCoCoPro p2 p3) = case adjacentShiftTys p2 of
    Refl -> case adjacentShiftCos p3 of
        Refl -> Refl
adjacentShiftCo (FCoCoStep p0 p1) = case adjacentShiftE p0 of
    Refl -> case adjacentShiftE p1 of
        Refl -> Refl
adjacentShiftCo (FCoCoNth p1) = case adjacentShiftCo p1 of
    Refl -> Refl
adjacentShiftCo (FCoCoField p2 p3 p4 p5) = case adjacentShiftTys p2 of
    Refl -> case adjacentShiftRArgs p3 of
        Refl -> case adjacentShiftEs p4 of
            Refl -> case adjacentShiftCo p5 of
                Refl -> Refl
adjacentShiftCo (FCoCoCall p0 p1) = case adjacentShiftE p0 of
    Refl -> case adjacentShiftCos p1 of
        Refl -> Refl
adjacentShiftCo (FCoCoCase p0 p1 p2) = case adjacentShiftCo p0 of
    Refl -> case adjacentShiftCo p1 of
        Refl -> case adjacentShiftCos p2 of
            Refl -> Refl
adjacentShiftCo (FCoCoCaseR p0 p1 p2 p3 p4 p5) = case adjacentShiftCo p0 of
    Refl -> case adjacentShiftCo p1 of
        Refl -> case adjacentShiftCo p2 of
            Refl -> case adjacentShiftCo p3 of
                Refl -> case adjacentShiftCo p4 of
                    Refl -> case adjacentShiftCos p5 of
                        Refl -> Refl
adjacentShiftCo (FCoCoFieldR p2 p3 p4 p5) = case adjacentShiftTys p2 of
    Refl -> case adjacentShiftRArgs p3 of
        Refl -> case adjacentShiftEs p4 of
            Refl -> case adjacentShiftRCo p5 of
                Refl -> Refl
adjacentShiftCo (FCoCoCoArrL p0) = case adjacentShiftRCo p0 of
    Refl -> Refl
adjacentShiftCo (FCoCoCoArrR p0) = case adjacentShiftRCo p0 of
    Refl -> Refl
adjacentShiftCo (FCoCoAllDom p0) = case adjacentShiftRCo p0 of
    Refl -> Refl
adjacentShiftCo (FCoCoArr p0 p1 p2) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftCo p1 of
        Refl -> case adjacentShiftCo p2 of
            Refl -> Refl
adjacentShiftCo (FCoCoAllIndexDom p0 p1 p2 p3) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> case adjacentShiftCo p2 of
            Refl -> case adjacentShiftTy p3 of
                Refl -> Refl
adjacentShiftCo (FCoCoAllFunFlag p0 p1 p2 p3 p4) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftCo p1 of
        Refl -> case adjacentShiftK p2 of
            Refl -> case adjacentShiftK p3 of
                Refl -> case adjacentShiftTy p4 of
                    Refl -> Refl
adjacentShiftCo (FCoCoAllFunBody p0 p1 p2 p3 p4) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftCo p1 of
        Refl -> case adjacentShiftK p2 of
            Refl -> case adjacentShiftK p3 of
                Refl -> case adjacentShiftTy p4 of
                    Refl -> Refl
adjacentShiftCo (FCoCoAll p0 p1 p2) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftK p1 of
        Refl -> case adjacentShiftCo p2 of
            Refl -> Refl
adjacentShiftCo (FCoCoExists p1) = case adjacentShiftCo p1 of
    Refl -> Refl
adjacentShiftCo (FCoCoPi p2 p3) = case adjacentShiftTy p2 of
    Refl -> case adjacentShiftCo p3 of
        Refl -> Refl
adjacentShiftCo (FCoCoPiD p2 p3) = case adjacentShiftCo p2 of
    Refl -> case adjacentShiftCo p3 of
        Refl -> Refl
adjacentShiftCo (FCoCoPiDom p0) = case adjacentShiftCo p0 of
    Refl -> Refl
adjacentShiftCo (FCoCoDom p0) = case adjacentShiftCo p0 of
    Refl -> Refl
adjacentShiftCo (FCoCoCod p0) = case adjacentShiftCo p0 of
    Refl -> Refl
adjacentShiftCo (FCoCoInst p0 p1) = case adjacentShiftCo p0 of
    Refl -> case adjacentShiftCo p1 of
        Refl -> Refl
adjacentShiftCo (FCoCoInstR p0 p1) = case adjacentShiftCo p0 of
    Refl -> case adjacentShiftCo p1 of
        Refl -> Refl
adjacentShiftCo (FCoCoCoInst p0 p1 p2) = case adjacentShiftCo p0 of
    Refl -> case adjacentShiftCo p1 of
        Refl -> case adjacentShiftCo p2 of
            Refl -> Refl
adjacentShiftCo (FCoCoGRefl p0 p1) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftCo p1 of
        Refl -> Refl
adjacentShiftCo (FCoCoGReflFun p0 p1) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftRCo p1 of
        Refl -> Refl

-- | Moving a shift across a fresh position preserves its result.
adjacentShiftCos :: FreshCos c t -> shiftCos (Succ c) t :~: shiftCos c t
adjacentShiftCos CosNil = Refl
adjacentShiftCos (CosCons p ps) = case adjacentShiftCo p of
    Refl -> case adjacentShiftCos ps of
        Refl -> Refl

-- | Moving a shift across a fresh position preserves its result.
adjacentShiftRCo :: FreshRCo c t -> shiftRCo (Succ c) t :~: shiftRCo c t
adjacentShiftRCo (FRCoVar neq) = case adjacentShiftVar neq of Refl -> Refl
adjacentShiftRCo (FRCoRCoRefl p0) = case adjacentShiftTy p0 of
    Refl -> Refl
adjacentShiftRCo (FRCoRCoReplay p0 p1 p2 p3) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> case adjacentShiftE p2 of
            Refl -> case adjacentShiftE p3 of
                Refl -> Refl
adjacentShiftRCo (FRCoRCoPackPush p0 p1 p2 p3) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> case adjacentShiftE p2 of
            Refl -> case adjacentShiftRCo p3 of
                Refl -> Refl
adjacentShiftRCo (FRCoRCoSym p0) = case adjacentShiftRCo p0 of
    Refl -> Refl
adjacentShiftRCo (FRCoRCoTrans p0 p1) = case adjacentShiftRCo p0 of
    Refl -> case adjacentShiftRCo p1 of
        Refl -> Refl
adjacentShiftRCo (FRCoRCoSub p0) = case adjacentShiftCo p0 of
    Refl -> Refl
adjacentShiftRCo (FRCoRCoNew p1) = case adjacentShiftTys p1 of
    Refl -> Refl
adjacentShiftRCo (FRCoRCoArr p0 p1 p2) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftRCo p1 of
        Refl -> case adjacentShiftRCo p2 of
            Refl -> Refl
adjacentShiftRCo (FRCoRCoAll p0 p1 p2) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftK p1 of
        Refl -> case adjacentShiftRCo p2 of
            Refl -> Refl
adjacentShiftRCo (FRCoRCoExists p1) = case adjacentShiftRCo p1 of
    Refl -> Refl
adjacentShiftRCo (FRCoRCoPi p2 p3) = case adjacentShiftTy p2 of
    Refl -> case adjacentShiftRCo p3 of
        Refl -> Refl
adjacentShiftRCo (FRCoRCoPiD p2 p3) = case adjacentShiftCo p2 of
    Refl -> case adjacentShiftRCo p3 of
        Refl -> Refl
adjacentShiftRCo (FRCoRCoCon p1) = case adjacentShiftRArgs p1 of
    Refl -> Refl
adjacentShiftRCo (FRCoRCoApp p0 p1) = case adjacentShiftRCo p0 of
    Refl -> case adjacentShiftCo p1 of
        Refl -> Refl
adjacentShiftRCo (FRCoRCoDom p0) = case adjacentShiftRCo p0 of
    Refl -> Refl
adjacentShiftRCo (FRCoRCoCod p0) = case adjacentShiftRCo p0 of
    Refl -> Refl
adjacentShiftRCo (FRCoRCoInst p0 p1) = case adjacentShiftRCo p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> Refl
adjacentShiftRCo (FRCoRCoInstK p0 p1) = case adjacentShiftRCo p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> Refl
adjacentShiftRCo (FRCoRCoInstArr p0 p1) = case adjacentShiftRCo p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> Refl
adjacentShiftRCo (FRCoRCoFunDom p0) = case adjacentShiftRCo p0 of
    Refl -> Refl
adjacentShiftRCo (FRCoRCoFunInst p0 p1) = case adjacentShiftRCo p0 of
    Refl -> case adjacentShiftE p1 of
        Refl -> Refl
adjacentShiftRCo (FRCoRCoPiDom p0) = case adjacentShiftRCo p0 of
    Refl -> Refl
adjacentShiftRCo (FRCoRCoInstR p0 p1) = case adjacentShiftRCo p0 of
    Refl -> case adjacentShiftE p1 of
        Refl -> Refl
adjacentShiftRCo (FRCoRCoCoInst p0 p1) = case adjacentShiftRCo p0 of
    Refl -> case adjacentShiftCo p1 of
        Refl -> Refl
adjacentShiftRCo (FRCoRCoRCoArrL p0) = case adjacentShiftRCo p0 of
    Refl -> Refl
adjacentShiftRCo (FRCoRCoRCoArrR p0) = case adjacentShiftRCo p0 of
    Refl -> Refl
adjacentShiftRCo (FRCoRCoRCoInst p0 p1) = case adjacentShiftRCo p0 of
    Refl -> case adjacentShiftRCo p1 of
        Refl -> Refl
adjacentShiftRCo (FRCoRCoField p2 p3 p4 p5) = case adjacentShiftTys p2 of
    Refl -> case adjacentShiftRArgs p3 of
        Refl -> case adjacentShiftEs p4 of
            Refl -> case adjacentShiftRCo p5 of
                Refl -> Refl

-- | Moving a shift across a fresh position preserves its result.
adjacentShiftRArg :: FreshRArg c t -> shiftRArg (Succ c) t :~: shiftRArg c t
adjacentShiftRArg (FRArgRANom p0) = case adjacentShiftCo p0 of
    Refl -> Refl
adjacentShiftRArg (FRArgRARep p0) = case adjacentShiftRCo p0 of
    Refl -> Refl
adjacentShiftRArg (FRArgRAPhant p0 p1) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> Refl

-- | Moving a shift across a fresh position preserves its result.
adjacentShiftRArgs :: FreshRArgs c t -> shiftRArgs (Succ c) t :~: shiftRArgs c t
adjacentShiftRArgs RArgsNil = Refl
adjacentShiftRArgs (RArgsCons p ps) = case adjacentShiftRArg p of
    Refl -> case adjacentShiftRArgs ps of
        Refl -> Refl

-- | Moving a shift across a fresh position preserves its result.
adjacentShiftE :: FreshE c t -> shiftE (Succ c) t :~: shiftE c t
adjacentShiftE (FEVar neq) = case adjacentShiftVar neq of Refl -> Refl
adjacentShiftE FEEMatch = Refl
adjacentShiftE (FEELam p0 p1) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftE p1 of
        Refl -> Refl
adjacentShiftE (FEELamR p1 p2) = case adjacentShiftTy p1 of
    Refl -> case adjacentShiftE p2 of
        Refl -> Refl
adjacentShiftE (FEEApp p0 p1) = case adjacentShiftE p0 of
    Refl -> case adjacentShiftE p1 of
        Refl -> Refl
adjacentShiftE (FEETLam p0 p1) = case adjacentShiftK p0 of
    Refl -> case adjacentShiftE p1 of
        Refl -> Refl
adjacentShiftE (FEETApp p0 p1) = case adjacentShiftE p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> Refl
adjacentShiftE (FEECoLam p0 p1 p2) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> case adjacentShiftE p2 of
            Refl -> Refl
adjacentShiftE (FEECoLamR p0 p1 p2) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> case adjacentShiftE p2 of
            Refl -> Refl
adjacentShiftE (FEEPack p0 p1 p2) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> case adjacentShiftE p2 of
            Refl -> Refl
adjacentShiftE (FEEUnpack p0 p1 p2 p3) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftE p1 of
        Refl -> case adjacentShiftTy p2 of
            Refl -> case adjacentShiftE p3 of
                Refl -> Refl
adjacentShiftE (FEEObservedCase p0 p1 p2 p3 p4) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftE p1 of
        Refl -> case adjacentShiftE p2 of
            Refl -> case adjacentShiftTy p3 of
                Refl -> case adjacentShiftEs p4 of
                    Refl -> Refl
adjacentShiftE (FEEObservedField p0 p1 p2) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftE p1 of
        Refl -> case adjacentShiftE p2 of
            Refl -> Refl
adjacentShiftE (FEEPrivateField p0 p1 p2) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftE p1 of
        Refl -> case adjacentShiftE p2 of
            Refl -> Refl
adjacentShiftE (FEEUnpackNested p0 p1 p2 p3) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftE p1 of
        Refl -> case adjacentShiftTy p2 of
            Refl -> case adjacentShiftEs p3 of
                Refl -> Refl
adjacentShiftE (FEEUnpackCase p0 p1 p2 p3) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftE p1 of
        Refl -> case adjacentShiftTy p2 of
            Refl -> case adjacentShiftEs p3 of
                Refl -> Refl
adjacentShiftE (FEEUnpackPack p0 p1 p2 p3) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> case adjacentShiftE p2 of
            Refl -> case adjacentShiftE p3 of
                Refl -> Refl
adjacentShiftE (FEECoApp p0 p1) = case adjacentShiftE p0 of
    Refl -> case adjacentShiftCo p1 of
        Refl -> Refl
adjacentShiftE (FEECoAppR p0 p1) = case adjacentShiftE p0 of
    Refl -> case adjacentShiftRCo p1 of
        Refl -> Refl
adjacentShiftE (FEECast p0 p1) = case adjacentShiftE p0 of
    Refl -> case adjacentShiftCo p1 of
        Refl -> Refl
adjacentShiftE (FEECastR p0 p1) = case adjacentShiftE p0 of
    Refl -> case adjacentShiftRCo p1 of
        Refl -> Refl
adjacentShiftE (FEECon p2 p4 p5 p6) = case adjacentShiftTys p2 of
    Refl -> case adjacentShiftTys p4 of
        Refl -> case adjacentShiftRArgs p5 of
            Refl -> case adjacentShiftEs p6 of
                Refl -> Refl
adjacentShiftE (FEECaseLit p0 p1 p3 p4) = case adjacentShiftE p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> case adjacentShiftEs p3 of
            Refl -> case adjacentShiftE p4 of
                Refl -> Refl
adjacentShiftE (FEECase p0 p1 p2) = case adjacentShiftE p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> case adjacentShiftEs p2 of
            Refl -> Refl
adjacentShiftE (FEECaseMatch p0 p1 p2 p3) = case adjacentShiftE p0 of
    Refl -> case adjacentShiftTy p1 of
        Refl -> case adjacentShiftE p2 of
            Refl -> case adjacentShiftE p3 of
                Refl -> Refl
adjacentShiftE (FEECaseR p0 p1 p2 p3 p4) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftE p1 of
        Refl -> case adjacentShiftCo p2 of
            Refl -> case adjacentShiftTy p3 of
                Refl -> case adjacentShiftEs p4 of
                    Refl -> Refl
adjacentShiftE (FEELet p0 p1 p2) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftE p1 of
        Refl -> case adjacentShiftE p2 of
            Refl -> Refl
adjacentShiftE (FEEFix p0 p1) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftE p1 of
        Refl -> Refl
adjacentShiftE FEELit = Refl
adjacentShiftE (FEETy p0) = case adjacentShiftTy p0 of
    Refl -> Refl
adjacentShiftE (FEEAbsurd p0 p1) = case adjacentShiftTy p0 of
    Refl -> case adjacentShiftCo p1 of
        Refl -> Refl

-- | Moving a shift across a fresh position preserves its result.
adjacentShiftEs :: FreshEs c t -> shiftEs (Succ c) t :~: shiftEs c t
adjacentShiftEs EsNil = Refl
adjacentShiftEs (EsCons p ps) = case adjacentShiftE p of
    Refl -> case adjacentShiftEs ps of
        Refl -> Refl

-- | 'freshShiftTy' for Kind.
freshShiftK :: forall x t. foreach (c :: Nat) -> FreshK x t -> FreshK (shiftVar c x) (shiftKind c t)
freshShiftK c FKKType = FKKType
freshShiftK c FKKUnboxed = FKKUnboxed
freshShiftK c (FKKTy p0) = FKKTy (freshShiftTy c p0)
freshShiftK c (FKKFun p0 p1 p2) = FKKFun (freshShiftTy c p0) (freshShiftK c p1) (freshShiftK (Succ c) p2)

-- | A shift keeps freshness.
freshShiftTy :: forall x t. foreach (c :: Nat) -> FreshTy x t -> FreshTy (shiftVar c x) (shiftTy c t)
freshShiftTy c (FTyVar n) = FTyVar (neqShift c n)
freshShiftTy c FTyTMatchability = FTyTMatchability
freshShiftTy c (FTyTHidden p0) = FTyTHidden (freshShiftE c p0)
freshShiftTy c (FTyTArr p0 p1 p2) = FTyTArr (freshShiftTy c p0) (freshShiftTy c p1) (freshShiftTy c p2)
freshShiftTy c (FTyTAll p0 p1 p2) = FTyTAll (freshShiftTy c p0) (freshShiftK c p1) (freshShiftTy (Succ c) p2)
freshShiftTy c (FTyTExists p1 p2) = FTyTExists (freshShiftK c p1) (freshShiftTy (Succ c) p2)
freshShiftTy c (FTyTPi p1 p2) = FTyTPi (freshShiftTy c p1) (freshShiftTy (Succ c) p2)
freshShiftTy c (FTyTCoArr p0 p1 p2) = FTyTCoArr (freshShiftTy c p0) (freshShiftTy c p1) (freshShiftTy (Succ c) p2)
freshShiftTy c (FTyTCoArrR p0 p1 p2) = FTyTCoArrR (freshShiftTy c p0) (freshShiftTy c p1) (freshShiftTy (Succ c) p2)
freshShiftTy c FTyTCon = FTyTCon
freshShiftTy c (FTyTFam p1) = FTyTFam (freshShiftTys c p1)
freshShiftTy c FTyTPrim = FTyTPrim
freshShiftTy c (FTyTApp p0 p1) = FTyTApp (freshShiftTy c p0) (freshShiftTy c p1)
freshShiftTy c (FTyTCast p0 p1) = FTyTCast (freshShiftTy c p0) (freshShiftRCo c p1)
freshShiftTy c (FTyTCo p0) = FTyTCo (freshShiftCo c p0)
freshShiftTy c (FTyTPro p2 p3) = FTyTPro (freshShiftTys c p2) (freshShiftTys c p3)
freshShiftTy c (FTyTTm p0) = FTyTTm (freshShiftE c p0)

-- | 'freshShiftTy' for List Ty.
freshShiftTys :: forall x t. foreach (c :: Nat) -> FreshTys x t -> FreshTys (shiftVar c x) (shiftTys c t)
freshShiftTys c TysNil = TysNil
freshShiftTys c (TysCons p q) = TysCons (freshShiftTy c p) (freshShiftTys c q)

-- | 'freshShiftTy' for Co.
freshShiftCo :: forall x t. foreach (c :: Nat) -> FreshCo x t -> FreshCo (shiftVar c x) (shiftCo c t)
freshShiftCo c (FCoVar n) = FCoVar (neqShift c n)
freshShiftCo c (FCoCoRefl p0) = FCoCoRefl (freshShiftTy c p0)
freshShiftCo c (FCoCoSym p0) = FCoCoSym (freshShiftCo c p0)
freshShiftCo c (FCoCoTrans p0 p1) = FCoCoTrans (freshShiftCo c p0) (freshShiftCo c p1)
freshShiftCo c (FCoCoCon p1) = FCoCoCon (freshShiftCos c p1)
freshShiftCo c (FCoCoFamily p2 p3) = FCoCoFamily (freshShiftTys c p2) (freshShiftTys c p3)
freshShiftCo c (FCoCoFamilyCong p1) = FCoCoFamilyCong (freshShiftCos c p1)
freshShiftCo c (FCoCoApp p0 p1) = FCoCoApp (freshShiftCo c p0) (freshShiftCo c p1)
freshShiftCo c (FCoCoAppL p0) = FCoCoAppL (freshShiftCo c p0)
freshShiftCo c (FCoCoAppR p0) = FCoCoAppR (freshShiftCo c p0)
freshShiftCo c (FCoCoPro p2 p3) = FCoCoPro (freshShiftTys c p2) (freshShiftCos c p3)
freshShiftCo c (FCoCoStep p0 p1) = FCoCoStep (freshShiftE c p0) (freshShiftE c p1)
freshShiftCo c (FCoCoNth p1) = FCoCoNth (freshShiftCo c p1)
freshShiftCo c (FCoCoField p2 p3 p4 p5) = FCoCoField (freshShiftTys c p2) (freshShiftRArgs c p3) (freshShiftEs c p4) (freshShiftCo c p5)
freshShiftCo c (FCoCoCall p0 p1) = FCoCoCall (freshShiftE c p0) (freshShiftCos c p1)
freshShiftCo c (FCoCoCase p0 p1 p2) = FCoCoCase (freshShiftCo c p0) (freshShiftCo c p1) (freshShiftCos c p2)
freshShiftCo c (FCoCoCaseR p0 p1 p2 p3 p4 p5) = FCoCoCaseR (freshShiftCo c p0) (freshShiftCo c p1) (freshShiftCo c p2) (freshShiftCo c p3) (freshShiftCo c p4) (freshShiftCos c p5)
freshShiftCo c (FCoCoFieldR p2 p3 p4 p5) = FCoCoFieldR (freshShiftTys c p2) (freshShiftRArgs c p3) (freshShiftEs c p4) (freshShiftRCo c p5)
freshShiftCo c (FCoCoCoArrL p0) = FCoCoCoArrL (freshShiftRCo c p0)
freshShiftCo c (FCoCoCoArrR p0) = FCoCoCoArrR (freshShiftRCo c p0)
freshShiftCo c (FCoCoAllDom p0) = FCoCoAllDom (freshShiftRCo c p0)
freshShiftCo c (FCoCoArr p0 p1 p2) = FCoCoArr (freshShiftTy c p0) (freshShiftCo c p1) (freshShiftCo c p2)
freshShiftCo c (FCoCoAllIndexDom p0 p1 p2 p3) = FCoCoAllIndexDom (freshShiftTy c p0) (freshShiftTy c p1) (freshShiftCo c p2) (freshShiftTy c p3)
freshShiftCo c (FCoCoAllFunFlag p0 p1 p2 p3 p4) = FCoCoAllFunFlag (freshShiftTy c p0) (freshShiftCo c p1) (freshShiftK c p2) (freshShiftK (Succ c) p3) (freshShiftTy c p4)
freshShiftCo c (FCoCoAllFunBody p0 p1 p2 p3 p4) = FCoCoAllFunBody (freshShiftTy c p0) (freshShiftCo c p1) (freshShiftK c p2) (freshShiftK (Succ c) p3) (freshShiftTy (Succ c) p4)
freshShiftCo c (FCoCoAll p0 p1 p2) = FCoCoAll (freshShiftTy c p0) (freshShiftK c p1) (freshShiftCo (Succ c) p2)
freshShiftCo c (FCoCoExists p1) = FCoCoExists (freshShiftCo c p1)
freshShiftCo c (FCoCoPi p2 p3) = FCoCoPi (freshShiftTy c p2) (freshShiftCo (Succ c) p3)
freshShiftCo c (FCoCoPiD p2 p3) = FCoCoPiD (freshShiftCo c p2) (freshShiftCo (Succ c) p3)
freshShiftCo c (FCoCoPiDom p0) = FCoCoPiDom (freshShiftCo c p0)
freshShiftCo c (FCoCoDom p0) = FCoCoDom (freshShiftCo c p0)
freshShiftCo c (FCoCoCod p0) = FCoCoCod (freshShiftCo c p0)
freshShiftCo c (FCoCoInst p0 p1) = FCoCoInst (freshShiftCo c p0) (freshShiftCo c p1)
freshShiftCo c (FCoCoInstR p0 p1) = FCoCoInstR (freshShiftCo c p0) (freshShiftCo c p1)
freshShiftCo c (FCoCoCoInst p0 p1 p2) = FCoCoCoInst (freshShiftCo c p0) (freshShiftCo c p1) (freshShiftCo c p2)
freshShiftCo c (FCoCoGRefl p0 p1) = FCoCoGRefl (freshShiftTy c p0) (freshShiftCo c p1)
freshShiftCo c (FCoCoGReflFun p0 p1) = FCoCoGReflFun (freshShiftTy c p0) (freshShiftRCo c p1)

-- | 'freshShiftTy' for List Co.
freshShiftCos :: forall x t. foreach (c :: Nat) -> FreshCos x t -> FreshCos (shiftVar c x) (shiftCos c t)
freshShiftCos c CosNil = CosNil
freshShiftCos c (CosCons p q) = CosCons (freshShiftCo c p) (freshShiftCos c q)

-- | 'freshShiftTy' for RCo.
freshShiftRCo :: forall x t. foreach (c :: Nat) -> FreshRCo x t -> FreshRCo (shiftVar c x) (shiftRCo c t)
freshShiftRCo c (FRCoVar n) = FRCoVar (neqShift c n)
freshShiftRCo c (FRCoRCoRefl p0) = FRCoRCoRefl (freshShiftTy c p0)
freshShiftRCo c (FRCoRCoReplay p0 p1 p2 p3) = FRCoRCoReplay (freshShiftTy c p0) (freshShiftTy c p1) (freshShiftE c p2) (freshShiftE c p3)
freshShiftRCo c (FRCoRCoPackPush p0 p1 p2 p3) = FRCoRCoPackPush (freshShiftTy c p0) (freshShiftTy c p1) (freshShiftE c p2) (freshShiftRCo c p3)
freshShiftRCo c (FRCoRCoSym p0) = FRCoRCoSym (freshShiftRCo c p0)
freshShiftRCo c (FRCoRCoTrans p0 p1) = FRCoRCoTrans (freshShiftRCo c p0) (freshShiftRCo c p1)
freshShiftRCo c (FRCoRCoSub p0) = FRCoRCoSub (freshShiftCo c p0)
freshShiftRCo c (FRCoRCoNew p1) = FRCoRCoNew (freshShiftTys c p1)
freshShiftRCo c (FRCoRCoArr p0 p1 p2) = FRCoRCoArr (freshShiftTy c p0) (freshShiftRCo c p1) (freshShiftRCo c p2)
freshShiftRCo c (FRCoRCoAll p0 p1 p2) = FRCoRCoAll (freshShiftTy c p0) (freshShiftK c p1) (freshShiftRCo (Succ c) p2)
freshShiftRCo c (FRCoRCoExists p1) = FRCoRCoExists (freshShiftRCo c p1)
freshShiftRCo c (FRCoRCoPi p2 p3) = FRCoRCoPi (freshShiftTy c p2) (freshShiftRCo (Succ c) p3)
freshShiftRCo c (FRCoRCoPiD p2 p3) = FRCoRCoPiD (freshShiftCo c p2) (freshShiftRCo (Succ c) p3)
freshShiftRCo c (FRCoRCoCon p1) = FRCoRCoCon (freshShiftRArgs c p1)
freshShiftRCo c (FRCoRCoApp p0 p1) = FRCoRCoApp (freshShiftRCo c p0) (freshShiftCo c p1)
freshShiftRCo c (FRCoRCoDom p0) = FRCoRCoDom (freshShiftRCo c p0)
freshShiftRCo c (FRCoRCoCod p0) = FRCoRCoCod (freshShiftRCo c p0)
freshShiftRCo c (FRCoRCoInst p0 p1) = FRCoRCoInst (freshShiftRCo c p0) (freshShiftTy c p1)
freshShiftRCo c (FRCoRCoInstK p0 p1) = FRCoRCoInstK (freshShiftRCo c p0) (freshShiftTy c p1)
freshShiftRCo c (FRCoRCoInstArr p0 p1) = FRCoRCoInstArr (freshShiftRCo c p0) (freshShiftTy c p1)
freshShiftRCo c (FRCoRCoFunDom p0) = FRCoRCoFunDom (freshShiftRCo c p0)
freshShiftRCo c (FRCoRCoFunInst p0 p1) = FRCoRCoFunInst (freshShiftRCo c p0) (freshShiftE c p1)
freshShiftRCo c (FRCoRCoPiDom p0) = FRCoRCoPiDom (freshShiftRCo c p0)
freshShiftRCo c (FRCoRCoInstR p0 p1) = FRCoRCoInstR (freshShiftRCo c p0) (freshShiftE c p1)
freshShiftRCo c (FRCoRCoCoInst p0 p1) = FRCoRCoCoInst (freshShiftRCo c p0) (freshShiftCo c p1)
freshShiftRCo c (FRCoRCoRCoArrL p0) = FRCoRCoRCoArrL (freshShiftRCo c p0)
freshShiftRCo c (FRCoRCoRCoArrR p0) = FRCoRCoRCoArrR (freshShiftRCo c p0)
freshShiftRCo c (FRCoRCoRCoInst p0 p1) = FRCoRCoRCoInst (freshShiftRCo c p0) (freshShiftRCo c p1)
freshShiftRCo c (FRCoRCoField p2 p3 p4 p5) = FRCoRCoField (freshShiftTys c p2) (freshShiftRArgs c p3) (freshShiftEs c p4) (freshShiftRCo c p5)

-- | 'freshShiftTy' for RArg.
freshShiftRArg :: forall x t. foreach (c :: Nat) -> FreshRArg x t -> FreshRArg (shiftVar c x) (shiftRArg c t)
freshShiftRArg c (FRArgRANom p0) = FRArgRANom (freshShiftCo c p0)
freshShiftRArg c (FRArgRARep p0) = FRArgRARep (freshShiftRCo c p0)
freshShiftRArg c (FRArgRAPhant p0 p1) = FRArgRAPhant (freshShiftTy c p0) (freshShiftTy c p1)

-- | 'freshShiftTy' for List RArg.
freshShiftRArgs :: forall x t. foreach (c :: Nat) -> FreshRArgs x t -> FreshRArgs (shiftVar c x) (shiftRArgs c t)
freshShiftRArgs c RArgsNil = RArgsNil
freshShiftRArgs c (RArgsCons p q) = RArgsCons (freshShiftRArg c p) (freshShiftRArgs c q)

-- | 'freshShiftTy' for Expr.
freshShiftE :: forall x t. foreach (c :: Nat) -> FreshE x t -> FreshE (shiftVar c x) (shiftE c t)
freshShiftE c (FEVar n) = FEVar (neqShift c n)
freshShiftE c FEEMatch = FEEMatch
freshShiftE c (FEELam p0 p1) = FEELam (freshShiftTy c p0) (freshShiftE (Succ c) p1)
freshShiftE c (FEELamR p1 p2) = FEELamR (freshShiftTy c p1) (freshShiftE (Succ c) p2)
freshShiftE c (FEEApp p0 p1) = FEEApp (freshShiftE c p0) (freshShiftE c p1)
freshShiftE c (FEETLam p0 p1) = FEETLam (freshShiftK c p0) (freshShiftE (Succ c) p1)
freshShiftE c (FEETApp p0 p1) = FEETApp (freshShiftE c p0) (freshShiftTy c p1)
freshShiftE c (FEECoLam p0 p1 p2) = FEECoLam (freshShiftTy c p0) (freshShiftTy c p1) (freshShiftE (Succ c) p2)
freshShiftE c (FEECoLamR p0 p1 p2) = FEECoLamR (freshShiftTy c p0) (freshShiftTy c p1) (freshShiftE (Succ c) p2)
freshShiftE c (FEEPack p0 p1 p2) = FEEPack (freshShiftTy c p0) (freshShiftTy c p1) (freshShiftE c p2)
freshShiftE c (FEEUnpack p0 p1 p2 p3) = FEEUnpack (freshShiftTy c p0) (freshShiftE c p1) (freshShiftTy c p2) (freshShiftE (Succ (Succ c)) p3)
freshShiftE c (FEEObservedCase p0 p1 p2 p3 p4) = FEEObservedCase (freshShiftTy c p0) (freshShiftE c p1) (freshShiftE c p2) (freshShiftTy c p3) (freshShiftEs (Succ (Succ c)) p4)
freshShiftE c (FEEObservedField p0 p1 p2) = FEEObservedField (freshShiftTy c p0) (freshShiftE c p1) (freshShiftE c p2)
freshShiftE c (FEEPrivateField p0 p1 p2) = FEEPrivateField (freshShiftTy c p0) (freshShiftE c p1) (freshShiftE c p2)
freshShiftE c (FEEUnpackNested p0 p1 p2 p3) = FEEUnpackNested (freshShiftTy c p0) (freshShiftE c p1) (freshShiftTy c p2) (freshShiftEs (Succ (Succ c)) p3)
freshShiftE c (FEEUnpackCase p0 p1 p2 p3) = FEEUnpackCase (freshShiftTy c p0) (freshShiftE c p1) (freshShiftTy c p2) (freshShiftEs (Succ c) p3)
freshShiftE c (FEEUnpackPack p0 p1 p2 p3) = FEEUnpackPack (freshShiftTy c p0) (freshShiftTy c p1) (freshShiftE c p2) (freshShiftE (Succ (Succ c)) p3)
freshShiftE c (FEECoApp p0 p1) = FEECoApp (freshShiftE c p0) (freshShiftCo c p1)
freshShiftE c (FEECoAppR p0 p1) = FEECoAppR (freshShiftE c p0) (freshShiftRCo c p1)
freshShiftE c (FEECast p0 p1) = FEECast (freshShiftE c p0) (freshShiftCo c p1)
freshShiftE c (FEECastR p0 p1) = FEECastR (freshShiftE c p0) (freshShiftRCo c p1)
freshShiftE c (FEECon p2 p4 p5 p6) = FEECon (freshShiftTys c p2) (freshShiftTys c p4) (freshShiftRArgs c p5) (freshShiftEs c p6)
freshShiftE c (FEECaseLit p0 p1 p3 p4) = FEECaseLit (freshShiftE c p0) (freshShiftTy c p1) (freshShiftEs (Succ c) p3) (freshShiftE (Succ c) p4)
freshShiftE c (FEECase p0 p1 p2) = FEECase (freshShiftE c p0) (freshShiftTy c p1) (freshShiftEs c p2)
freshShiftE c (FEECaseMatch p0 p1 p2 p3) = FEECaseMatch (freshShiftE c p0) (freshShiftTy c p1) (freshShiftE c p2) (freshShiftE c p3)
freshShiftE c (FEECaseR p0 p1 p2 p3 p4) = FEECaseR (freshShiftTy c p0) (freshShiftE c p1) (freshShiftCo c p2) (freshShiftTy c p3) (freshShiftEs c p4)
freshShiftE c (FEELet p0 p1 p2) = FEELet (freshShiftTy c p0) (freshShiftE c p1) (freshShiftE (Succ c) p2)
freshShiftE c (FEEFix p0 p1) = FEEFix (freshShiftTy c p0) (freshShiftE (Succ c) p1)
freshShiftE c FEELit = FEELit
freshShiftE c (FEETy p0) = FEETy (freshShiftTy c p0)
freshShiftE c (FEEAbsurd p0 p1) = FEEAbsurd (freshShiftTy c p0) (freshShiftCo c p1)

-- | 'freshShiftTy' for List Expr.
freshShiftEs :: forall x t. foreach (c :: Nat) -> FreshEs x t -> FreshEs (shiftVar c x) (shiftEs c t)
freshShiftEs c EsNil = EsNil
freshShiftEs c (EsCons p q) = EsCons (freshShiftE c p) (freshShiftEs c q)

-- | 'freshIndepTy' for Kind.
freshIndepK :: forall s s' c t. FreshK c t -> substKind c s t :~: substKind c s' t
freshIndepK FKKType = Refl
freshIndepK FKKUnboxed = Refl
freshIndepK (FKKTy p0) = case freshIndepTy @s @s' p0 of
    Refl -> Refl
freshIndepK (FKKFun p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepK @s @s' p1 of
        Refl -> case freshIndepK @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl

-- | A substitution at a fresh variable does not depend on the replacements.
freshIndepTy :: forall s s' c t. FreshTy c t -> substTy c s t :~: substTy c s' t
freshIndepTy (FTyVar n) = case neqThick n of
    Thicked Refl -> Refl
freshIndepTy FTyTMatchability = Refl
freshIndepTy (FTyTHidden p0) = case freshIndepE @s @s' p0 of
    Refl -> Refl
freshIndepTy (FTyTArr p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepTy @s @s' p2 of
            Refl -> Refl
freshIndepTy (FTyTAll p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepK @s @s' p1 of
        Refl -> case freshIndepTy @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl
freshIndepTy (FTyTExists p1 p2) = case freshIndepK @s @s' p1 of
    Refl -> case freshIndepTy @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
        Refl -> Refl
freshIndepTy (FTyTPi p1 p2) = case freshIndepTy @s @s' p1 of
    Refl -> case freshIndepTy @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
        Refl -> Refl
freshIndepTy (FTyTCoArr p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepTy @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl
freshIndepTy (FTyTCoArrR p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepTy @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl
freshIndepTy FTyTCon = Refl
freshIndepTy (FTyTFam p1) = case freshIndepTys @s @s' p1 of
    Refl -> Refl
freshIndepTy FTyTPrim = Refl
freshIndepTy (FTyTApp p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> Refl
freshIndepTy (FTyTCast p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepRCo @s @s' p1 of
        Refl -> Refl
freshIndepTy (FTyTCo p0) = case freshIndepCo @s @s' p0 of
    Refl -> Refl
freshIndepTy (FTyTPro p2 p3) = case freshIndepTys @s @s' p2 of
    Refl -> case freshIndepTys @s @s' p3 of
        Refl -> Refl
freshIndepTy (FTyTTm p0) = case freshIndepE @s @s' p0 of
    Refl -> Refl

-- | 'freshIndepTy' for List Ty.
freshIndepTys :: forall s s' c t. FreshTys c t -> substTys c s t :~: substTys c s' t
freshIndepTys TysNil = Refl
freshIndepTys (TysCons p q) = case freshIndepTy @s @s' p of
    Refl -> case freshIndepTys @s @s' q of
        Refl -> Refl

-- | 'freshIndepTy' for Co.
freshIndepCo :: forall s s' c t. FreshCo c t -> substCo c s t :~: substCo c s' t
freshIndepCo (FCoVar n) = case neqThick n of
    Thicked Refl -> Refl
freshIndepCo (FCoCoRefl p0) = case freshIndepTy @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoSym p0) = case freshIndepCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoTrans p0 p1) = case freshIndepCo @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl
freshIndepCo (FCoCoCon p1) = case freshIndepCos @s @s' p1 of
    Refl -> Refl
freshIndepCo (FCoCoFamily p2 p3) = case freshIndepTys @s @s' p2 of
    Refl -> case freshIndepTys @s @s' p3 of
        Refl -> Refl
freshIndepCo (FCoCoFamilyCong p1) = case freshIndepCos @s @s' p1 of
    Refl -> Refl
freshIndepCo (FCoCoApp p0 p1) = case freshIndepCo @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl
freshIndepCo (FCoCoAppL p0) = case freshIndepCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoAppR p0) = case freshIndepCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoPro p2 p3) = case freshIndepTys @s @s' p2 of
    Refl -> case freshIndepCos @s @s' p3 of
        Refl -> Refl
freshIndepCo (FCoCoStep p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> Refl
freshIndepCo (FCoCoNth p1) = case freshIndepCo @s @s' p1 of
    Refl -> Refl
freshIndepCo (FCoCoField p2 p3 p4 p5) = case freshIndepTys @s @s' p2 of
    Refl -> case freshIndepRArgs @s @s' p3 of
        Refl -> case freshIndepEs @s @s' p4 of
            Refl -> case freshIndepCo @s @s' p5 of
                Refl -> Refl
freshIndepCo (FCoCoCall p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepCos @s @s' p1 of
        Refl -> Refl
freshIndepCo (FCoCoCase p0 p1 p2) = case freshIndepCo @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> case freshIndepCos @s @s' p2 of
            Refl -> Refl
freshIndepCo (FCoCoCaseR p0 p1 p2 p3 p4 p5) = case freshIndepCo @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> case freshIndepCo @s @s' p2 of
            Refl -> case freshIndepCo @s @s' p3 of
                Refl -> case freshIndepCo @s @s' p4 of
                    Refl -> case freshIndepCos @s @s' p5 of
                        Refl -> Refl
freshIndepCo (FCoCoFieldR p2 p3 p4 p5) = case freshIndepTys @s @s' p2 of
    Refl -> case freshIndepRArgs @s @s' p3 of
        Refl -> case freshIndepEs @s @s' p4 of
            Refl -> case freshIndepRCo @s @s' p5 of
                Refl -> Refl
freshIndepCo (FCoCoCoArrL p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoCoArrR p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoAllDom p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoArr p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> case freshIndepCo @s @s' p2 of
            Refl -> Refl
freshIndepCo (FCoCoAllIndexDom p0 p1 p2 p3) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepCo @s @s' p2 of
            Refl -> case freshIndepTy @s @s' p3 of
                Refl -> Refl
freshIndepCo (FCoCoAllFunFlag p0 p1 p2 p3 p4) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> case freshIndepK @s @s' p2 of
            Refl -> case freshIndepK @(shiftRepl Zero s) @(shiftRepl Zero s') p3 of
                Refl -> case freshIndepTy @s @s' p4 of
                    Refl -> Refl
freshIndepCo (FCoCoAllFunBody p0 p1 p2 p3 p4) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> case freshIndepK @s @s' p2 of
            Refl -> case freshIndepK @(shiftRepl Zero s) @(shiftRepl Zero s') p3 of
                Refl -> case freshIndepTy @(shiftRepl Zero s) @(shiftRepl Zero s') p4 of
                    Refl -> Refl
freshIndepCo (FCoCoAll p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepK @s @s' p1 of
        Refl -> case freshIndepCo @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl
freshIndepCo (FCoCoExists p1) = case freshIndepCo @s @s' p1 of
    Refl -> Refl
freshIndepCo (FCoCoPi p2 p3) = case freshIndepTy @s @s' p2 of
    Refl -> case freshIndepCo @(shiftRepl Zero s) @(shiftRepl Zero s') p3 of
        Refl -> Refl
freshIndepCo (FCoCoPiD p2 p3) = case freshIndepCo @s @s' p2 of
    Refl -> case freshIndepCo @(shiftRepl Zero s) @(shiftRepl Zero s') p3 of
        Refl -> Refl
freshIndepCo (FCoCoPiDom p0) = case freshIndepCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoDom p0) = case freshIndepCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoCod p0) = case freshIndepCo @s @s' p0 of
    Refl -> Refl
freshIndepCo (FCoCoInst p0 p1) = case freshIndepCo @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl
freshIndepCo (FCoCoInstR p0 p1) = case freshIndepCo @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl
freshIndepCo (FCoCoCoInst p0 p1 p2) = case freshIndepCo @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> case freshIndepCo @s @s' p2 of
            Refl -> Refl
freshIndepCo (FCoCoGRefl p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl
freshIndepCo (FCoCoGReflFun p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepRCo @s @s' p1 of
        Refl -> Refl

-- | 'freshIndepTy' for List Co.
freshIndepCos :: forall s s' c t. FreshCos c t -> substCos c s t :~: substCos c s' t
freshIndepCos CosNil = Refl
freshIndepCos (CosCons p q) = case freshIndepCo @s @s' p of
    Refl -> case freshIndepCos @s @s' q of
        Refl -> Refl

-- | 'freshIndepTy' for RCo.
freshIndepRCo :: forall s s' c t. FreshRCo c t -> substRCo c s t :~: substRCo c s' t
freshIndepRCo (FRCoVar n) = case neqThick n of
    Thicked Refl -> Refl
freshIndepRCo (FRCoRCoRefl p0) = case freshIndepTy @s @s' p0 of
    Refl -> Refl
freshIndepRCo (FRCoRCoReplay p0 p1 p2 p3) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepE @s @s' p2 of
            Refl -> case freshIndepE @s @s' p3 of
                Refl -> Refl
freshIndepRCo (FRCoRCoPackPush p0 p1 p2 p3) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepE @s @s' p2 of
            Refl -> case freshIndepRCo @s @s' p3 of
                Refl -> Refl
freshIndepRCo (FRCoRCoSym p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepRCo (FRCoRCoTrans p0 p1) = case freshIndepRCo @s @s' p0 of
    Refl -> case freshIndepRCo @s @s' p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoSub p0) = case freshIndepCo @s @s' p0 of
    Refl -> Refl
freshIndepRCo (FRCoRCoNew p1) = case freshIndepTys @s @s' p1 of
    Refl -> Refl
freshIndepRCo (FRCoRCoArr p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepRCo @s @s' p1 of
        Refl -> case freshIndepRCo @s @s' p2 of
            Refl -> Refl
freshIndepRCo (FRCoRCoAll p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepK @s @s' p1 of
        Refl -> case freshIndepRCo @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl
freshIndepRCo (FRCoRCoExists p1) = case freshIndepRCo @s @s' p1 of
    Refl -> Refl
freshIndepRCo (FRCoRCoPi p2 p3) = case freshIndepTy @s @s' p2 of
    Refl -> case freshIndepRCo @(shiftRepl Zero s) @(shiftRepl Zero s') p3 of
        Refl -> Refl
freshIndepRCo (FRCoRCoPiD p2 p3) = case freshIndepCo @s @s' p2 of
    Refl -> case freshIndepRCo @(shiftRepl Zero s) @(shiftRepl Zero s') p3 of
        Refl -> Refl
freshIndepRCo (FRCoRCoCon p1) = case freshIndepRArgs @s @s' p1 of
    Refl -> Refl
freshIndepRCo (FRCoRCoApp p0 p1) = case freshIndepRCo @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoDom p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepRCo (FRCoRCoCod p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepRCo (FRCoRCoInst p0 p1) = case freshIndepRCo @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoInstK p0 p1) = case freshIndepRCo @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoInstArr p0 p1) = case freshIndepRCo @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoFunDom p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepRCo (FRCoRCoFunInst p0 p1) = case freshIndepRCo @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoPiDom p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepRCo (FRCoRCoInstR p0 p1) = case freshIndepRCo @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoCoInst p0 p1) = case freshIndepRCo @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoRCoArrL p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepRCo (FRCoRCoRCoArrR p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepRCo (FRCoRCoRCoInst p0 p1) = case freshIndepRCo @s @s' p0 of
    Refl -> case freshIndepRCo @s @s' p1 of
        Refl -> Refl
freshIndepRCo (FRCoRCoField p2 p3 p4 p5) = case freshIndepTys @s @s' p2 of
    Refl -> case freshIndepRArgs @s @s' p3 of
        Refl -> case freshIndepEs @s @s' p4 of
            Refl -> case freshIndepRCo @s @s' p5 of
                Refl -> Refl

-- | 'freshIndepTy' for RArg.
freshIndepRArg :: forall s s' c t. FreshRArg c t -> substRArg c s t :~: substRArg c s' t
freshIndepRArg (FRArgRANom p0) = case freshIndepCo @s @s' p0 of
    Refl -> Refl
freshIndepRArg (FRArgRARep p0) = case freshIndepRCo @s @s' p0 of
    Refl -> Refl
freshIndepRArg (FRArgRAPhant p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> Refl

-- | 'freshIndepTy' for List RArg.
freshIndepRArgs :: forall s s' c t. FreshRArgs c t -> substRArgs c s t :~: substRArgs c s' t
freshIndepRArgs RArgsNil = Refl
freshIndepRArgs (RArgsCons p q) = case freshIndepRArg @s @s' p of
    Refl -> case freshIndepRArgs @s @s' q of
        Refl -> Refl

-- | 'freshIndepTy' for Expr.
freshIndepE :: forall s s' c t. FreshE c t -> substE c s t :~: substE c s' t
freshIndepE (FEVar n) = case neqThick n of
    Thicked Refl -> Refl
freshIndepE FEEMatch = Refl
freshIndepE (FEELam p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p1 of
        Refl -> Refl
freshIndepE (FEELamR p1 p2) = case freshIndepTy @s @s' p1 of
    Refl -> case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
        Refl -> Refl
freshIndepE (FEEApp p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> Refl
freshIndepE (FEETLam p0 p1) = case freshIndepK @s @s' p0 of
    Refl -> case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p1 of
        Refl -> Refl
freshIndepE (FEETApp p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> Refl
freshIndepE (FEECoLam p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl
freshIndepE (FEECoLamR p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl
freshIndepE (FEEPack p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepE @s @s' p2 of
            Refl -> Refl
freshIndepE (FEEUnpack p0 p1 p2 p3) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> case freshIndepTy @s @s' p2 of
            Refl -> case freshIndepE @(shiftRepl Zero (shiftRepl Zero s)) @(shiftRepl Zero (shiftRepl Zero s')) p3 of
                Refl -> Refl
freshIndepE (FEEObservedCase p0 p1 p2 p3 p4) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> case freshIndepE @s @s' p2 of
            Refl -> case freshIndepTy @s @s' p3 of
                Refl -> case freshIndepEs @(shiftRepl Zero (shiftRepl Zero s)) @(shiftRepl Zero (shiftRepl Zero s')) p4 of
                    Refl -> Refl
freshIndepE (FEEObservedField p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> case freshIndepE @s @s' p2 of
            Refl -> Refl
freshIndepE (FEEPrivateField p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> case freshIndepE @s @s' p2 of
            Refl -> Refl
freshIndepE (FEEUnpackNested p0 p1 p2 p3) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> case freshIndepTy @s @s' p2 of
            Refl -> case freshIndepEs @(shiftRepl Zero (shiftRepl Zero s)) @(shiftRepl Zero (shiftRepl Zero s')) p3 of
                Refl -> Refl
freshIndepE (FEEUnpackCase p0 p1 p2 p3) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> case freshIndepTy @s @s' p2 of
            Refl -> case freshIndepEs @(shiftRepl Zero s) @(shiftRepl Zero s') p3 of
                Refl -> Refl
freshIndepE (FEEUnpackPack p0 p1 p2 p3) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepE @s @s' p2 of
            Refl -> case freshIndepE @(shiftRepl Zero (shiftRepl Zero s)) @(shiftRepl Zero (shiftRepl Zero s')) p3 of
                Refl -> Refl
freshIndepE (FEECoApp p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl
freshIndepE (FEECoAppR p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepRCo @s @s' p1 of
        Refl -> Refl
freshIndepE (FEECast p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl
freshIndepE (FEECastR p0 p1) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepRCo @s @s' p1 of
        Refl -> Refl
freshIndepE (FEECon p2 p4 p5 p6) = case freshIndepTys @s @s' p2 of
    Refl -> case freshIndepTys @s @s' p4 of
        Refl -> case freshIndepRArgs @s @s' p5 of
            Refl -> case freshIndepEs @s @s' p6 of
                Refl -> Refl
freshIndepE (FEECaseLit p0 p1 p3 p4) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepEs @(shiftRepl Zero s) @(shiftRepl Zero s') p3 of
            Refl -> case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p4 of
                Refl -> Refl
freshIndepE (FEECase p0 p1 p2) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepEs @s @s' p2 of
            Refl -> Refl
freshIndepE (FEECaseMatch p0 p1 p2 p3) = case freshIndepE @s @s' p0 of
    Refl -> case freshIndepTy @s @s' p1 of
        Refl -> case freshIndepE @s @s' p2 of
            Refl -> case freshIndepE @s @s' p3 of
                Refl -> Refl
freshIndepE (FEECaseR p0 p1 p2 p3 p4) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> case freshIndepCo @s @s' p2 of
            Refl -> case freshIndepTy @s @s' p3 of
                Refl -> case freshIndepEs @s @s' p4 of
                    Refl -> Refl
freshIndepE (FEELet p0 p1 p2) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepE @s @s' p1 of
        Refl -> case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p2 of
            Refl -> Refl
freshIndepE (FEEFix p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepE @(shiftRepl Zero s) @(shiftRepl Zero s') p1 of
        Refl -> Refl
freshIndepE FEELit = Refl
freshIndepE (FEETy p0) = case freshIndepTy @s @s' p0 of
    Refl -> Refl
freshIndepE (FEEAbsurd p0 p1) = case freshIndepTy @s @s' p0 of
    Refl -> case freshIndepCo @s @s' p1 of
        Refl -> Refl

-- | 'freshIndepTy' for List Expr.
freshIndepEs :: forall s s' c t. FreshEs c t -> substEs c s t :~: substEs c s' t
freshIndepEs EsNil = Refl
freshIndepEs (EsCons p q) = case freshIndepE @s @s' p of
    Refl -> case freshIndepEs @s @s' q of
        Refl -> Refl

-- | 'freshShiftedTy' for Kind.
freshShiftedK :: foreach (c :: Nat) (t :: Kind) -> FreshK c (shiftKind c t)
freshShiftedK c KType = FKKType
freshShiftedK c (KUnboxed _) = FKKUnboxed
freshShiftedK c (KTy a0) = FKKTy (freshShiftedTy c a0)
freshShiftedK c (KFun a0 a1 a2) = FKKFun (freshShiftedTy c a0) (freshShiftedK c a1) (freshShiftedK (Succ c) a2)

-- | A shift at @c@ leaves the variable @c@ fresh.
freshShiftedTy :: foreach (c :: Nat) (t :: Ty) -> FreshTy c (shiftTy c t)
freshShiftedTy c (TVar y) = FTyVar (neqShifted c y)
freshShiftedTy c TMatchability = FTyTMatchability
freshShiftedTy c (THidden a0) = FTyTHidden (freshShiftedE c a0)
freshShiftedTy c (TArr a0 a1 a2) = FTyTArr (freshShiftedTy c a0) (freshShiftedTy c a1) (freshShiftedTy c a2)
freshShiftedTy c (TAll a0 a1 a2) = FTyTAll (freshShiftedTy c a0) (freshShiftedK c a1) (freshShiftedTy (Succ c) a2)
freshShiftedTy c (TExists _ a1 a2) = FTyTExists (freshShiftedK c a1) (freshShiftedTy (Succ c) a2)
freshShiftedTy c (TPi _ a1 a2) = FTyTPi (freshShiftedTy c a1) (freshShiftedTy (Succ c) a2)
freshShiftedTy c (TCoArr a0 a1 a2) = FTyTCoArr (freshShiftedTy c a0) (freshShiftedTy c a1) (freshShiftedTy (Succ c) a2)
freshShiftedTy c (TCoArrR a0 a1 a2) = FTyTCoArrR (freshShiftedTy c a0) (freshShiftedTy c a1) (freshShiftedTy (Succ c) a2)
freshShiftedTy c (TCon _) = FTyTCon
freshShiftedTy c (TFam _ a1) = FTyTFam (freshShiftedTys c a1)
freshShiftedTy c (TPrim _) = FTyTPrim
freshShiftedTy c (TApp a0 a1) = FTyTApp (freshShiftedTy c a0) (freshShiftedTy c a1)
freshShiftedTy c (TCast a0 a1) = FTyTCast (freshShiftedTy c a0) (freshShiftedRCo c a1)
freshShiftedTy c (TCo a0) = FTyTCo (freshShiftedCo c a0)
freshShiftedTy c (TPro _ _ a2 a3) = FTyTPro (freshShiftedTys c a2) (freshShiftedTys c a3)
freshShiftedTy c (TTm a0) = FTyTTm (freshShiftedE c a0)

-- | 'freshShiftedTy' for List Ty.
freshShiftedTys :: foreach (c :: Nat) (t :: List Ty) -> FreshTys c (shiftTys c t)
freshShiftedTys _ [] = TysNil
freshShiftedTys c (a : as) = TysCons (freshShiftedTy c a) (freshShiftedTys c as)

-- | 'freshShiftedTy' for Co.
freshShiftedCo :: foreach (c :: Nat) (t :: Co) -> FreshCo c (shiftCo c t)
freshShiftedCo c (CoVar y) = FCoVar (neqShifted c y)
freshShiftedCo c (CoRefl a0) = FCoCoRefl (freshShiftedTy c a0)
freshShiftedCo c (CoSym a0) = FCoCoSym (freshShiftedCo c a0)
freshShiftedCo c (CoTrans a0 a1) = FCoCoTrans (freshShiftedCo c a0) (freshShiftedCo c a1)
freshShiftedCo c (CoCon _ a1) = FCoCoCon (freshShiftedCos c a1)
freshShiftedCo c (CoFamily _ _ a2 a3) = FCoCoFamily (freshShiftedTys c a2) (freshShiftedTys c a3)
freshShiftedCo c (CoFamilyCong _ a1) = FCoCoFamilyCong (freshShiftedCos c a1)
freshShiftedCo c (CoApp a0 a1) = FCoCoApp (freshShiftedCo c a0) (freshShiftedCo c a1)
freshShiftedCo c (CoAppL a0) = FCoCoAppL (freshShiftedCo c a0)
freshShiftedCo c (CoAppR a0) = FCoCoAppR (freshShiftedCo c a0)
freshShiftedCo c (CoPro _ _ a2 a3) = FCoCoPro (freshShiftedTys c a2) (freshShiftedCos c a3)
freshShiftedCo c (CoStep a0 a1) = FCoCoStep (freshShiftedE c a0) (freshShiftedE c a1)
freshShiftedCo c (CoNth _ a1) = FCoCoNth (freshShiftedCo c a1)
freshShiftedCo c (CoField _ _ a2 a3 a4 a5) = FCoCoField (freshShiftedTys c a2) (freshShiftedRArgs c a3) (freshShiftedEs c a4) (freshShiftedCo c a5)
freshShiftedCo c (CoCall a0 a1) = FCoCoCall (freshShiftedE c a0) (freshShiftedCos c a1)
freshShiftedCo c (CoCase a0 a1 a2) = FCoCoCase (freshShiftedCo c a0) (freshShiftedCo c a1) (freshShiftedCos c a2)
freshShiftedCo c (CoCaseR a0 a1 a2 a3 a4 a5) = FCoCoCaseR (freshShiftedCo c a0) (freshShiftedCo c a1) (freshShiftedCo c a2) (freshShiftedCo c a3) (freshShiftedCo c a4) (freshShiftedCos c a5)
freshShiftedCo c (CoFieldR _ _ a2 a3 a4 a5) = FCoCoFieldR (freshShiftedTys c a2) (freshShiftedRArgs c a3) (freshShiftedEs c a4) (freshShiftedRCo c a5)
freshShiftedCo c (CoCoArrL a0) = FCoCoCoArrL (freshShiftedRCo c a0)
freshShiftedCo c (CoCoArrR a0) = FCoCoCoArrR (freshShiftedRCo c a0)
freshShiftedCo c (CoAllDom a0) = FCoCoAllDom (freshShiftedRCo c a0)
freshShiftedCo c (CoArr a0 a1 a2) = FCoCoArr (freshShiftedTy c a0) (freshShiftedCo c a1) (freshShiftedCo c a2)
freshShiftedCo c (CoAllIndexDom a0 a1 a2 a3) = FCoCoAllIndexDom (freshShiftedTy c a0) (freshShiftedTy c a1) (freshShiftedCo c a2) (freshShiftedTy c a3)
freshShiftedCo c (CoAllFunFlag a0 a1 a2 a3 a4) = FCoCoAllFunFlag (freshShiftedTy c a0) (freshShiftedCo c a1) (freshShiftedK c a2) (freshShiftedK (Succ c) a3) (freshShiftedTy c a4)
freshShiftedCo c (CoAllFunBody a0 a1 a2 a3 a4) = FCoCoAllFunBody (freshShiftedTy c a0) (freshShiftedCo c a1) (freshShiftedK c a2) (freshShiftedK (Succ c) a3) (freshShiftedTy (Succ c) a4)
freshShiftedCo c (CoAll a0 a1 a2) = FCoCoAll (freshShiftedTy c a0) (freshShiftedK c a1) (freshShiftedCo (Succ c) a2)
freshShiftedCo c (CoExists _ a1) = FCoCoExists (freshShiftedCo c a1)
freshShiftedCo c (CoPi _ _ a2 a3) = FCoCoPi (freshShiftedTy c a2) (freshShiftedCo (Succ c) a3)
freshShiftedCo c (CoPiD _ _ a2 a3) = FCoCoPiD (freshShiftedCo c a2) (freshShiftedCo (Succ c) a3)
freshShiftedCo c (CoPiDom a0) = FCoCoPiDom (freshShiftedCo c a0)
freshShiftedCo c (CoDom a0) = FCoCoDom (freshShiftedCo c a0)
freshShiftedCo c (CoCod a0) = FCoCoCod (freshShiftedCo c a0)
freshShiftedCo c (CoInst a0 a1) = FCoCoInst (freshShiftedCo c a0) (freshShiftedCo c a1)
freshShiftedCo c (CoInstR a0 a1) = FCoCoInstR (freshShiftedCo c a0) (freshShiftedCo c a1)
freshShiftedCo c (CoCoInst a0 a1 a2) = FCoCoCoInst (freshShiftedCo c a0) (freshShiftedCo c a1) (freshShiftedCo c a2)
freshShiftedCo c (CoGRefl a0 a1) = FCoCoGRefl (freshShiftedTy c a0) (freshShiftedCo c a1)
freshShiftedCo c (CoGReflFun a0 a1) = FCoCoGReflFun (freshShiftedTy c a0) (freshShiftedRCo c a1)

-- | 'freshShiftedTy' for List Co.
freshShiftedCos :: foreach (c :: Nat) (t :: List Co) -> FreshCos c (shiftCos c t)
freshShiftedCos _ [] = CosNil
freshShiftedCos c (a : as) = CosCons (freshShiftedCo c a) (freshShiftedCos c as)

-- | 'freshShiftedTy' for RCo.
freshShiftedRCo :: foreach (c :: Nat) (t :: RCo) -> FreshRCo c (shiftRCo c t)
freshShiftedRCo c (RCoVar y) = FRCoVar (neqShifted c y)
freshShiftedRCo c (RCoRefl a0) = FRCoRCoRefl (freshShiftedTy c a0)
freshShiftedRCo c (RCoReplay a0 a1 a2 a3) = FRCoRCoReplay (freshShiftedTy c a0) (freshShiftedTy c a1) (freshShiftedE c a2) (freshShiftedE c a3)
freshShiftedRCo c (RCoPackPush a0 a1 a2 a3) = FRCoRCoPackPush (freshShiftedTy c a0) (freshShiftedTy c a1) (freshShiftedE c a2) (freshShiftedRCo c a3)
freshShiftedRCo c (RCoSym a0) = FRCoRCoSym (freshShiftedRCo c a0)
freshShiftedRCo c (RCoTrans a0 a1) = FRCoRCoTrans (freshShiftedRCo c a0) (freshShiftedRCo c a1)
freshShiftedRCo c (RCoSub a0) = FRCoRCoSub (freshShiftedCo c a0)
freshShiftedRCo c (RCoNew _ a1) = FRCoRCoNew (freshShiftedTys c a1)
freshShiftedRCo c (RCoArr a0 a1 a2) = FRCoRCoArr (freshShiftedTy c a0) (freshShiftedRCo c a1) (freshShiftedRCo c a2)
freshShiftedRCo c (RCoAll a0 a1 a2) = FRCoRCoAll (freshShiftedTy c a0) (freshShiftedK c a1) (freshShiftedRCo (Succ c) a2)
freshShiftedRCo c (RCoExists _ a1) = FRCoRCoExists (freshShiftedRCo c a1)
freshShiftedRCo c (RCoPi _ _ a2 a3) = FRCoRCoPi (freshShiftedTy c a2) (freshShiftedRCo (Succ c) a3)
freshShiftedRCo c (RCoPiD _ _ a2 a3) = FRCoRCoPiD (freshShiftedCo c a2) (freshShiftedRCo (Succ c) a3)
freshShiftedRCo c (RCoCon _ a1) = FRCoRCoCon (freshShiftedRArgs c a1)
freshShiftedRCo c (RCoApp a0 a1) = FRCoRCoApp (freshShiftedRCo c a0) (freshShiftedCo c a1)
freshShiftedRCo c (RCoDom a0) = FRCoRCoDom (freshShiftedRCo c a0)
freshShiftedRCo c (RCoCod a0) = FRCoRCoCod (freshShiftedRCo c a0)
freshShiftedRCo c (RCoInst a0 a1) = FRCoRCoInst (freshShiftedRCo c a0) (freshShiftedTy c a1)
freshShiftedRCo c (RCoInstK a0 a1) = FRCoRCoInstK (freshShiftedRCo c a0) (freshShiftedTy c a1)
freshShiftedRCo c (RCoInstArr a0 a1) = FRCoRCoInstArr (freshShiftedRCo c a0) (freshShiftedTy c a1)
freshShiftedRCo c (RCoFunDom a0) = FRCoRCoFunDom (freshShiftedRCo c a0)
freshShiftedRCo c (RCoFunInst a0 a1) = FRCoRCoFunInst (freshShiftedRCo c a0) (freshShiftedE c a1)
freshShiftedRCo c (RCoPiDom a0) = FRCoRCoPiDom (freshShiftedRCo c a0)
freshShiftedRCo c (RCoInstR a0 a1) = FRCoRCoInstR (freshShiftedRCo c a0) (freshShiftedE c a1)
freshShiftedRCo c (RCoCoInst a0 a1) = FRCoRCoCoInst (freshShiftedRCo c a0) (freshShiftedCo c a1)
freshShiftedRCo c (RCoRCoArrL a0) = FRCoRCoRCoArrL (freshShiftedRCo c a0)
freshShiftedRCo c (RCoRCoArrR a0) = FRCoRCoRCoArrR (freshShiftedRCo c a0)
freshShiftedRCo c (RCoRCoInst a0 a1) = FRCoRCoRCoInst (freshShiftedRCo c a0) (freshShiftedRCo c a1)
freshShiftedRCo c (RCoField _ _ a2 a3 a4 a5) = FRCoRCoField (freshShiftedTys c a2) (freshShiftedRArgs c a3) (freshShiftedEs c a4) (freshShiftedRCo c a5)

-- | 'freshShiftedTy' for RArg.
freshShiftedRArg :: foreach (c :: Nat) (t :: RArg) -> FreshRArg c (shiftRArg c t)
freshShiftedRArg c (RANom a0) = FRArgRANom (freshShiftedCo c a0)
freshShiftedRArg c (RARep a0) = FRArgRARep (freshShiftedRCo c a0)
freshShiftedRArg c (RAPhant a0 a1) = FRArgRAPhant (freshShiftedTy c a0) (freshShiftedTy c a1)

-- | 'freshShiftedTy' for List RArg.
freshShiftedRArgs :: foreach (c :: Nat) (t :: List RArg) -> FreshRArgs c (shiftRArgs c t)
freshShiftedRArgs _ [] = RArgsNil
freshShiftedRArgs c (a : as) = RArgsCons (freshShiftedRArg c a) (freshShiftedRArgs c as)

-- | 'freshShiftedTy' for Expr.
freshShiftedE :: foreach (c :: Nat) (t :: Expr) -> FreshE c (shiftE c t)
freshShiftedE c (EVar y) = FEVar (neqShifted c y)
freshShiftedE c (EMatch _) = FEEMatch
freshShiftedE c (ELam a0 a1) = FEELam (freshShiftedTy c a0) (freshShiftedE (Succ c) a1)
freshShiftedE c (ELamR _ a1 a2) = FEELamR (freshShiftedTy c a1) (freshShiftedE (Succ c) a2)
freshShiftedE c (EApp a0 a1) = FEEApp (freshShiftedE c a0) (freshShiftedE c a1)
freshShiftedE c (ETLam a0 a1) = FEETLam (freshShiftedK c a0) (freshShiftedE (Succ c) a1)
freshShiftedE c (ETApp a0 a1) = FEETApp (freshShiftedE c a0) (freshShiftedTy c a1)
freshShiftedE c (ECoLam a0 a1 a2) = FEECoLam (freshShiftedTy c a0) (freshShiftedTy c a1) (freshShiftedE (Succ c) a2)
freshShiftedE c (ECoLamR a0 a1 a2) = FEECoLamR (freshShiftedTy c a0) (freshShiftedTy c a1) (freshShiftedE (Succ c) a2)
freshShiftedE c (EPack a0 a1 a2) = FEEPack (freshShiftedTy c a0) (freshShiftedTy c a1) (freshShiftedE c a2)
freshShiftedE c (EUnpack a0 a1 a2 a3) = FEEUnpack (freshShiftedTy c a0) (freshShiftedE c a1) (freshShiftedTy c a2) (freshShiftedE (Succ (Succ c)) a3)
freshShiftedE c (EObservedCase a0 a1 a2 a3 a4) = FEEObservedCase (freshShiftedTy c a0) (freshShiftedE c a1) (freshShiftedE c a2) (freshShiftedTy c a3) (freshShiftedEs (Succ (Succ c)) a4)
freshShiftedE c (EObservedField a0 a1 a2) = FEEObservedField (freshShiftedTy c a0) (freshShiftedE c a1) (freshShiftedE c a2)
freshShiftedE c (EPrivateField a0 a1 a2) = FEEPrivateField (freshShiftedTy c a0) (freshShiftedE c a1) (freshShiftedE c a2)
freshShiftedE c (EUnpackNested a0 a1 a2 a3) = FEEUnpackNested (freshShiftedTy c a0) (freshShiftedE c a1) (freshShiftedTy c a2) (freshShiftedEs (Succ (Succ c)) a3)
freshShiftedE c (EUnpackCase a0 a1 a2 a3) = FEEUnpackCase (freshShiftedTy c a0) (freshShiftedE c a1) (freshShiftedTy c a2) (freshShiftedEs (Succ c) a3)
freshShiftedE c (EUnpackPack a0 a1 a2 a3) = FEEUnpackPack (freshShiftedTy c a0) (freshShiftedTy c a1) (freshShiftedE c a2) (freshShiftedE (Succ (Succ c)) a3)
freshShiftedE c (ECoApp a0 a1) = FEECoApp (freshShiftedE c a0) (freshShiftedCo c a1)
freshShiftedE c (ECoAppR a0 a1) = FEECoAppR (freshShiftedE c a0) (freshShiftedRCo c a1)
freshShiftedE c (ECast a0 a1) = FEECast (freshShiftedE c a0) (freshShiftedCo c a1)
freshShiftedE c (ECastR a0 a1) = FEECastR (freshShiftedE c a0) (freshShiftedRCo c a1)
freshShiftedE c (ECon _ _ a2 _ a4 a5 a6) = FEECon (freshShiftedTys c a2) (freshShiftedTys c a4) (freshShiftedRArgs c a5) (freshShiftedEs c a6)
freshShiftedE c (ECaseLit a0 a1 _ a3 a4) = FEECaseLit (freshShiftedE c a0) (freshShiftedTy c a1) (freshShiftedEs (Succ c) a3) (freshShiftedE (Succ c) a4)
freshShiftedE c (ECase a0 a1 a2) = FEECase (freshShiftedE c a0) (freshShiftedTy c a1) (freshShiftedEs c a2)
freshShiftedE c (ECaseMatch a0 a1 a2 a3) = FEECaseMatch (freshShiftedE c a0) (freshShiftedTy c a1) (freshShiftedE c a2) (freshShiftedE c a3)
freshShiftedE c (ECaseR a0 a1 a2 a3 a4) = FEECaseR (freshShiftedTy c a0) (freshShiftedE c a1) (freshShiftedCo c a2) (freshShiftedTy c a3) (freshShiftedEs c a4)
freshShiftedE c (ELet a0 a1 a2) = FEELet (freshShiftedTy c a0) (freshShiftedE c a1) (freshShiftedE (Succ c) a2)
freshShiftedE c (EFix a0 a1) = FEEFix (freshShiftedTy c a0) (freshShiftedE (Succ c) a1)
freshShiftedE c (ELit _) = FEELit
freshShiftedE c (ETy a0) = FEETy (freshShiftedTy c a0)
freshShiftedE c (EAbsurd a0 a1) = FEEAbsurd (freshShiftedTy c a0) (freshShiftedCo c a1)

-- | 'freshShiftedTy' for List Expr.
freshShiftedEs :: foreach (c :: Nat) (t :: List Expr) -> FreshEs c (shiftEs c t)
freshShiftedEs _ [] = EsNil
freshShiftedEs c (a : as) = EsCons (freshShiftedE c a) (freshShiftedEs c as)

-- | 'freshSubstTy' for Kind.
freshSubstK :: forall x s. foreach (c :: Nat) (t :: Kind) -> LTNat x c -> FreshRepl x s -> FreshK x t -> FreshK x (substKind c s t)
freshSubstK c KType lt fr FKKType = FKKType
freshSubstK c (KUnboxed _) lt fr FKKUnboxed = FKKUnboxed
freshSubstK c (KTy a0) lt fr (FKKTy p0) = FKKTy (freshSubstTy c a0 lt fr p0)
freshSubstK c (KFun a0 a1 a2) lt fr (FKKFun p0 p1 p2) = FKKFun (freshSubstTy c a0 lt fr p0) (freshSubstK c a1 lt fr p1) (freshSubstK (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)

-- | A substitution above @x@ with replacements that do not mention @x@ keeps @x@ fresh.
freshSubstTy :: forall x s. foreach (c :: Nat) (t :: Ty) -> LTNat x c -> FreshRepl x s -> FreshTy x t -> FreshTy x (substTy c s t)
freshSubstTy c (TVar y) lt fr (FTyVar n) = freshVarTy fr (thickNeq c y lt n)
freshSubstTy c TMatchability lt fr FTyTMatchability = FTyTMatchability
freshSubstTy c (THidden a0) lt fr (FTyTHidden p0) = FTyTHidden (freshSubstE c a0 lt fr p0)
freshSubstTy c (TArr a0 a1 a2) lt fr (FTyTArr p0 p1 p2) = FTyTArr (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstTy c a2 lt fr p2)
freshSubstTy c (TAll a0 a1 a2) lt fr (FTyTAll p0 p1 p2) = FTyTAll (freshSubstTy c a0 lt fr p0) (freshSubstK c a1 lt fr p1) (freshSubstTy (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstTy c (TExists _ a1 a2) lt fr (FTyTExists p1 p2) = FTyTExists (freshSubstK c a1 lt fr p1) (freshSubstTy (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstTy c (TPi _ a1 a2) lt fr (FTyTPi p1 p2) = FTyTPi (freshSubstTy c a1 lt fr p1) (freshSubstTy (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstTy c (TCoArr a0 a1 a2) lt fr (FTyTCoArr p0 p1 p2) = FTyTCoArr (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstTy (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstTy c (TCoArrR a0 a1 a2) lt fr (FTyTCoArrR p0 p1 p2) = FTyTCoArrR (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstTy (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstTy c (TCon _) lt fr FTyTCon = FTyTCon
freshSubstTy c (TFam _ a1) lt fr (FTyTFam p1) = FTyTFam (freshSubstTys c a1 lt fr p1)
freshSubstTy c (TPrim _) lt fr FTyTPrim = FTyTPrim
freshSubstTy c (TApp a0 a1) lt fr (FTyTApp p0 p1) = FTyTApp (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1)
freshSubstTy c (TCast a0 a1) lt fr (FTyTCast p0 p1) = FTyTCast (freshSubstTy c a0 lt fr p0) (freshSubstRCo c a1 lt fr p1)
freshSubstTy c (TCo a0) lt fr (FTyTCo p0) = FTyTCo (freshSubstCo c a0 lt fr p0)
freshSubstTy c (TPro _ _ a2 a3) lt fr (FTyTPro p2 p3) = FTyTPro (freshSubstTys c a2 lt fr p2) (freshSubstTys c a3 lt fr p3)
freshSubstTy c (TTm a0) lt fr (FTyTTm p0) = FTyTTm (freshSubstE c a0 lt fr p0)

-- | 'freshSubstTy' for List Ty.
freshSubstTys :: forall x s. foreach (c :: Nat) (t :: List Ty) -> LTNat x c -> FreshRepl x s -> FreshTys x t -> FreshTys x (substTys c s t)
freshSubstTys _ [] _ _ TysNil = TysNil
freshSubstTys c (a : as) lt fr (TysCons p q) = TysCons (freshSubstTy c a lt fr p) (freshSubstTys c as lt fr q)

-- | 'freshSubstTy' for Co.
freshSubstCo :: forall x s. foreach (c :: Nat) (t :: Co) -> LTNat x c -> FreshRepl x s -> FreshCo x t -> FreshCo x (substCo c s t)
freshSubstCo c (CoVar y) lt fr (FCoVar n) = freshVarCo fr (thickNeq c y lt n)
freshSubstCo c (CoRefl a0) lt fr (FCoCoRefl p0) = FCoCoRefl (freshSubstTy c a0 lt fr p0)
freshSubstCo c (CoSym a0) lt fr (FCoCoSym p0) = FCoCoSym (freshSubstCo c a0 lt fr p0)
freshSubstCo c (CoTrans a0 a1) lt fr (FCoCoTrans p0 p1) = FCoCoTrans (freshSubstCo c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstCo c (CoCon _ a1) lt fr (FCoCoCon p1) = FCoCoCon (freshSubstCos c a1 lt fr p1)
freshSubstCo c (CoFamily _ _ a2 a3) lt fr (FCoCoFamily p2 p3) = FCoCoFamily (freshSubstTys c a2 lt fr p2) (freshSubstTys c a3 lt fr p3)
freshSubstCo c (CoFamilyCong _ a1) lt fr (FCoCoFamilyCong p1) = FCoCoFamilyCong (freshSubstCos c a1 lt fr p1)
freshSubstCo c (CoApp a0 a1) lt fr (FCoCoApp p0 p1) = FCoCoApp (freshSubstCo c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstCo c (CoAppL a0) lt fr (FCoCoAppL p0) = FCoCoAppL (freshSubstCo c a0 lt fr p0)
freshSubstCo c (CoAppR a0) lt fr (FCoCoAppR p0) = FCoCoAppR (freshSubstCo c a0 lt fr p0)
freshSubstCo c (CoPro _ _ a2 a3) lt fr (FCoCoPro p2 p3) = FCoCoPro (freshSubstTys c a2 lt fr p2) (freshSubstCos c a3 lt fr p3)
freshSubstCo c (CoStep a0 a1) lt fr (FCoCoStep p0 p1) = FCoCoStep (freshSubstE c a0 lt fr p0) (freshSubstE c a1 lt fr p1)
freshSubstCo c (CoNth _ a1) lt fr (FCoCoNth p1) = FCoCoNth (freshSubstCo c a1 lt fr p1)
freshSubstCo c (CoField _ _ a2 a3 a4 a5) lt fr (FCoCoField p2 p3 p4 p5) = FCoCoField (freshSubstTys c a2 lt fr p2) (freshSubstRArgs c a3 lt fr p3) (freshSubstEs c a4 lt fr p4) (freshSubstCo c a5 lt fr p5)
freshSubstCo c (CoCall a0 a1) lt fr (FCoCoCall p0 p1) = FCoCoCall (freshSubstE c a0 lt fr p0) (freshSubstCos c a1 lt fr p1)
freshSubstCo c (CoCase a0 a1 a2) lt fr (FCoCoCase p0 p1 p2) = FCoCoCase (freshSubstCo c a0 lt fr p0) (freshSubstCo c a1 lt fr p1) (freshSubstCos c a2 lt fr p2)
freshSubstCo c (CoCaseR a0 a1 a2 a3 a4 a5) lt fr (FCoCoCaseR p0 p1 p2 p3 p4 p5) = FCoCoCaseR (freshSubstCo c a0 lt fr p0) (freshSubstCo c a1 lt fr p1) (freshSubstCo c a2 lt fr p2) (freshSubstCo c a3 lt fr p3) (freshSubstCo c a4 lt fr p4) (freshSubstCos c a5 lt fr p5)
freshSubstCo c (CoFieldR _ _ a2 a3 a4 a5) lt fr (FCoCoFieldR p2 p3 p4 p5) = FCoCoFieldR (freshSubstTys c a2 lt fr p2) (freshSubstRArgs c a3 lt fr p3) (freshSubstEs c a4 lt fr p4) (freshSubstRCo c a5 lt fr p5)
freshSubstCo c (CoCoArrL a0) lt fr (FCoCoCoArrL p0) = FCoCoCoArrL (freshSubstRCo c a0 lt fr p0)
freshSubstCo c (CoCoArrR a0) lt fr (FCoCoCoArrR p0) = FCoCoCoArrR (freshSubstRCo c a0 lt fr p0)
freshSubstCo c (CoAllDom a0) lt fr (FCoCoAllDom p0) = FCoCoAllDom (freshSubstRCo c a0 lt fr p0)
freshSubstCo c (CoArr a0 a1 a2) lt fr (FCoCoArr p0 p1 p2) = FCoCoArr (freshSubstTy c a0 lt fr p0) (freshSubstCo c a1 lt fr p1) (freshSubstCo c a2 lt fr p2)
freshSubstCo c (CoAllIndexDom a0 a1 a2 a3) lt fr (FCoCoAllIndexDom p0 p1 p2 p3) = FCoCoAllIndexDom (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstCo c a2 lt fr p2) (freshSubstTy c a3 lt fr p3)
freshSubstCo c (CoAllFunFlag a0 a1 a2 a3 a4) lt fr (FCoCoAllFunFlag p0 p1 p2 p3 p4) = FCoCoAllFunFlag (freshSubstTy c a0 lt fr p0) (freshSubstCo c a1 lt fr p1) (freshSubstK c a2 lt fr p2) (freshSubstK (Succ c) a3 (LESucc lt) (freshShiftRepl fr) p3) (freshSubstTy c a4 lt fr p4)
freshSubstCo c (CoAllFunBody a0 a1 a2 a3 a4) lt fr (FCoCoAllFunBody p0 p1 p2 p3 p4) = FCoCoAllFunBody (freshSubstTy c a0 lt fr p0) (freshSubstCo c a1 lt fr p1) (freshSubstK c a2 lt fr p2) (freshSubstK (Succ c) a3 (LESucc lt) (freshShiftRepl fr) p3) (freshSubstTy (Succ c) a4 (LESucc lt) (freshShiftRepl fr) p4)
freshSubstCo c (CoAll a0 a1 a2) lt fr (FCoCoAll p0 p1 p2) = FCoCoAll (freshSubstTy c a0 lt fr p0) (freshSubstK c a1 lt fr p1) (freshSubstCo (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstCo c (CoExists _ a1) lt fr (FCoCoExists p1) = FCoCoExists (freshSubstCo c a1 lt fr p1)
freshSubstCo c (CoPi _ _ a2 a3) lt fr (FCoCoPi p2 p3) = FCoCoPi (freshSubstTy c a2 lt fr p2) (freshSubstCo (Succ c) a3 (LESucc lt) (freshShiftRepl fr) p3)
freshSubstCo c (CoPiD _ _ a2 a3) lt fr (FCoCoPiD p2 p3) = FCoCoPiD (freshSubstCo c a2 lt fr p2) (freshSubstCo (Succ c) a3 (LESucc lt) (freshShiftRepl fr) p3)
freshSubstCo c (CoPiDom a0) lt fr (FCoCoPiDom p0) = FCoCoPiDom (freshSubstCo c a0 lt fr p0)
freshSubstCo c (CoDom a0) lt fr (FCoCoDom p0) = FCoCoDom (freshSubstCo c a0 lt fr p0)
freshSubstCo c (CoCod a0) lt fr (FCoCoCod p0) = FCoCoCod (freshSubstCo c a0 lt fr p0)
freshSubstCo c (CoInst a0 a1) lt fr (FCoCoInst p0 p1) = FCoCoInst (freshSubstCo c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstCo c (CoInstR a0 a1) lt fr (FCoCoInstR p0 p1) = FCoCoInstR (freshSubstCo c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstCo c (CoCoInst a0 a1 a2) lt fr (FCoCoCoInst p0 p1 p2) = FCoCoCoInst (freshSubstCo c a0 lt fr p0) (freshSubstCo c a1 lt fr p1) (freshSubstCo c a2 lt fr p2)
freshSubstCo c (CoGRefl a0 a1) lt fr (FCoCoGRefl p0 p1) = FCoCoGRefl (freshSubstTy c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstCo c (CoGReflFun a0 a1) lt fr (FCoCoGReflFun p0 p1) = FCoCoGReflFun (freshSubstTy c a0 lt fr p0) (freshSubstRCo c a1 lt fr p1)

-- | 'freshSubstTy' for List Co.
freshSubstCos :: forall x s. foreach (c :: Nat) (t :: List Co) -> LTNat x c -> FreshRepl x s -> FreshCos x t -> FreshCos x (substCos c s t)
freshSubstCos _ [] _ _ CosNil = CosNil
freshSubstCos c (a : as) lt fr (CosCons p q) = CosCons (freshSubstCo c a lt fr p) (freshSubstCos c as lt fr q)

-- | 'freshSubstTy' for RCo.
freshSubstRCo :: forall x s. foreach (c :: Nat) (t :: RCo) -> LTNat x c -> FreshRepl x s -> FreshRCo x t -> FreshRCo x (substRCo c s t)
freshSubstRCo c (RCoVar y) lt fr (FRCoVar n) = freshVarRCo fr (thickNeq c y lt n)
freshSubstRCo c (RCoRefl a0) lt fr (FRCoRCoRefl p0) = FRCoRCoRefl (freshSubstTy c a0 lt fr p0)
freshSubstRCo c (RCoReplay a0 a1 a2 a3) lt fr (FRCoRCoReplay p0 p1 p2 p3) = FRCoRCoReplay (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstE c a2 lt fr p2) (freshSubstE c a3 lt fr p3)
freshSubstRCo c (RCoPackPush a0 a1 a2 a3) lt fr (FRCoRCoPackPush p0 p1 p2 p3) = FRCoRCoPackPush (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstE c a2 lt fr p2) (freshSubstRCo c a3 lt fr p3)
freshSubstRCo c (RCoSym a0) lt fr (FRCoRCoSym p0) = FRCoRCoSym (freshSubstRCo c a0 lt fr p0)
freshSubstRCo c (RCoTrans a0 a1) lt fr (FRCoRCoTrans p0 p1) = FRCoRCoTrans (freshSubstRCo c a0 lt fr p0) (freshSubstRCo c a1 lt fr p1)
freshSubstRCo c (RCoSub a0) lt fr (FRCoRCoSub p0) = FRCoRCoSub (freshSubstCo c a0 lt fr p0)
freshSubstRCo c (RCoNew _ a1) lt fr (FRCoRCoNew p1) = FRCoRCoNew (freshSubstTys c a1 lt fr p1)
freshSubstRCo c (RCoArr a0 a1 a2) lt fr (FRCoRCoArr p0 p1 p2) = FRCoRCoArr (freshSubstTy c a0 lt fr p0) (freshSubstRCo c a1 lt fr p1) (freshSubstRCo c a2 lt fr p2)
freshSubstRCo c (RCoAll a0 a1 a2) lt fr (FRCoRCoAll p0 p1 p2) = FRCoRCoAll (freshSubstTy c a0 lt fr p0) (freshSubstK c a1 lt fr p1) (freshSubstRCo (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstRCo c (RCoExists _ a1) lt fr (FRCoRCoExists p1) = FRCoRCoExists (freshSubstRCo c a1 lt fr p1)
freshSubstRCo c (RCoPi _ _ a2 a3) lt fr (FRCoRCoPi p2 p3) = FRCoRCoPi (freshSubstTy c a2 lt fr p2) (freshSubstRCo (Succ c) a3 (LESucc lt) (freshShiftRepl fr) p3)
freshSubstRCo c (RCoPiD _ _ a2 a3) lt fr (FRCoRCoPiD p2 p3) = FRCoRCoPiD (freshSubstCo c a2 lt fr p2) (freshSubstRCo (Succ c) a3 (LESucc lt) (freshShiftRepl fr) p3)
freshSubstRCo c (RCoCon _ a1) lt fr (FRCoRCoCon p1) = FRCoRCoCon (freshSubstRArgs c a1 lt fr p1)
freshSubstRCo c (RCoApp a0 a1) lt fr (FRCoRCoApp p0 p1) = FRCoRCoApp (freshSubstRCo c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstRCo c (RCoDom a0) lt fr (FRCoRCoDom p0) = FRCoRCoDom (freshSubstRCo c a0 lt fr p0)
freshSubstRCo c (RCoCod a0) lt fr (FRCoRCoCod p0) = FRCoRCoCod (freshSubstRCo c a0 lt fr p0)
freshSubstRCo c (RCoInst a0 a1) lt fr (FRCoRCoInst p0 p1) = FRCoRCoInst (freshSubstRCo c a0 lt fr p0) (freshSubstTy c a1 lt fr p1)
freshSubstRCo c (RCoInstK a0 a1) lt fr (FRCoRCoInstK p0 p1) = FRCoRCoInstK (freshSubstRCo c a0 lt fr p0) (freshSubstTy c a1 lt fr p1)
freshSubstRCo c (RCoInstArr a0 a1) lt fr (FRCoRCoInstArr p0 p1) = FRCoRCoInstArr (freshSubstRCo c a0 lt fr p0) (freshSubstTy c a1 lt fr p1)
freshSubstRCo c (RCoFunDom a0) lt fr (FRCoRCoFunDom p0) = FRCoRCoFunDom (freshSubstRCo c a0 lt fr p0)
freshSubstRCo c (RCoFunInst a0 a1) lt fr (FRCoRCoFunInst p0 p1) = FRCoRCoFunInst (freshSubstRCo c a0 lt fr p0) (freshSubstE c a1 lt fr p1)
freshSubstRCo c (RCoPiDom a0) lt fr (FRCoRCoPiDom p0) = FRCoRCoPiDom (freshSubstRCo c a0 lt fr p0)
freshSubstRCo c (RCoInstR a0 a1) lt fr (FRCoRCoInstR p0 p1) = FRCoRCoInstR (freshSubstRCo c a0 lt fr p0) (freshSubstE c a1 lt fr p1)
freshSubstRCo c (RCoCoInst a0 a1) lt fr (FRCoRCoCoInst p0 p1) = FRCoRCoCoInst (freshSubstRCo c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstRCo c (RCoRCoArrL a0) lt fr (FRCoRCoRCoArrL p0) = FRCoRCoRCoArrL (freshSubstRCo c a0 lt fr p0)
freshSubstRCo c (RCoRCoArrR a0) lt fr (FRCoRCoRCoArrR p0) = FRCoRCoRCoArrR (freshSubstRCo c a0 lt fr p0)
freshSubstRCo c (RCoRCoInst a0 a1) lt fr (FRCoRCoRCoInst p0 p1) = FRCoRCoRCoInst (freshSubstRCo c a0 lt fr p0) (freshSubstRCo c a1 lt fr p1)
freshSubstRCo c (RCoField _ _ a2 a3 a4 a5) lt fr (FRCoRCoField p2 p3 p4 p5) = FRCoRCoField (freshSubstTys c a2 lt fr p2) (freshSubstRArgs c a3 lt fr p3) (freshSubstEs c a4 lt fr p4) (freshSubstRCo c a5 lt fr p5)

-- | 'freshSubstTy' for RArg.
freshSubstRArg :: forall x s. foreach (c :: Nat) (t :: RArg) -> LTNat x c -> FreshRepl x s -> FreshRArg x t -> FreshRArg x (substRArg c s t)
freshSubstRArg c (RANom a0) lt fr (FRArgRANom p0) = FRArgRANom (freshSubstCo c a0 lt fr p0)
freshSubstRArg c (RARep a0) lt fr (FRArgRARep p0) = FRArgRARep (freshSubstRCo c a0 lt fr p0)
freshSubstRArg c (RAPhant a0 a1) lt fr (FRArgRAPhant p0 p1) = FRArgRAPhant (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1)

-- | 'freshSubstTy' for List RArg.
freshSubstRArgs :: forall x s. foreach (c :: Nat) (t :: List RArg) -> LTNat x c -> FreshRepl x s -> FreshRArgs x t -> FreshRArgs x (substRArgs c s t)
freshSubstRArgs _ [] _ _ RArgsNil = RArgsNil
freshSubstRArgs c (a : as) lt fr (RArgsCons p q) = RArgsCons (freshSubstRArg c a lt fr p) (freshSubstRArgs c as lt fr q)

-- | 'freshSubstTy' for Expr.
freshSubstE :: forall x s. foreach (c :: Nat) (t :: Expr) -> LTNat x c -> FreshRepl x s -> FreshE x t -> FreshE x (substE c s t)
freshSubstE c (EVar y) lt fr (FEVar n) = freshVarE fr (thickNeq c y lt n)
freshSubstE c (EMatch _) lt fr FEEMatch = FEEMatch
freshSubstE c (ELam a0 a1) lt fr (FEELam p0 p1) = FEELam (freshSubstTy c a0 lt fr p0) (freshSubstE (Succ c) a1 (LESucc lt) (freshShiftRepl fr) p1)
freshSubstE c (ELamR _ a1 a2) lt fr (FEELamR p1 p2) = FEELamR (freshSubstTy c a1 lt fr p1) (freshSubstE (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstE c (EApp a0 a1) lt fr (FEEApp p0 p1) = FEEApp (freshSubstE c a0 lt fr p0) (freshSubstE c a1 lt fr p1)
freshSubstE c (ETLam a0 a1) lt fr (FEETLam p0 p1) = FEETLam (freshSubstK c a0 lt fr p0) (freshSubstE (Succ c) a1 (LESucc lt) (freshShiftRepl fr) p1)
freshSubstE c (ETApp a0 a1) lt fr (FEETApp p0 p1) = FEETApp (freshSubstE c a0 lt fr p0) (freshSubstTy c a1 lt fr p1)
freshSubstE c (ECoLam a0 a1 a2) lt fr (FEECoLam p0 p1 p2) = FEECoLam (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstE (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstE c (ECoLamR a0 a1 a2) lt fr (FEECoLamR p0 p1 p2) = FEECoLamR (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstE (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstE c (EPack a0 a1 a2) lt fr (FEEPack p0 p1 p2) = FEEPack (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstE c a2 lt fr p2)
freshSubstE c (EUnpack a0 a1 a2 a3) lt fr (FEEUnpack p0 p1 p2 p3) = FEEUnpack (freshSubstTy c a0 lt fr p0) (freshSubstE c a1 lt fr p1) (freshSubstTy c a2 lt fr p2) (freshSubstE (Succ (Succ c)) a3 (LESucc (LESucc lt)) (freshShiftRepl (freshShiftRepl fr)) p3)
freshSubstE c (EObservedCase a0 a1 a2 a3 a4) lt fr (FEEObservedCase p0 p1 p2 p3 p4) = FEEObservedCase (freshSubstTy c a0 lt fr p0) (freshSubstE c a1 lt fr p1) (freshSubstE c a2 lt fr p2) (freshSubstTy c a3 lt fr p3) (freshSubstEs (Succ (Succ c)) a4 (LESucc (LESucc lt)) (freshShiftRepl (freshShiftRepl fr)) p4)
freshSubstE c (EObservedField a0 a1 a2) lt fr (FEEObservedField p0 p1 p2) = FEEObservedField (freshSubstTy c a0 lt fr p0) (freshSubstE c a1 lt fr p1) (freshSubstE c a2 lt fr p2)
freshSubstE c (EPrivateField a0 a1 a2) lt fr (FEEPrivateField p0 p1 p2) = FEEPrivateField (freshSubstTy c a0 lt fr p0) (freshSubstE c a1 lt fr p1) (freshSubstE c a2 lt fr p2)
freshSubstE c (EUnpackNested a0 a1 a2 a3) lt fr (FEEUnpackNested p0 p1 p2 p3) = FEEUnpackNested (freshSubstTy c a0 lt fr p0) (freshSubstE c a1 lt fr p1) (freshSubstTy c a2 lt fr p2) (freshSubstEs (Succ (Succ c)) a3 (LESucc (LESucc lt)) (freshShiftRepl (freshShiftRepl fr)) p3)
freshSubstE c (EUnpackCase a0 a1 a2 a3) lt fr (FEEUnpackCase p0 p1 p2 p3) = FEEUnpackCase (freshSubstTy c a0 lt fr p0) (freshSubstE c a1 lt fr p1) (freshSubstTy c a2 lt fr p2) (freshSubstEs (Succ c) a3 (LESucc lt) (freshShiftRepl fr) p3)
freshSubstE c (EUnpackPack a0 a1 a2 a3) lt fr (FEEUnpackPack p0 p1 p2 p3) = FEEUnpackPack (freshSubstTy c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstE c a2 lt fr p2) (freshSubstE (Succ (Succ c)) a3 (LESucc (LESucc lt)) (freshShiftRepl (freshShiftRepl fr)) p3)
freshSubstE c (ECoApp a0 a1) lt fr (FEECoApp p0 p1) = FEECoApp (freshSubstE c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstE c (ECoAppR a0 a1) lt fr (FEECoAppR p0 p1) = FEECoAppR (freshSubstE c a0 lt fr p0) (freshSubstRCo c a1 lt fr p1)
freshSubstE c (ECast a0 a1) lt fr (FEECast p0 p1) = FEECast (freshSubstE c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)
freshSubstE c (ECastR a0 a1) lt fr (FEECastR p0 p1) = FEECastR (freshSubstE c a0 lt fr p0) (freshSubstRCo c a1 lt fr p1)
freshSubstE c (ECon _ _ a2 _ a4 a5 a6) lt fr (FEECon p2 p4 p5 p6) = FEECon (freshSubstTys c a2 lt fr p2) (freshSubstTys c a4 lt fr p4) (freshSubstRArgs c a5 lt fr p5) (freshSubstEs c a6 lt fr p6)
freshSubstE c (ECaseLit a0 a1 _ a3 a4) lt fr (FEECaseLit p0 p1 p3 p4) = FEECaseLit (freshSubstE c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstEs (Succ c) a3 (LESucc lt) (freshShiftRepl fr) p3) (freshSubstE (Succ c) a4 (LESucc lt) (freshShiftRepl fr) p4)
freshSubstE c (ECase a0 a1 a2) lt fr (FEECase p0 p1 p2) = FEECase (freshSubstE c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstEs c a2 lt fr p2)
freshSubstE c (ECaseMatch a0 a1 a2 a3) lt fr (FEECaseMatch p0 p1 p2 p3) = FEECaseMatch (freshSubstE c a0 lt fr p0) (freshSubstTy c a1 lt fr p1) (freshSubstE c a2 lt fr p2) (freshSubstE c a3 lt fr p3)
freshSubstE c (ECaseR a0 a1 a2 a3 a4) lt fr (FEECaseR p0 p1 p2 p3 p4) = FEECaseR (freshSubstTy c a0 lt fr p0) (freshSubstE c a1 lt fr p1) (freshSubstCo c a2 lt fr p2) (freshSubstTy c a3 lt fr p3) (freshSubstEs c a4 lt fr p4)
freshSubstE c (ELet a0 a1 a2) lt fr (FEELet p0 p1 p2) = FEELet (freshSubstTy c a0 lt fr p0) (freshSubstE c a1 lt fr p1) (freshSubstE (Succ c) a2 (LESucc lt) (freshShiftRepl fr) p2)
freshSubstE c (EFix a0 a1) lt fr (FEEFix p0 p1) = FEEFix (freshSubstTy c a0 lt fr p0) (freshSubstE (Succ c) a1 (LESucc lt) (freshShiftRepl fr) p1)
freshSubstE c (ELit _) lt fr FEELit = FEELit
freshSubstE c (ETy a0) lt fr (FEETy p0) = FEETy (freshSubstTy c a0 lt fr p0)
freshSubstE c (EAbsurd a0 a1) lt fr (FEEAbsurd p0 p1) = FEEAbsurd (freshSubstTy c a0 lt fr p0) (freshSubstCo c a1 lt fr p1)

-- | 'freshSubstTy' for List Expr.
freshSubstEs :: forall x s. foreach (c :: Nat) (t :: List Expr) -> LTNat x c -> FreshRepl x s -> FreshEs x t -> FreshEs x (substEs c s t)
freshSubstEs _ [] _ _ EsNil = EsNil
freshSubstEs c (a : as) lt fr (EsCons p q) = EsCons (freshSubstE c a lt fr p) (freshSubstEs c as lt fr q)

-- | A freshness decision and the evidence for its Boolean result.
data FreshDecision (b :: Bool) (p :: Type) where
    ProvenFresh :: p -> FreshDecision True p
    Mentioned :: (p -> Void) -> FreshDecision False p

-- | Freshness of a variable index.
freshIndex :: Nat -> Nat -> Bool
freshIndex Zero Zero = False
freshIndex Zero (Succ _) = True
freshIndex (Succ _) Zero = True
freshIndex (Succ x) (Succ y) = freshIndex x y

-- | Decide a variable's freshness and retain its Boolean result.
indexDecision :: foreach (x :: Nat) (y :: Nat) -> FreshDecision (freshIndex x y) (Neq x y)
indexDecision Zero Zero = Mentioned neqIrrefl
indexDecision Zero (Succ _) = ProvenFresh (NeqLt ltZeroSucc)
indexDecision (Succ _) Zero = ProvenFresh (NeqGt ltZeroSucc)
indexDecision (Succ x) (Succ y) = case indexDecision x y of
    ProvenFresh (NeqLt p) -> ProvenFresh (NeqLt (LESucc p))
    ProvenFresh (NeqGt p) -> ProvenFresh (NeqGt (LESucc p))
    Mentioned refute -> Mentioned (\q -> refute (neqPred q))

-- | All the children of a constructor must be fresh.
freshBoth :: Bool -> Bool -> Bool
freshBoth False _ = False
freshBoth True b = b

-- | The free-variable test for Kind.
freshFlagK :: Nat -> Kind -> Bool
freshFlagK _ KType = True
freshFlagK _ (KUnboxed _) = True
freshFlagK x (KTy a0) = freshFlagTy x a0
freshFlagK x (KFun a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagK x a1) (freshFlagK (Succ x) a2))

-- | The free-variable test for Ty.
freshFlagTy :: Nat -> Ty -> Bool
freshFlagTy x (TVar y) = freshIndex x y
freshFlagTy _ TMatchability = True
freshFlagTy x (THidden a0) = freshFlagE x a0
freshFlagTy x (TArr a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagTy x a2))
freshFlagTy x (TAll a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagK x a1) (freshFlagTy (Succ x) a2))
freshFlagTy x (TExists _ a1 a2) = freshBoth (freshFlagK x a1) (freshFlagTy (Succ x) a2)
freshFlagTy x (TPi _ a1 a2) = freshBoth (freshFlagTy x a1) (freshFlagTy (Succ x) a2)
freshFlagTy x (TCoArr a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagTy (Succ x) a2))
freshFlagTy x (TCoArrR a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagTy (Succ x) a2))
freshFlagTy _ (TCon _) = True
freshFlagTy x (TFam _ a1) = freshFlagTys x a1
freshFlagTy _ (TPrim _) = True
freshFlagTy x (TApp a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagTy x a1)
freshFlagTy x (TCast a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagRCo x a1)
freshFlagTy x (TCo a0) = freshFlagCo x a0
freshFlagTy x (TPro _ _ a2 a3) = freshBoth (freshFlagTys x a2) (freshFlagTys x a3)
freshFlagTy x (TTm a0) = freshFlagE x a0

-- | The free-variable test for List Ty.
freshFlagTys :: Nat -> List Ty -> Bool
freshFlagTys _ [] = True
freshFlagTys x (a : as) = freshBoth (freshFlagTy x a) (freshFlagTys x as)

-- | The free-variable test for Co.
freshFlagCo :: Nat -> Co -> Bool
freshFlagCo x (CoVar y) = freshIndex x y
freshFlagCo x (CoRefl a0) = freshFlagTy x a0
freshFlagCo x (CoSym a0) = freshFlagCo x a0
freshFlagCo x (CoTrans a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo x a1)
freshFlagCo x (CoCon _ a1) = freshFlagCos x a1
freshFlagCo x (CoFamily _ _ a2 a3) = freshBoth (freshFlagTys x a2) (freshFlagTys x a3)
freshFlagCo x (CoFamilyCong _ a1) = freshFlagCos x a1
freshFlagCo x (CoApp a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo x a1)
freshFlagCo x (CoAppL a0) = freshFlagCo x a0
freshFlagCo x (CoAppR a0) = freshFlagCo x a0
freshFlagCo x (CoPro _ _ a2 a3) = freshBoth (freshFlagTys x a2) (freshFlagCos x a3)
freshFlagCo x (CoStep a0 a1) = freshBoth (freshFlagE x a0) (freshFlagE x a1)
freshFlagCo x (CoNth _ a1) = freshFlagCo x a1
freshFlagCo x (CoField _ _ a2 a3 a4 a5) = freshBoth (freshFlagTys x a2) (freshBoth (freshFlagRArgs x a3) (freshBoth (freshFlagEs x a4) (freshFlagCo x a5)))
freshFlagCo x (CoCall a0 a1) = freshBoth (freshFlagE x a0) (freshFlagCos x a1)
freshFlagCo x (CoCase a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagCo x a1) (freshFlagCos x a2))
freshFlagCo x (CoCaseR a0 a1 a2 a3 a4 a5) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagCo x a1) (freshBoth (freshFlagCo x a2) (freshBoth (freshFlagCo x a3) (freshBoth (freshFlagCo x a4) (freshFlagCos x a5)))))
freshFlagCo x (CoFieldR _ _ a2 a3 a4 a5) = freshBoth (freshFlagTys x a2) (freshBoth (freshFlagRArgs x a3) (freshBoth (freshFlagEs x a4) (freshFlagRCo x a5)))
freshFlagCo x (CoCoArrL a0) = freshFlagRCo x a0
freshFlagCo x (CoCoArrR a0) = freshFlagRCo x a0
freshFlagCo x (CoAllDom a0) = freshFlagRCo x a0
freshFlagCo x (CoArr a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagCo x a1) (freshFlagCo x a2))
freshFlagCo x (CoAllIndexDom a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagCo x a2) (freshFlagTy x a3)))
freshFlagCo x (CoAllFunFlag a0 a1 a2 a3 a4) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagCo x a1) (freshBoth (freshFlagK x a2) (freshBoth (freshFlagK (Succ x) a3) (freshFlagTy x a4))))
freshFlagCo x (CoAllFunBody a0 a1 a2 a3 a4) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagCo x a1) (freshBoth (freshFlagK x a2) (freshBoth (freshFlagK (Succ x) a3) (freshFlagTy (Succ x) a4))))
freshFlagCo x (CoAll a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagK x a1) (freshFlagCo (Succ x) a2))
freshFlagCo x (CoExists _ a1) = freshFlagCo x a1
freshFlagCo x (CoPi _ _ a2 a3) = freshBoth (freshFlagTy x a2) (freshFlagCo (Succ x) a3)
freshFlagCo x (CoPiD _ _ a2 a3) = freshBoth (freshFlagCo x a2) (freshFlagCo (Succ x) a3)
freshFlagCo x (CoPiDom a0) = freshFlagCo x a0
freshFlagCo x (CoDom a0) = freshFlagCo x a0
freshFlagCo x (CoCod a0) = freshFlagCo x a0
freshFlagCo x (CoInst a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo x a1)
freshFlagCo x (CoInstR a0 a1) = freshBoth (freshFlagCo x a0) (freshFlagCo x a1)
freshFlagCo x (CoCoInst a0 a1 a2) = freshBoth (freshFlagCo x a0) (freshBoth (freshFlagCo x a1) (freshFlagCo x a2))
freshFlagCo x (CoGRefl a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagCo x a1)
freshFlagCo x (CoGReflFun a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagRCo x a1)

-- | The free-variable test for List Co.
freshFlagCos :: Nat -> List Co -> Bool
freshFlagCos _ [] = True
freshFlagCos x (a : as) = freshBoth (freshFlagCo x a) (freshFlagCos x as)

-- | The free-variable test for RCo.
freshFlagRCo :: Nat -> RCo -> Bool
freshFlagRCo x (RCoVar y) = freshIndex x y
freshFlagRCo x (RCoRefl a0) = freshFlagTy x a0
freshFlagRCo x (RCoReplay a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagE x a2) (freshFlagE x a3)))
freshFlagRCo x (RCoPackPush a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagE x a2) (freshFlagRCo x a3)))
freshFlagRCo x (RCoSym a0) = freshFlagRCo x a0
freshFlagRCo x (RCoTrans a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagRCo x a1)
freshFlagRCo x (RCoSub a0) = freshFlagCo x a0
freshFlagRCo x (RCoNew _ a1) = freshFlagTys x a1
freshFlagRCo x (RCoArr a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagRCo x a1) (freshFlagRCo x a2))
freshFlagRCo x (RCoAll a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagK x a1) (freshFlagRCo (Succ x) a2))
freshFlagRCo x (RCoExists _ a1) = freshFlagRCo x a1
freshFlagRCo x (RCoPi _ _ a2 a3) = freshBoth (freshFlagTy x a2) (freshFlagRCo (Succ x) a3)
freshFlagRCo x (RCoPiD _ _ a2 a3) = freshBoth (freshFlagCo x a2) (freshFlagRCo (Succ x) a3)
freshFlagRCo x (RCoCon _ a1) = freshFlagRArgs x a1
freshFlagRCo x (RCoApp a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagCo x a1)
freshFlagRCo x (RCoDom a0) = freshFlagRCo x a0
freshFlagRCo x (RCoCod a0) = freshFlagRCo x a0
freshFlagRCo x (RCoInst a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagTy x a1)
freshFlagRCo x (RCoInstK a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagTy x a1)
freshFlagRCo x (RCoInstArr a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagTy x a1)
freshFlagRCo x (RCoFunDom a0) = freshFlagRCo x a0
freshFlagRCo x (RCoFunInst a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagE x a1)
freshFlagRCo x (RCoPiDom a0) = freshFlagRCo x a0
freshFlagRCo x (RCoInstR a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagE x a1)
freshFlagRCo x (RCoCoInst a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagCo x a1)
freshFlagRCo x (RCoRCoArrL a0) = freshFlagRCo x a0
freshFlagRCo x (RCoRCoArrR a0) = freshFlagRCo x a0
freshFlagRCo x (RCoRCoInst a0 a1) = freshBoth (freshFlagRCo x a0) (freshFlagRCo x a1)
freshFlagRCo x (RCoField _ _ a2 a3 a4 a5) = freshBoth (freshFlagTys x a2) (freshBoth (freshFlagRArgs x a3) (freshBoth (freshFlagEs x a4) (freshFlagRCo x a5)))

-- | The free-variable test for RArg.
freshFlagRArg :: Nat -> RArg -> Bool
freshFlagRArg x (RANom a0) = freshFlagCo x a0
freshFlagRArg x (RARep a0) = freshFlagRCo x a0
freshFlagRArg x (RAPhant a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagTy x a1)

-- | The free-variable test for List RArg.
freshFlagRArgs :: Nat -> List RArg -> Bool
freshFlagRArgs _ [] = True
freshFlagRArgs x (a : as) = freshBoth (freshFlagRArg x a) (freshFlagRArgs x as)

-- | The free-variable test for Expr.
freshFlagE :: Nat -> Expr -> Bool
freshFlagE x (EVar y) = freshIndex x y
freshFlagE _ (EMatch _) = True
freshFlagE x (ELam a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagE (Succ x) a1)
freshFlagE x (ELamR _ a1 a2) = freshBoth (freshFlagTy x a1) (freshFlagE (Succ x) a2)
freshFlagE x (EApp a0 a1) = freshBoth (freshFlagE x a0) (freshFlagE x a1)
freshFlagE x (ETLam a0 a1) = freshBoth (freshFlagK x a0) (freshFlagE (Succ x) a1)
freshFlagE x (ETApp a0 a1) = freshBoth (freshFlagE x a0) (freshFlagTy x a1)
freshFlagE x (ECoLam a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagE (Succ x) a2))
freshFlagE x (ECoLamR a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagE (Succ x) a2))
freshFlagE x (EPack a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshFlagE x a2))
freshFlagE x (EUnpack a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshBoth (freshFlagTy x a2) (freshFlagE (Succ (Succ x)) a3)))
freshFlagE x (EObservedCase a0 a1 a2 a3 a4) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshBoth (freshFlagE x a2) (freshBoth (freshFlagTy x a3) (freshFlagEs (Succ (Succ x)) a4))))
freshFlagE x (EObservedField a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshFlagE x a2))
freshFlagE x (EPrivateField a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshFlagE x a2))
freshFlagE x (EUnpackNested a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshBoth (freshFlagTy x a2) (freshFlagEs (Succ (Succ x)) a3)))
freshFlagE x (EUnpackCase a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshBoth (freshFlagTy x a2) (freshFlagEs (Succ x) a3)))
freshFlagE x (EUnpackPack a0 a1 a2 a3) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagE x a2) (freshFlagE (Succ (Succ x)) a3)))
freshFlagE x (ECoApp a0 a1) = freshBoth (freshFlagE x a0) (freshFlagCo x a1)
freshFlagE x (ECoAppR a0 a1) = freshBoth (freshFlagE x a0) (freshFlagRCo x a1)
freshFlagE x (ECast a0 a1) = freshBoth (freshFlagE x a0) (freshFlagCo x a1)
freshFlagE x (ECastR a0 a1) = freshBoth (freshFlagE x a0) (freshFlagRCo x a1)
freshFlagE x (ECon _ _ a2 _ a4 a5 a6) = freshBoth (freshFlagTys x a2) (freshBoth (freshFlagTys x a4) (freshBoth (freshFlagRArgs x a5) (freshFlagEs x a6)))
freshFlagE x (ECaseLit a0 a1 _ a3 a4) = freshBoth (freshFlagE x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagEs (Succ x) a3) (freshFlagE (Succ x) a4)))
freshFlagE x (ECase a0 a1 a2) = freshBoth (freshFlagE x a0) (freshBoth (freshFlagTy x a1) (freshFlagEs x a2))
freshFlagE x (ECaseMatch a0 a1 a2 a3) = freshBoth (freshFlagE x a0) (freshBoth (freshFlagTy x a1) (freshBoth (freshFlagE x a2) (freshFlagE x a3)))
freshFlagE x (ECaseR a0 a1 a2 a3 a4) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshBoth (freshFlagCo x a2) (freshBoth (freshFlagTy x a3) (freshFlagEs x a4))))
freshFlagE x (ELet a0 a1 a2) = freshBoth (freshFlagTy x a0) (freshBoth (freshFlagE x a1) (freshFlagE (Succ x) a2))
freshFlagE x (EFix a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagE (Succ x) a1)
freshFlagE _ (ELit _) = True
freshFlagE x (ETy a0) = freshFlagTy x a0
freshFlagE x (EAbsurd a0 a1) = freshBoth (freshFlagTy x a0) (freshFlagCo x a1)

-- | The free-variable test for List Expr.
freshFlagEs :: Nat -> List Expr -> Bool
freshFlagEs _ [] = True
freshFlagEs x (a : as) = freshBoth (freshFlagE x a) (freshFlagEs x as)

-- | Decide freshness and retain its Boolean result for Kind.
freshDecisionK :: foreach (x :: Nat) (t :: Kind) -> FreshDecision (freshFlagK x t) (FreshK x t)
freshDecisionK _ KType = ProvenFresh FKKType
freshDecisionK _ (KUnboxed _) = ProvenFresh FKKUnboxed
freshDecisionK x (KTy a0) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FKKTy p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FKKTy p0)
freshDecisionK x (KFun a0 a1 a2) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FKKFun p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionK x a1 of
        Mentioned refute -> Mentioned (\(FKKFun _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionK (Succ x) a2 of
            Mentioned refute -> Mentioned (\(FKKFun _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FKKFun p0 p1 p2)

-- | Decide whether an index is fresh in Kind.
freshDecK :: foreach (x :: Nat) (t :: Kind) -> Maybe (FreshK x t)
freshDecK x t = case freshDecisionK x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for Ty.
freshDecisionTy :: foreach (x :: Nat) (t :: Ty) -> FreshDecision (freshFlagTy x t) (FreshTy x t)
freshDecisionTy x (TVar y) = case indexDecision x y of
    Mentioned refute -> Mentioned (\(FTyVar p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FTyVar p0)
freshDecisionTy _ TMatchability = ProvenFresh FTyTMatchability
freshDecisionTy x (THidden a0) = case freshDecisionE x a0 of
    Mentioned refute -> Mentioned (\(FTyTHidden p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FTyTHidden p0)
freshDecisionTy x (TArr a0 a1 a2) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FTyTArr p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FTyTArr _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionTy x a2 of
            Mentioned refute -> Mentioned (\(FTyTArr _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FTyTArr p0 p1 p2)
freshDecisionTy x (TAll a0 a1 a2) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FTyTAll p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionK x a1 of
        Mentioned refute -> Mentioned (\(FTyTAll _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionTy (Succ x) a2 of
            Mentioned refute -> Mentioned (\(FTyTAll _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FTyTAll p0 p1 p2)
freshDecisionTy x (TExists _ a1 a2) = case freshDecisionK x a1 of
    Mentioned refute -> Mentioned (\(FTyTExists p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy (Succ x) a2 of
        Mentioned refute -> Mentioned (\(FTyTExists _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FTyTExists p0 p1)
freshDecisionTy x (TPi _ a1 a2) = case freshDecisionTy x a1 of
    Mentioned refute -> Mentioned (\(FTyTPi p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy (Succ x) a2 of
        Mentioned refute -> Mentioned (\(FTyTPi _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FTyTPi p0 p1)
freshDecisionTy x (TCoArr a0 a1 a2) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FTyTCoArr p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FTyTCoArr _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionTy (Succ x) a2 of
            Mentioned refute -> Mentioned (\(FTyTCoArr _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FTyTCoArr p0 p1 p2)
freshDecisionTy x (TCoArrR a0 a1 a2) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FTyTCoArrR p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FTyTCoArrR _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionTy (Succ x) a2 of
            Mentioned refute -> Mentioned (\(FTyTCoArrR _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FTyTCoArrR p0 p1 p2)
freshDecisionTy _ (TCon _) = ProvenFresh FTyTCon
freshDecisionTy x (TFam _ a1) = case freshDecisionTys x a1 of
    Mentioned refute -> Mentioned (\(FTyTFam p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FTyTFam p0)
freshDecisionTy _ (TPrim _) = ProvenFresh FTyTPrim
freshDecisionTy x (TApp a0 a1) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FTyTApp p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FTyTApp _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FTyTApp p0 p1)
freshDecisionTy x (TCast a0 a1) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FTyTCast p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionRCo x a1 of
        Mentioned refute -> Mentioned (\(FTyTCast _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FTyTCast p0 p1)
freshDecisionTy x (TCo a0) = case freshDecisionCo x a0 of
    Mentioned refute -> Mentioned (\(FTyTCo p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FTyTCo p0)
freshDecisionTy x (TPro _ _ a2 a3) = case freshDecisionTys x a2 of
    Mentioned refute -> Mentioned (\(FTyTPro p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTys x a3 of
        Mentioned refute -> Mentioned (\(FTyTPro _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FTyTPro p0 p1)
freshDecisionTy x (TTm a0) = case freshDecisionE x a0 of
    Mentioned refute -> Mentioned (\(FTyTTm p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FTyTTm p0)

-- | Decide whether an index is fresh in Ty.
freshDecTy :: foreach (x :: Nat) (t :: Ty) -> Maybe (FreshTy x t)
freshDecTy x t = case freshDecisionTy x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for List Ty.
freshDecisionTys :: foreach (x :: Nat) (t :: List Ty) -> FreshDecision (freshFlagTys x t) (FreshTys x t)
freshDecisionTys _ [] = ProvenFresh TysNil
freshDecisionTys x (a : as) = case freshDecisionTy x a of
    Mentioned refute -> Mentioned (\(TysCons p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTys x as of
        Mentioned refute -> Mentioned (\(TysCons _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (TysCons p0 p1)

-- | Decide whether an index is fresh in List Ty.
freshDecTys :: foreach (x :: Nat) (t :: List Ty) -> Maybe (FreshTys x t)
freshDecTys x t = case freshDecisionTys x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for Co.
freshDecisionCo :: foreach (x :: Nat) (t :: Co) -> FreshDecision (freshFlagCo x t) (FreshCo x t)
freshDecisionCo x (CoVar y) = case indexDecision x y of
    Mentioned refute -> Mentioned (\(FCoVar p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FCoVar p0)
freshDecisionCo x (CoRefl a0) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FCoCoRefl p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FCoCoRefl p0)
freshDecisionCo x (CoSym a0) = case freshDecisionCo x a0 of
    Mentioned refute -> Mentioned (\(FCoCoSym p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FCoCoSym p0)
freshDecisionCo x (CoTrans a0 a1) = case freshDecisionCo x a0 of
    Mentioned refute -> Mentioned (\(FCoCoTrans p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo x a1 of
        Mentioned refute -> Mentioned (\(FCoCoTrans _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FCoCoTrans p0 p1)
freshDecisionCo x (CoCon _ a1) = case freshDecisionCos x a1 of
    Mentioned refute -> Mentioned (\(FCoCoCon p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FCoCoCon p0)
freshDecisionCo x (CoFamily _ _ a2 a3) = case freshDecisionTys x a2 of
    Mentioned refute -> Mentioned (\(FCoCoFamily p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTys x a3 of
        Mentioned refute -> Mentioned (\(FCoCoFamily _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FCoCoFamily p0 p1)
freshDecisionCo x (CoFamilyCong _ a1) = case freshDecisionCos x a1 of
    Mentioned refute -> Mentioned (\(FCoCoFamilyCong p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FCoCoFamilyCong p0)
freshDecisionCo x (CoApp a0 a1) = case freshDecisionCo x a0 of
    Mentioned refute -> Mentioned (\(FCoCoApp p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo x a1 of
        Mentioned refute -> Mentioned (\(FCoCoApp _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FCoCoApp p0 p1)
freshDecisionCo x (CoAppL a0) = case freshDecisionCo x a0 of
    Mentioned refute -> Mentioned (\(FCoCoAppL p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FCoCoAppL p0)
freshDecisionCo x (CoAppR a0) = case freshDecisionCo x a0 of
    Mentioned refute -> Mentioned (\(FCoCoAppR p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FCoCoAppR p0)
freshDecisionCo x (CoPro _ _ a2 a3) = case freshDecisionTys x a2 of
    Mentioned refute -> Mentioned (\(FCoCoPro p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCos x a3 of
        Mentioned refute -> Mentioned (\(FCoCoPro _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FCoCoPro p0 p1)
freshDecisionCo x (CoStep a0 a1) = case freshDecisionE x a0 of
    Mentioned refute -> Mentioned (\(FCoCoStep p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionE x a1 of
        Mentioned refute -> Mentioned (\(FCoCoStep _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FCoCoStep p0 p1)
freshDecisionCo x (CoNth _ a1) = case freshDecisionCo x a1 of
    Mentioned refute -> Mentioned (\(FCoCoNth p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FCoCoNth p0)
freshDecisionCo x (CoField _ _ a2 a3 a4 a5) = case freshDecisionTys x a2 of
    Mentioned refute -> Mentioned (\(FCoCoField p _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionRArgs x a3 of
        Mentioned refute -> Mentioned (\(FCoCoField _ p _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionEs x a4 of
            Mentioned refute -> Mentioned (\(FCoCoField _ _ p _) -> refute p)
            ProvenFresh p2 -> case freshDecisionCo x a5 of
                Mentioned refute -> Mentioned (\(FCoCoField _ _ _ p) -> refute p)
                ProvenFresh p3 -> ProvenFresh (FCoCoField p0 p1 p2 p3)
freshDecisionCo x (CoCall a0 a1) = case freshDecisionE x a0 of
    Mentioned refute -> Mentioned (\(FCoCoCall p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCos x a1 of
        Mentioned refute -> Mentioned (\(FCoCoCall _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FCoCoCall p0 p1)
freshDecisionCo x (CoCase a0 a1 a2) = case freshDecisionCo x a0 of
    Mentioned refute -> Mentioned (\(FCoCoCase p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo x a1 of
        Mentioned refute -> Mentioned (\(FCoCoCase _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionCos x a2 of
            Mentioned refute -> Mentioned (\(FCoCoCase _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FCoCoCase p0 p1 p2)
freshDecisionCo x (CoCaseR a0 a1 a2 a3 a4 a5) = case freshDecisionCo x a0 of
    Mentioned refute -> Mentioned (\(FCoCoCaseR p _ _ _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo x a1 of
        Mentioned refute -> Mentioned (\(FCoCoCaseR _ p _ _ _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionCo x a2 of
            Mentioned refute -> Mentioned (\(FCoCoCaseR _ _ p _ _ _) -> refute p)
            ProvenFresh p2 -> case freshDecisionCo x a3 of
                Mentioned refute -> Mentioned (\(FCoCoCaseR _ _ _ p _ _) -> refute p)
                ProvenFresh p3 -> case freshDecisionCo x a4 of
                    Mentioned refute -> Mentioned (\(FCoCoCaseR _ _ _ _ p _) -> refute p)
                    ProvenFresh p4 -> case freshDecisionCos x a5 of
                        Mentioned refute -> Mentioned (\(FCoCoCaseR _ _ _ _ _ p) -> refute p)
                        ProvenFresh p5 -> ProvenFresh (FCoCoCaseR p0 p1 p2 p3 p4 p5)
freshDecisionCo x (CoFieldR _ _ a2 a3 a4 a5) = case freshDecisionTys x a2 of
    Mentioned refute -> Mentioned (\(FCoCoFieldR p _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionRArgs x a3 of
        Mentioned refute -> Mentioned (\(FCoCoFieldR _ p _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionEs x a4 of
            Mentioned refute -> Mentioned (\(FCoCoFieldR _ _ p _) -> refute p)
            ProvenFresh p2 -> case freshDecisionRCo x a5 of
                Mentioned refute -> Mentioned (\(FCoCoFieldR _ _ _ p) -> refute p)
                ProvenFresh p3 -> ProvenFresh (FCoCoFieldR p0 p1 p2 p3)
freshDecisionCo x (CoCoArrL a0) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FCoCoCoArrL p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FCoCoCoArrL p0)
freshDecisionCo x (CoCoArrR a0) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FCoCoCoArrR p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FCoCoCoArrR p0)
freshDecisionCo x (CoAllDom a0) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FCoCoAllDom p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FCoCoAllDom p0)
freshDecisionCo x (CoArr a0 a1 a2) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FCoCoArr p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo x a1 of
        Mentioned refute -> Mentioned (\(FCoCoArr _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionCo x a2 of
            Mentioned refute -> Mentioned (\(FCoCoArr _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FCoCoArr p0 p1 p2)
freshDecisionCo x (CoAllIndexDom a0 a1 a2 a3) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FCoCoAllIndexDom p _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FCoCoAllIndexDom _ p _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionCo x a2 of
            Mentioned refute -> Mentioned (\(FCoCoAllIndexDom _ _ p _) -> refute p)
            ProvenFresh p2 -> case freshDecisionTy x a3 of
                Mentioned refute -> Mentioned (\(FCoCoAllIndexDom _ _ _ p) -> refute p)
                ProvenFresh p3 -> ProvenFresh (FCoCoAllIndexDom p0 p1 p2 p3)
freshDecisionCo x (CoAllFunFlag a0 a1 a2 a3 a4) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FCoCoAllFunFlag p _ _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo x a1 of
        Mentioned refute -> Mentioned (\(FCoCoAllFunFlag _ p _ _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionK x a2 of
            Mentioned refute -> Mentioned (\(FCoCoAllFunFlag _ _ p _ _) -> refute p)
            ProvenFresh p2 -> case freshDecisionK (Succ x) a3 of
                Mentioned refute -> Mentioned (\(FCoCoAllFunFlag _ _ _ p _) -> refute p)
                ProvenFresh p3 -> case freshDecisionTy x a4 of
                    Mentioned refute -> Mentioned (\(FCoCoAllFunFlag _ _ _ _ p) -> refute p)
                    ProvenFresh p4 -> ProvenFresh (FCoCoAllFunFlag p0 p1 p2 p3 p4)
freshDecisionCo x (CoAllFunBody a0 a1 a2 a3 a4) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FCoCoAllFunBody p _ _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo x a1 of
        Mentioned refute -> Mentioned (\(FCoCoAllFunBody _ p _ _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionK x a2 of
            Mentioned refute -> Mentioned (\(FCoCoAllFunBody _ _ p _ _) -> refute p)
            ProvenFresh p2 -> case freshDecisionK (Succ x) a3 of
                Mentioned refute -> Mentioned (\(FCoCoAllFunBody _ _ _ p _) -> refute p)
                ProvenFresh p3 -> case freshDecisionTy (Succ x) a4 of
                    Mentioned refute -> Mentioned (\(FCoCoAllFunBody _ _ _ _ p) -> refute p)
                    ProvenFresh p4 -> ProvenFresh (FCoCoAllFunBody p0 p1 p2 p3 p4)
freshDecisionCo x (CoAll a0 a1 a2) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FCoCoAll p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionK x a1 of
        Mentioned refute -> Mentioned (\(FCoCoAll _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionCo (Succ x) a2 of
            Mentioned refute -> Mentioned (\(FCoCoAll _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FCoCoAll p0 p1 p2)
freshDecisionCo x (CoExists _ a1) = case freshDecisionCo x a1 of
    Mentioned refute -> Mentioned (\(FCoCoExists p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FCoCoExists p0)
freshDecisionCo x (CoPi _ _ a2 a3) = case freshDecisionTy x a2 of
    Mentioned refute -> Mentioned (\(FCoCoPi p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo (Succ x) a3 of
        Mentioned refute -> Mentioned (\(FCoCoPi _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FCoCoPi p0 p1)
freshDecisionCo x (CoPiD _ _ a2 a3) = case freshDecisionCo x a2 of
    Mentioned refute -> Mentioned (\(FCoCoPiD p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo (Succ x) a3 of
        Mentioned refute -> Mentioned (\(FCoCoPiD _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FCoCoPiD p0 p1)
freshDecisionCo x (CoPiDom a0) = case freshDecisionCo x a0 of
    Mentioned refute -> Mentioned (\(FCoCoPiDom p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FCoCoPiDom p0)
freshDecisionCo x (CoDom a0) = case freshDecisionCo x a0 of
    Mentioned refute -> Mentioned (\(FCoCoDom p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FCoCoDom p0)
freshDecisionCo x (CoCod a0) = case freshDecisionCo x a0 of
    Mentioned refute -> Mentioned (\(FCoCoCod p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FCoCoCod p0)
freshDecisionCo x (CoInst a0 a1) = case freshDecisionCo x a0 of
    Mentioned refute -> Mentioned (\(FCoCoInst p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo x a1 of
        Mentioned refute -> Mentioned (\(FCoCoInst _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FCoCoInst p0 p1)
freshDecisionCo x (CoInstR a0 a1) = case freshDecisionCo x a0 of
    Mentioned refute -> Mentioned (\(FCoCoInstR p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo x a1 of
        Mentioned refute -> Mentioned (\(FCoCoInstR _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FCoCoInstR p0 p1)
freshDecisionCo x (CoCoInst a0 a1 a2) = case freshDecisionCo x a0 of
    Mentioned refute -> Mentioned (\(FCoCoCoInst p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo x a1 of
        Mentioned refute -> Mentioned (\(FCoCoCoInst _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionCo x a2 of
            Mentioned refute -> Mentioned (\(FCoCoCoInst _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FCoCoCoInst p0 p1 p2)
freshDecisionCo x (CoGRefl a0 a1) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FCoCoGRefl p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo x a1 of
        Mentioned refute -> Mentioned (\(FCoCoGRefl _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FCoCoGRefl p0 p1)
freshDecisionCo x (CoGReflFun a0 a1) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FCoCoGReflFun p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionRCo x a1 of
        Mentioned refute -> Mentioned (\(FCoCoGReflFun _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FCoCoGReflFun p0 p1)

-- | Decide whether an index is fresh in Co.
freshDecCo :: foreach (x :: Nat) (t :: Co) -> Maybe (FreshCo x t)
freshDecCo x t = case freshDecisionCo x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for List Co.
freshDecisionCos :: foreach (x :: Nat) (t :: List Co) -> FreshDecision (freshFlagCos x t) (FreshCos x t)
freshDecisionCos _ [] = ProvenFresh CosNil
freshDecisionCos x (a : as) = case freshDecisionCo x a of
    Mentioned refute -> Mentioned (\(CosCons p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCos x as of
        Mentioned refute -> Mentioned (\(CosCons _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (CosCons p0 p1)

-- | Decide whether an index is fresh in List Co.
freshDecCos :: foreach (x :: Nat) (t :: List Co) -> Maybe (FreshCos x t)
freshDecCos x t = case freshDecisionCos x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for RCo.
freshDecisionRCo :: foreach (x :: Nat) (t :: RCo) -> FreshDecision (freshFlagRCo x t) (FreshRCo x t)
freshDecisionRCo x (RCoVar y) = case indexDecision x y of
    Mentioned refute -> Mentioned (\(FRCoVar p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FRCoVar p0)
freshDecisionRCo x (RCoRefl a0) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoRefl p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FRCoRCoRefl p0)
freshDecisionRCo x (RCoReplay a0 a1 a2 a3) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoReplay p _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FRCoRCoReplay _ p _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionE x a2 of
            Mentioned refute -> Mentioned (\(FRCoRCoReplay _ _ p _) -> refute p)
            ProvenFresh p2 -> case freshDecisionE x a3 of
                Mentioned refute -> Mentioned (\(FRCoRCoReplay _ _ _ p) -> refute p)
                ProvenFresh p3 -> ProvenFresh (FRCoRCoReplay p0 p1 p2 p3)
freshDecisionRCo x (RCoPackPush a0 a1 a2 a3) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoPackPush p _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FRCoRCoPackPush _ p _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionE x a2 of
            Mentioned refute -> Mentioned (\(FRCoRCoPackPush _ _ p _) -> refute p)
            ProvenFresh p2 -> case freshDecisionRCo x a3 of
                Mentioned refute -> Mentioned (\(FRCoRCoPackPush _ _ _ p) -> refute p)
                ProvenFresh p3 -> ProvenFresh (FRCoRCoPackPush p0 p1 p2 p3)
freshDecisionRCo x (RCoSym a0) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoSym p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FRCoRCoSym p0)
freshDecisionRCo x (RCoTrans a0 a1) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoTrans p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionRCo x a1 of
        Mentioned refute -> Mentioned (\(FRCoRCoTrans _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FRCoRCoTrans p0 p1)
freshDecisionRCo x (RCoSub a0) = case freshDecisionCo x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoSub p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FRCoRCoSub p0)
freshDecisionRCo x (RCoNew _ a1) = case freshDecisionTys x a1 of
    Mentioned refute -> Mentioned (\(FRCoRCoNew p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FRCoRCoNew p0)
freshDecisionRCo x (RCoArr a0 a1 a2) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoArr p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionRCo x a1 of
        Mentioned refute -> Mentioned (\(FRCoRCoArr _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionRCo x a2 of
            Mentioned refute -> Mentioned (\(FRCoRCoArr _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FRCoRCoArr p0 p1 p2)
freshDecisionRCo x (RCoAll a0 a1 a2) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoAll p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionK x a1 of
        Mentioned refute -> Mentioned (\(FRCoRCoAll _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionRCo (Succ x) a2 of
            Mentioned refute -> Mentioned (\(FRCoRCoAll _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FRCoRCoAll p0 p1 p2)
freshDecisionRCo x (RCoExists _ a1) = case freshDecisionRCo x a1 of
    Mentioned refute -> Mentioned (\(FRCoRCoExists p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FRCoRCoExists p0)
freshDecisionRCo x (RCoPi _ _ a2 a3) = case freshDecisionTy x a2 of
    Mentioned refute -> Mentioned (\(FRCoRCoPi p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionRCo (Succ x) a3 of
        Mentioned refute -> Mentioned (\(FRCoRCoPi _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FRCoRCoPi p0 p1)
freshDecisionRCo x (RCoPiD _ _ a2 a3) = case freshDecisionCo x a2 of
    Mentioned refute -> Mentioned (\(FRCoRCoPiD p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionRCo (Succ x) a3 of
        Mentioned refute -> Mentioned (\(FRCoRCoPiD _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FRCoRCoPiD p0 p1)
freshDecisionRCo x (RCoCon _ a1) = case freshDecisionRArgs x a1 of
    Mentioned refute -> Mentioned (\(FRCoRCoCon p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FRCoRCoCon p0)
freshDecisionRCo x (RCoApp a0 a1) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoApp p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo x a1 of
        Mentioned refute -> Mentioned (\(FRCoRCoApp _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FRCoRCoApp p0 p1)
freshDecisionRCo x (RCoDom a0) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoDom p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FRCoRCoDom p0)
freshDecisionRCo x (RCoCod a0) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoCod p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FRCoRCoCod p0)
freshDecisionRCo x (RCoInst a0 a1) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoInst p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FRCoRCoInst _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FRCoRCoInst p0 p1)
freshDecisionRCo x (RCoInstK a0 a1) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoInstK p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FRCoRCoInstK _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FRCoRCoInstK p0 p1)
freshDecisionRCo x (RCoInstArr a0 a1) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoInstArr p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FRCoRCoInstArr _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FRCoRCoInstArr p0 p1)
freshDecisionRCo x (RCoFunDom a0) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoFunDom p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FRCoRCoFunDom p0)
freshDecisionRCo x (RCoFunInst a0 a1) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoFunInst p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionE x a1 of
        Mentioned refute -> Mentioned (\(FRCoRCoFunInst _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FRCoRCoFunInst p0 p1)
freshDecisionRCo x (RCoPiDom a0) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoPiDom p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FRCoRCoPiDom p0)
freshDecisionRCo x (RCoInstR a0 a1) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoInstR p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionE x a1 of
        Mentioned refute -> Mentioned (\(FRCoRCoInstR _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FRCoRCoInstR p0 p1)
freshDecisionRCo x (RCoCoInst a0 a1) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoCoInst p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo x a1 of
        Mentioned refute -> Mentioned (\(FRCoRCoCoInst _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FRCoRCoCoInst p0 p1)
freshDecisionRCo x (RCoRCoArrL a0) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoRCoArrL p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FRCoRCoRCoArrL p0)
freshDecisionRCo x (RCoRCoArrR a0) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoRCoArrR p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FRCoRCoRCoArrR p0)
freshDecisionRCo x (RCoRCoInst a0 a1) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FRCoRCoRCoInst p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionRCo x a1 of
        Mentioned refute -> Mentioned (\(FRCoRCoRCoInst _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FRCoRCoRCoInst p0 p1)
freshDecisionRCo x (RCoField _ _ a2 a3 a4 a5) = case freshDecisionTys x a2 of
    Mentioned refute -> Mentioned (\(FRCoRCoField p _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionRArgs x a3 of
        Mentioned refute -> Mentioned (\(FRCoRCoField _ p _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionEs x a4 of
            Mentioned refute -> Mentioned (\(FRCoRCoField _ _ p _) -> refute p)
            ProvenFresh p2 -> case freshDecisionRCo x a5 of
                Mentioned refute -> Mentioned (\(FRCoRCoField _ _ _ p) -> refute p)
                ProvenFresh p3 -> ProvenFresh (FRCoRCoField p0 p1 p2 p3)

-- | Decide whether an index is fresh in RCo.
freshDecRCo :: foreach (x :: Nat) (t :: RCo) -> Maybe (FreshRCo x t)
freshDecRCo x t = case freshDecisionRCo x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for RArg.
freshDecisionRArg :: foreach (x :: Nat) (t :: RArg) -> FreshDecision (freshFlagRArg x t) (FreshRArg x t)
freshDecisionRArg x (RANom a0) = case freshDecisionCo x a0 of
    Mentioned refute -> Mentioned (\(FRArgRANom p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FRArgRANom p0)
freshDecisionRArg x (RARep a0) = case freshDecisionRCo x a0 of
    Mentioned refute -> Mentioned (\(FRArgRARep p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FRArgRARep p0)
freshDecisionRArg x (RAPhant a0 a1) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FRArgRAPhant p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FRArgRAPhant _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FRArgRAPhant p0 p1)

-- | Decide whether an index is fresh in RArg.
freshDecRArg :: foreach (x :: Nat) (t :: RArg) -> Maybe (FreshRArg x t)
freshDecRArg x t = case freshDecisionRArg x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for List RArg.
freshDecisionRArgs :: foreach (x :: Nat) (t :: List RArg) -> FreshDecision (freshFlagRArgs x t) (FreshRArgs x t)
freshDecisionRArgs _ [] = ProvenFresh RArgsNil
freshDecisionRArgs x (a : as) = case freshDecisionRArg x a of
    Mentioned refute -> Mentioned (\(RArgsCons p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionRArgs x as of
        Mentioned refute -> Mentioned (\(RArgsCons _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (RArgsCons p0 p1)

-- | Decide whether an index is fresh in List RArg.
freshDecRArgs :: foreach (x :: Nat) (t :: List RArg) -> Maybe (FreshRArgs x t)
freshDecRArgs x t = case freshDecisionRArgs x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for Expr.
freshDecisionE :: foreach (x :: Nat) (t :: Expr) -> FreshDecision (freshFlagE x t) (FreshE x t)
freshDecisionE x (EVar y) = case indexDecision x y of
    Mentioned refute -> Mentioned (\(FEVar p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FEVar p0)
freshDecisionE _ (EMatch _) = ProvenFresh FEEMatch
freshDecisionE x (ELam a0 a1) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FEELam p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionE (Succ x) a1 of
        Mentioned refute -> Mentioned (\(FEELam _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FEELam p0 p1)
freshDecisionE x (ELamR _ a1 a2) = case freshDecisionTy x a1 of
    Mentioned refute -> Mentioned (\(FEELamR p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionE (Succ x) a2 of
        Mentioned refute -> Mentioned (\(FEELamR _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FEELamR p0 p1)
freshDecisionE x (EApp a0 a1) = case freshDecisionE x a0 of
    Mentioned refute -> Mentioned (\(FEEApp p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionE x a1 of
        Mentioned refute -> Mentioned (\(FEEApp _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FEEApp p0 p1)
freshDecisionE x (ETLam a0 a1) = case freshDecisionK x a0 of
    Mentioned refute -> Mentioned (\(FEETLam p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionE (Succ x) a1 of
        Mentioned refute -> Mentioned (\(FEETLam _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FEETLam p0 p1)
freshDecisionE x (ETApp a0 a1) = case freshDecisionE x a0 of
    Mentioned refute -> Mentioned (\(FEETApp p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FEETApp _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FEETApp p0 p1)
freshDecisionE x (ECoLam a0 a1 a2) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FEECoLam p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FEECoLam _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionE (Succ x) a2 of
            Mentioned refute -> Mentioned (\(FEECoLam _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FEECoLam p0 p1 p2)
freshDecisionE x (ECoLamR a0 a1 a2) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FEECoLamR p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FEECoLamR _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionE (Succ x) a2 of
            Mentioned refute -> Mentioned (\(FEECoLamR _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FEECoLamR p0 p1 p2)
freshDecisionE x (EPack a0 a1 a2) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FEEPack p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FEEPack _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionE x a2 of
            Mentioned refute -> Mentioned (\(FEEPack _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FEEPack p0 p1 p2)
freshDecisionE x (EUnpack a0 a1 a2 a3) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FEEUnpack p _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionE x a1 of
        Mentioned refute -> Mentioned (\(FEEUnpack _ p _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionTy x a2 of
            Mentioned refute -> Mentioned (\(FEEUnpack _ _ p _) -> refute p)
            ProvenFresh p2 -> case freshDecisionE (Succ (Succ x)) a3 of
                Mentioned refute -> Mentioned (\(FEEUnpack _ _ _ p) -> refute p)
                ProvenFresh p3 -> ProvenFresh (FEEUnpack p0 p1 p2 p3)
freshDecisionE x (EObservedCase a0 a1 a2 a3 a4) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FEEObservedCase p _ _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionE x a1 of
        Mentioned refute -> Mentioned (\(FEEObservedCase _ p _ _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionE x a2 of
            Mentioned refute -> Mentioned (\(FEEObservedCase _ _ p _ _) -> refute p)
            ProvenFresh p2 -> case freshDecisionTy x a3 of
                Mentioned refute -> Mentioned (\(FEEObservedCase _ _ _ p _) -> refute p)
                ProvenFresh p3 -> case freshDecisionEs (Succ (Succ x)) a4 of
                    Mentioned refute -> Mentioned (\(FEEObservedCase _ _ _ _ p) -> refute p)
                    ProvenFresh p4 -> ProvenFresh (FEEObservedCase p0 p1 p2 p3 p4)
freshDecisionE x (EObservedField a0 a1 a2) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FEEObservedField p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionE x a1 of
        Mentioned refute -> Mentioned (\(FEEObservedField _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionE x a2 of
            Mentioned refute -> Mentioned (\(FEEObservedField _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FEEObservedField p0 p1 p2)
freshDecisionE x (EPrivateField a0 a1 a2) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FEEPrivateField p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionE x a1 of
        Mentioned refute -> Mentioned (\(FEEPrivateField _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionE x a2 of
            Mentioned refute -> Mentioned (\(FEEPrivateField _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FEEPrivateField p0 p1 p2)
freshDecisionE x (EUnpackNested a0 a1 a2 a3) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FEEUnpackNested p _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionE x a1 of
        Mentioned refute -> Mentioned (\(FEEUnpackNested _ p _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionTy x a2 of
            Mentioned refute -> Mentioned (\(FEEUnpackNested _ _ p _) -> refute p)
            ProvenFresh p2 -> case freshDecisionEs (Succ (Succ x)) a3 of
                Mentioned refute -> Mentioned (\(FEEUnpackNested _ _ _ p) -> refute p)
                ProvenFresh p3 -> ProvenFresh (FEEUnpackNested p0 p1 p2 p3)
freshDecisionE x (EUnpackCase a0 a1 a2 a3) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FEEUnpackCase p _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionE x a1 of
        Mentioned refute -> Mentioned (\(FEEUnpackCase _ p _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionTy x a2 of
            Mentioned refute -> Mentioned (\(FEEUnpackCase _ _ p _) -> refute p)
            ProvenFresh p2 -> case freshDecisionEs (Succ x) a3 of
                Mentioned refute -> Mentioned (\(FEEUnpackCase _ _ _ p) -> refute p)
                ProvenFresh p3 -> ProvenFresh (FEEUnpackCase p0 p1 p2 p3)
freshDecisionE x (EUnpackPack a0 a1 a2 a3) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FEEUnpackPack p _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FEEUnpackPack _ p _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionE x a2 of
            Mentioned refute -> Mentioned (\(FEEUnpackPack _ _ p _) -> refute p)
            ProvenFresh p2 -> case freshDecisionE (Succ (Succ x)) a3 of
                Mentioned refute -> Mentioned (\(FEEUnpackPack _ _ _ p) -> refute p)
                ProvenFresh p3 -> ProvenFresh (FEEUnpackPack p0 p1 p2 p3)
freshDecisionE x (ECoApp a0 a1) = case freshDecisionE x a0 of
    Mentioned refute -> Mentioned (\(FEECoApp p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo x a1 of
        Mentioned refute -> Mentioned (\(FEECoApp _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FEECoApp p0 p1)
freshDecisionE x (ECoAppR a0 a1) = case freshDecisionE x a0 of
    Mentioned refute -> Mentioned (\(FEECoAppR p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionRCo x a1 of
        Mentioned refute -> Mentioned (\(FEECoAppR _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FEECoAppR p0 p1)
freshDecisionE x (ECast a0 a1) = case freshDecisionE x a0 of
    Mentioned refute -> Mentioned (\(FEECast p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo x a1 of
        Mentioned refute -> Mentioned (\(FEECast _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FEECast p0 p1)
freshDecisionE x (ECastR a0 a1) = case freshDecisionE x a0 of
    Mentioned refute -> Mentioned (\(FEECastR p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionRCo x a1 of
        Mentioned refute -> Mentioned (\(FEECastR _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FEECastR p0 p1)
freshDecisionE x (ECon _ _ a2 _ a4 a5 a6) = case freshDecisionTys x a2 of
    Mentioned refute -> Mentioned (\(FEECon p _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTys x a4 of
        Mentioned refute -> Mentioned (\(FEECon _ p _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionRArgs x a5 of
            Mentioned refute -> Mentioned (\(FEECon _ _ p _) -> refute p)
            ProvenFresh p2 -> case freshDecisionEs x a6 of
                Mentioned refute -> Mentioned (\(FEECon _ _ _ p) -> refute p)
                ProvenFresh p3 -> ProvenFresh (FEECon p0 p1 p2 p3)
freshDecisionE x (ECaseLit a0 a1 _ a3 a4) = case freshDecisionE x a0 of
    Mentioned refute -> Mentioned (\(FEECaseLit p _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FEECaseLit _ p _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionEs (Succ x) a3 of
            Mentioned refute -> Mentioned (\(FEECaseLit _ _ p _) -> refute p)
            ProvenFresh p2 -> case freshDecisionE (Succ x) a4 of
                Mentioned refute -> Mentioned (\(FEECaseLit _ _ _ p) -> refute p)
                ProvenFresh p3 -> ProvenFresh (FEECaseLit p0 p1 p2 p3)
freshDecisionE x (ECase a0 a1 a2) = case freshDecisionE x a0 of
    Mentioned refute -> Mentioned (\(FEECase p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FEECase _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionEs x a2 of
            Mentioned refute -> Mentioned (\(FEECase _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FEECase p0 p1 p2)
freshDecisionE x (ECaseMatch a0 a1 a2 a3) = case freshDecisionE x a0 of
    Mentioned refute -> Mentioned (\(FEECaseMatch p _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionTy x a1 of
        Mentioned refute -> Mentioned (\(FEECaseMatch _ p _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionE x a2 of
            Mentioned refute -> Mentioned (\(FEECaseMatch _ _ p _) -> refute p)
            ProvenFresh p2 -> case freshDecisionE x a3 of
                Mentioned refute -> Mentioned (\(FEECaseMatch _ _ _ p) -> refute p)
                ProvenFresh p3 -> ProvenFresh (FEECaseMatch p0 p1 p2 p3)
freshDecisionE x (ECaseR a0 a1 a2 a3 a4) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FEECaseR p _ _ _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionE x a1 of
        Mentioned refute -> Mentioned (\(FEECaseR _ p _ _ _) -> refute p)
        ProvenFresh p1 -> case freshDecisionCo x a2 of
            Mentioned refute -> Mentioned (\(FEECaseR _ _ p _ _) -> refute p)
            ProvenFresh p2 -> case freshDecisionTy x a3 of
                Mentioned refute -> Mentioned (\(FEECaseR _ _ _ p _) -> refute p)
                ProvenFresh p3 -> case freshDecisionEs x a4 of
                    Mentioned refute -> Mentioned (\(FEECaseR _ _ _ _ p) -> refute p)
                    ProvenFresh p4 -> ProvenFresh (FEECaseR p0 p1 p2 p3 p4)
freshDecisionE x (ELet a0 a1 a2) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FEELet p _ _) -> refute p)
    ProvenFresh p0 -> case freshDecisionE x a1 of
        Mentioned refute -> Mentioned (\(FEELet _ p _) -> refute p)
        ProvenFresh p1 -> case freshDecisionE (Succ x) a2 of
            Mentioned refute -> Mentioned (\(FEELet _ _ p) -> refute p)
            ProvenFresh p2 -> ProvenFresh (FEELet p0 p1 p2)
freshDecisionE x (EFix a0 a1) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FEEFix p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionE (Succ x) a1 of
        Mentioned refute -> Mentioned (\(FEEFix _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FEEFix p0 p1)
freshDecisionE _ (ELit _) = ProvenFresh FEELit
freshDecisionE x (ETy a0) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FEETy p) -> refute p)
    ProvenFresh p0 -> ProvenFresh (FEETy p0)
freshDecisionE x (EAbsurd a0 a1) = case freshDecisionTy x a0 of
    Mentioned refute -> Mentioned (\(FEEAbsurd p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionCo x a1 of
        Mentioned refute -> Mentioned (\(FEEAbsurd _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (FEEAbsurd p0 p1)

-- | Decide whether an index is fresh in Expr.
freshDecE :: foreach (x :: Nat) (t :: Expr) -> Maybe (FreshE x t)
freshDecE x t = case freshDecisionE x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Decide freshness and retain its Boolean result for List Expr.
freshDecisionEs :: foreach (x :: Nat) (t :: List Expr) -> FreshDecision (freshFlagEs x t) (FreshEs x t)
freshDecisionEs _ [] = ProvenFresh EsNil
freshDecisionEs x (a : as) = case freshDecisionE x a of
    Mentioned refute -> Mentioned (\(EsCons p _) -> refute p)
    ProvenFresh p0 -> case freshDecisionEs x as of
        Mentioned refute -> Mentioned (\(EsCons _ p) -> refute p)
        ProvenFresh p1 -> ProvenFresh (EsCons p0 p1)

-- | Decide whether an index is fresh in List Expr.
freshDecEs :: foreach (x :: Nat) (t :: List Expr) -> Maybe (FreshEs x t)
freshDecEs x t = case freshDecisionEs x t of
    ProvenFresh proof -> Just proof
    Mentioned _ -> Nothing

-- | Reflect freshness below a substitution cutoff in Kind.
unsubstFreshK :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: Kind) -> LTNat x c -> FreshK x (substKind c s t) -> FreshK x t
unsubstFreshK _ _ _ KType _ FKKType = FKKType
unsubstFreshK _ _ _ (KUnboxed _) _ FKKUnboxed = FKKUnboxed
unsubstFreshK x c s (KTy a0) lt (FKKTy p0) = FKKTy (unsubstFreshTy x c s a0 lt p0)
unsubstFreshK x c s (KFun a0 a1 a2) lt (FKKFun p0 p1 p2) = FKKFun (unsubstFreshTy x c s a0 lt p0) (unsubstFreshK x c s a1 lt p1) (unsubstFreshK (Succ x) (Succ c) (shiftRepl Zero s) a2 (LESucc lt) p2)

-- | Reflect freshness below a substitution cutoff in Ty.
unsubstFreshTy :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: Ty) -> LTNat x c -> FreshTy x (substTy c s t) -> FreshTy x t
unsubstFreshTy x _ _ (TVar y) lt fresh = case Ord.tri x y of
    Ord.TriLt p -> FTyVar (NeqLt p)
    Ord.TriGt _ eq le -> FTyVar (NeqGt (Ord.triGtToLt eq le))
    Ord.TriEq Refl -> case thickLtE lt of Refl -> case fresh of FTyVar n -> neqIrrefl n
unsubstFreshTy _ _ _ TMatchability _ FTyTMatchability = FTyTMatchability
unsubstFreshTy x c s (THidden a0) lt (FTyTHidden p0) = FTyTHidden (unsubstFreshE x c s a0 lt p0)
unsubstFreshTy x c s (TArr a0 a1 a2) lt (FTyTArr p0 p1 p2) = FTyTArr (unsubstFreshTy x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1) (unsubstFreshTy x c s a2 lt p2)
unsubstFreshTy x c s (TAll a0 a1 a2) lt (FTyTAll p0 p1 p2) = FTyTAll (unsubstFreshTy x c s a0 lt p0) (unsubstFreshK x c s a1 lt p1) (unsubstFreshTy (Succ x) (Succ c) (shiftRepl Zero s) a2 (LESucc lt) p2)
unsubstFreshTy x c s (TExists _ a1 a2) lt (FTyTExists p0 p1) = FTyTExists (unsubstFreshK x c s a1 lt p0) (unsubstFreshTy (Succ x) (Succ c) (shiftRepl Zero s) a2 (LESucc lt) p1)
unsubstFreshTy x c s (TPi _ a1 a2) lt (FTyTPi p0 p1) = FTyTPi (unsubstFreshTy x c s a1 lt p0) (unsubstFreshTy (Succ x) (Succ c) (shiftRepl Zero s) a2 (LESucc lt) p1)
unsubstFreshTy x c s (TCoArr a0 a1 a2) lt (FTyTCoArr p0 p1 p2) = FTyTCoArr (unsubstFreshTy x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1) (unsubstFreshTy (Succ x) (Succ c) (shiftRepl Zero s) a2 (LESucc lt) p2)
unsubstFreshTy x c s (TCoArrR a0 a1 a2) lt (FTyTCoArrR p0 p1 p2) = FTyTCoArrR (unsubstFreshTy x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1) (unsubstFreshTy (Succ x) (Succ c) (shiftRepl Zero s) a2 (LESucc lt) p2)
unsubstFreshTy _ _ _ (TCon _) _ FTyTCon = FTyTCon
unsubstFreshTy x c s (TFam _ a1) lt (FTyTFam p0) = FTyTFam (unsubstFreshTys x c s a1 lt p0)
unsubstFreshTy _ _ _ (TPrim _) _ FTyTPrim = FTyTPrim
unsubstFreshTy x c s (TApp a0 a1) lt (FTyTApp p0 p1) = FTyTApp (unsubstFreshTy x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1)
unsubstFreshTy x c s (TCast a0 a1) lt (FTyTCast p0 p1) = FTyTCast (unsubstFreshTy x c s a0 lt p0) (unsubstFreshRCo x c s a1 lt p1)
unsubstFreshTy x c s (TCo a0) lt (FTyTCo p0) = FTyTCo (unsubstFreshCo x c s a0 lt p0)
unsubstFreshTy x c s (TPro _ _ a2 a3) lt (FTyTPro p0 p1) = FTyTPro (unsubstFreshTys x c s a2 lt p0) (unsubstFreshTys x c s a3 lt p1)
unsubstFreshTy x c s (TTm a0) lt (FTyTTm p0) = FTyTTm (unsubstFreshE x c s a0 lt p0)

-- | Reflect freshness below a substitution cutoff in List Ty.
unsubstFreshTys :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: List Ty) -> LTNat x c -> FreshTys x (substTys c s t) -> FreshTys x t
unsubstFreshTys _ _ _ [] _ TysNil = TysNil
unsubstFreshTys x c s (a : as) lt (TysCons p0 p1) = TysCons (unsubstFreshTy x c s a lt p0) (unsubstFreshTys x c s as lt p1)

-- | Reflect freshness below a substitution cutoff in Co.
unsubstFreshCo :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: Co) -> LTNat x c -> FreshCo x (substCo c s t) -> FreshCo x t
unsubstFreshCo x _ _ (CoVar y) lt fresh = case Ord.tri x y of
    Ord.TriLt p -> FCoVar (NeqLt p)
    Ord.TriGt _ eq le -> FCoVar (NeqGt (Ord.triGtToLt eq le))
    Ord.TriEq Refl -> case thickLtE lt of Refl -> case fresh of FCoVar n -> neqIrrefl n
unsubstFreshCo x c s (CoRefl a0) lt (FCoCoRefl p0) = FCoCoRefl (unsubstFreshTy x c s a0 lt p0)
unsubstFreshCo x c s (CoSym a0) lt (FCoCoSym p0) = FCoCoSym (unsubstFreshCo x c s a0 lt p0)
unsubstFreshCo x c s (CoTrans a0 a1) lt (FCoCoTrans p0 p1) = FCoCoTrans (unsubstFreshCo x c s a0 lt p0) (unsubstFreshCo x c s a1 lt p1)
unsubstFreshCo x c s (CoCon _ a1) lt (FCoCoCon p0) = FCoCoCon (unsubstFreshCos x c s a1 lt p0)
unsubstFreshCo x c s (CoFamily _ _ a2 a3) lt (FCoCoFamily p0 p1) = FCoCoFamily (unsubstFreshTys x c s a2 lt p0) (unsubstFreshTys x c s a3 lt p1)
unsubstFreshCo x c s (CoFamilyCong _ a1) lt (FCoCoFamilyCong p0) = FCoCoFamilyCong (unsubstFreshCos x c s a1 lt p0)
unsubstFreshCo x c s (CoApp a0 a1) lt (FCoCoApp p0 p1) = FCoCoApp (unsubstFreshCo x c s a0 lt p0) (unsubstFreshCo x c s a1 lt p1)
unsubstFreshCo x c s (CoAppL a0) lt (FCoCoAppL p0) = FCoCoAppL (unsubstFreshCo x c s a0 lt p0)
unsubstFreshCo x c s (CoAppR a0) lt (FCoCoAppR p0) = FCoCoAppR (unsubstFreshCo x c s a0 lt p0)
unsubstFreshCo x c s (CoPro _ _ a2 a3) lt (FCoCoPro p0 p1) = FCoCoPro (unsubstFreshTys x c s a2 lt p0) (unsubstFreshCos x c s a3 lt p1)
unsubstFreshCo x c s (CoStep a0 a1) lt (FCoCoStep p0 p1) = FCoCoStep (unsubstFreshE x c s a0 lt p0) (unsubstFreshE x c s a1 lt p1)
unsubstFreshCo x c s (CoNth _ a1) lt (FCoCoNth p0) = FCoCoNth (unsubstFreshCo x c s a1 lt p0)
unsubstFreshCo x c s (CoField _ _ a2 a3 a4 a5) lt (FCoCoField p0 p1 p2 p3) = FCoCoField (unsubstFreshTys x c s a2 lt p0) (unsubstFreshRArgs x c s a3 lt p1) (unsubstFreshEs x c s a4 lt p2) (unsubstFreshCo x c s a5 lt p3)
unsubstFreshCo x c s (CoCall a0 a1) lt (FCoCoCall p0 p1) = FCoCoCall (unsubstFreshE x c s a0 lt p0) (unsubstFreshCos x c s a1 lt p1)
unsubstFreshCo x c s (CoCase a0 a1 a2) lt (FCoCoCase p0 p1 p2) = FCoCoCase (unsubstFreshCo x c s a0 lt p0) (unsubstFreshCo x c s a1 lt p1) (unsubstFreshCos x c s a2 lt p2)
unsubstFreshCo x c s (CoCaseR a0 a1 a2 a3 a4 a5) lt (FCoCoCaseR p0 p1 p2 p3 p4 p5) = FCoCoCaseR (unsubstFreshCo x c s a0 lt p0) (unsubstFreshCo x c s a1 lt p1) (unsubstFreshCo x c s a2 lt p2) (unsubstFreshCo x c s a3 lt p3) (unsubstFreshCo x c s a4 lt p4) (unsubstFreshCos x c s a5 lt p5)
unsubstFreshCo x c s (CoFieldR _ _ a2 a3 a4 a5) lt (FCoCoFieldR p0 p1 p2 p3) = FCoCoFieldR (unsubstFreshTys x c s a2 lt p0) (unsubstFreshRArgs x c s a3 lt p1) (unsubstFreshEs x c s a4 lt p2) (unsubstFreshRCo x c s a5 lt p3)
unsubstFreshCo x c s (CoCoArrL a0) lt (FCoCoCoArrL p0) = FCoCoCoArrL (unsubstFreshRCo x c s a0 lt p0)
unsubstFreshCo x c s (CoCoArrR a0) lt (FCoCoCoArrR p0) = FCoCoCoArrR (unsubstFreshRCo x c s a0 lt p0)
unsubstFreshCo x c s (CoAllDom a0) lt (FCoCoAllDom p0) = FCoCoAllDom (unsubstFreshRCo x c s a0 lt p0)
unsubstFreshCo x c s (CoArr a0 a1 a2) lt (FCoCoArr p0 p1 p2) = FCoCoArr (unsubstFreshTy x c s a0 lt p0) (unsubstFreshCo x c s a1 lt p1) (unsubstFreshCo x c s a2 lt p2)
unsubstFreshCo x c s (CoAllIndexDom a0 a1 a2 a3) lt (FCoCoAllIndexDom p0 p1 p2 p3) = FCoCoAllIndexDom (unsubstFreshTy x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1) (unsubstFreshCo x c s a2 lt p2) (unsubstFreshTy x c s a3 lt p3)
unsubstFreshCo x c s (CoAllFunFlag a0 a1 a2 a3 a4) lt (FCoCoAllFunFlag p0 p1 p2 p3 p4) = FCoCoAllFunFlag (unsubstFreshTy x c s a0 lt p0) (unsubstFreshCo x c s a1 lt p1) (unsubstFreshK x c s a2 lt p2) (unsubstFreshK (Succ x) (Succ c) (shiftRepl Zero s) a3 (LESucc lt) p3) (unsubstFreshTy x c s a4 lt p4)
unsubstFreshCo x c s (CoAllFunBody a0 a1 a2 a3 a4) lt (FCoCoAllFunBody p0 p1 p2 p3 p4) = FCoCoAllFunBody (unsubstFreshTy x c s a0 lt p0) (unsubstFreshCo x c s a1 lt p1) (unsubstFreshK x c s a2 lt p2) (unsubstFreshK (Succ x) (Succ c) (shiftRepl Zero s) a3 (LESucc lt) p3) (unsubstFreshTy (Succ x) (Succ c) (shiftRepl Zero s) a4 (LESucc lt) p4)
unsubstFreshCo x c s (CoAll a0 a1 a2) lt (FCoCoAll p0 p1 p2) = FCoCoAll (unsubstFreshTy x c s a0 lt p0) (unsubstFreshK x c s a1 lt p1) (unsubstFreshCo (Succ x) (Succ c) (shiftRepl Zero s) a2 (LESucc lt) p2)
unsubstFreshCo x c s (CoExists _ a1) lt (FCoCoExists p0) = FCoCoExists (unsubstFreshCo x c s a1 lt p0)
unsubstFreshCo x c s (CoPi _ _ a2 a3) lt (FCoCoPi p0 p1) = FCoCoPi (unsubstFreshTy x c s a2 lt p0) (unsubstFreshCo (Succ x) (Succ c) (shiftRepl Zero s) a3 (LESucc lt) p1)
unsubstFreshCo x c s (CoPiD _ _ a2 a3) lt (FCoCoPiD p0 p1) = FCoCoPiD (unsubstFreshCo x c s a2 lt p0) (unsubstFreshCo (Succ x) (Succ c) (shiftRepl Zero s) a3 (LESucc lt) p1)
unsubstFreshCo x c s (CoPiDom a0) lt (FCoCoPiDom p0) = FCoCoPiDom (unsubstFreshCo x c s a0 lt p0)
unsubstFreshCo x c s (CoDom a0) lt (FCoCoDom p0) = FCoCoDom (unsubstFreshCo x c s a0 lt p0)
unsubstFreshCo x c s (CoCod a0) lt (FCoCoCod p0) = FCoCoCod (unsubstFreshCo x c s a0 lt p0)
unsubstFreshCo x c s (CoInst a0 a1) lt (FCoCoInst p0 p1) = FCoCoInst (unsubstFreshCo x c s a0 lt p0) (unsubstFreshCo x c s a1 lt p1)
unsubstFreshCo x c s (CoInstR a0 a1) lt (FCoCoInstR p0 p1) = FCoCoInstR (unsubstFreshCo x c s a0 lt p0) (unsubstFreshCo x c s a1 lt p1)
unsubstFreshCo x c s (CoCoInst a0 a1 a2) lt (FCoCoCoInst p0 p1 p2) = FCoCoCoInst (unsubstFreshCo x c s a0 lt p0) (unsubstFreshCo x c s a1 lt p1) (unsubstFreshCo x c s a2 lt p2)
unsubstFreshCo x c s (CoGRefl a0 a1) lt (FCoCoGRefl p0 p1) = FCoCoGRefl (unsubstFreshTy x c s a0 lt p0) (unsubstFreshCo x c s a1 lt p1)
unsubstFreshCo x c s (CoGReflFun a0 a1) lt (FCoCoGReflFun p0 p1) = FCoCoGReflFun (unsubstFreshTy x c s a0 lt p0) (unsubstFreshRCo x c s a1 lt p1)

-- | Reflect freshness below a substitution cutoff in List Co.
unsubstFreshCos :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: List Co) -> LTNat x c -> FreshCos x (substCos c s t) -> FreshCos x t
unsubstFreshCos _ _ _ [] _ CosNil = CosNil
unsubstFreshCos x c s (a : as) lt (CosCons p0 p1) = CosCons (unsubstFreshCo x c s a lt p0) (unsubstFreshCos x c s as lt p1)

-- | Reflect freshness below a substitution cutoff in RCo.
unsubstFreshRCo :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: RCo) -> LTNat x c -> FreshRCo x (substRCo c s t) -> FreshRCo x t
unsubstFreshRCo x _ _ (RCoVar y) lt fresh = case Ord.tri x y of
    Ord.TriLt p -> FRCoVar (NeqLt p)
    Ord.TriGt _ eq le -> FRCoVar (NeqGt (Ord.triGtToLt eq le))
    Ord.TriEq Refl -> case thickLtE lt of Refl -> case fresh of FRCoVar n -> neqIrrefl n
unsubstFreshRCo x c s (RCoRefl a0) lt (FRCoRCoRefl p0) = FRCoRCoRefl (unsubstFreshTy x c s a0 lt p0)
unsubstFreshRCo x c s (RCoReplay a0 a1 a2 a3) lt (FRCoRCoReplay p0 p1 p2 p3) = FRCoRCoReplay (unsubstFreshTy x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1) (unsubstFreshE x c s a2 lt p2) (unsubstFreshE x c s a3 lt p3)
unsubstFreshRCo x c s (RCoPackPush a0 a1 a2 a3) lt (FRCoRCoPackPush p0 p1 p2 p3) = FRCoRCoPackPush (unsubstFreshTy x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1) (unsubstFreshE x c s a2 lt p2) (unsubstFreshRCo x c s a3 lt p3)
unsubstFreshRCo x c s (RCoSym a0) lt (FRCoRCoSym p0) = FRCoRCoSym (unsubstFreshRCo x c s a0 lt p0)
unsubstFreshRCo x c s (RCoTrans a0 a1) lt (FRCoRCoTrans p0 p1) = FRCoRCoTrans (unsubstFreshRCo x c s a0 lt p0) (unsubstFreshRCo x c s a1 lt p1)
unsubstFreshRCo x c s (RCoSub a0) lt (FRCoRCoSub p0) = FRCoRCoSub (unsubstFreshCo x c s a0 lt p0)
unsubstFreshRCo x c s (RCoNew _ a1) lt (FRCoRCoNew p0) = FRCoRCoNew (unsubstFreshTys x c s a1 lt p0)
unsubstFreshRCo x c s (RCoArr a0 a1 a2) lt (FRCoRCoArr p0 p1 p2) = FRCoRCoArr (unsubstFreshTy x c s a0 lt p0) (unsubstFreshRCo x c s a1 lt p1) (unsubstFreshRCo x c s a2 lt p2)
unsubstFreshRCo x c s (RCoAll a0 a1 a2) lt (FRCoRCoAll p0 p1 p2) = FRCoRCoAll (unsubstFreshTy x c s a0 lt p0) (unsubstFreshK x c s a1 lt p1) (unsubstFreshRCo (Succ x) (Succ c) (shiftRepl Zero s) a2 (LESucc lt) p2)
unsubstFreshRCo x c s (RCoExists _ a1) lt (FRCoRCoExists p0) = FRCoRCoExists (unsubstFreshRCo x c s a1 lt p0)
unsubstFreshRCo x c s (RCoPi _ _ a2 a3) lt (FRCoRCoPi p0 p1) = FRCoRCoPi (unsubstFreshTy x c s a2 lt p0) (unsubstFreshRCo (Succ x) (Succ c) (shiftRepl Zero s) a3 (LESucc lt) p1)
unsubstFreshRCo x c s (RCoPiD _ _ a2 a3) lt (FRCoRCoPiD p0 p1) = FRCoRCoPiD (unsubstFreshCo x c s a2 lt p0) (unsubstFreshRCo (Succ x) (Succ c) (shiftRepl Zero s) a3 (LESucc lt) p1)
unsubstFreshRCo x c s (RCoCon _ a1) lt (FRCoRCoCon p0) = FRCoRCoCon (unsubstFreshRArgs x c s a1 lt p0)
unsubstFreshRCo x c s (RCoApp a0 a1) lt (FRCoRCoApp p0 p1) = FRCoRCoApp (unsubstFreshRCo x c s a0 lt p0) (unsubstFreshCo x c s a1 lt p1)
unsubstFreshRCo x c s (RCoDom a0) lt (FRCoRCoDom p0) = FRCoRCoDom (unsubstFreshRCo x c s a0 lt p0)
unsubstFreshRCo x c s (RCoCod a0) lt (FRCoRCoCod p0) = FRCoRCoCod (unsubstFreshRCo x c s a0 lt p0)
unsubstFreshRCo x c s (RCoInst a0 a1) lt (FRCoRCoInst p0 p1) = FRCoRCoInst (unsubstFreshRCo x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1)
unsubstFreshRCo x c s (RCoInstK a0 a1) lt (FRCoRCoInstK p0 p1) = FRCoRCoInstK (unsubstFreshRCo x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1)
unsubstFreshRCo x c s (RCoInstArr a0 a1) lt (FRCoRCoInstArr p0 p1) = FRCoRCoInstArr (unsubstFreshRCo x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1)
unsubstFreshRCo x c s (RCoFunDom a0) lt (FRCoRCoFunDom p0) = FRCoRCoFunDom (unsubstFreshRCo x c s a0 lt p0)
unsubstFreshRCo x c s (RCoFunInst a0 a1) lt (FRCoRCoFunInst p0 p1) = FRCoRCoFunInst (unsubstFreshRCo x c s a0 lt p0) (unsubstFreshE x c s a1 lt p1)
unsubstFreshRCo x c s (RCoPiDom a0) lt (FRCoRCoPiDom p0) = FRCoRCoPiDom (unsubstFreshRCo x c s a0 lt p0)
unsubstFreshRCo x c s (RCoInstR a0 a1) lt (FRCoRCoInstR p0 p1) = FRCoRCoInstR (unsubstFreshRCo x c s a0 lt p0) (unsubstFreshE x c s a1 lt p1)
unsubstFreshRCo x c s (RCoCoInst a0 a1) lt (FRCoRCoCoInst p0 p1) = FRCoRCoCoInst (unsubstFreshRCo x c s a0 lt p0) (unsubstFreshCo x c s a1 lt p1)
unsubstFreshRCo x c s (RCoRCoArrL a0) lt (FRCoRCoRCoArrL p0) = FRCoRCoRCoArrL (unsubstFreshRCo x c s a0 lt p0)
unsubstFreshRCo x c s (RCoRCoArrR a0) lt (FRCoRCoRCoArrR p0) = FRCoRCoRCoArrR (unsubstFreshRCo x c s a0 lt p0)
unsubstFreshRCo x c s (RCoRCoInst a0 a1) lt (FRCoRCoRCoInst p0 p1) = FRCoRCoRCoInst (unsubstFreshRCo x c s a0 lt p0) (unsubstFreshRCo x c s a1 lt p1)
unsubstFreshRCo x c s (RCoField _ _ a2 a3 a4 a5) lt (FRCoRCoField p0 p1 p2 p3) = FRCoRCoField (unsubstFreshTys x c s a2 lt p0) (unsubstFreshRArgs x c s a3 lt p1) (unsubstFreshEs x c s a4 lt p2) (unsubstFreshRCo x c s a5 lt p3)

-- | Reflect freshness below a substitution cutoff in RArg.
unsubstFreshRArg :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: RArg) -> LTNat x c -> FreshRArg x (substRArg c s t) -> FreshRArg x t
unsubstFreshRArg x c s (RANom a0) lt (FRArgRANom p0) = FRArgRANom (unsubstFreshCo x c s a0 lt p0)
unsubstFreshRArg x c s (RARep a0) lt (FRArgRARep p0) = FRArgRARep (unsubstFreshRCo x c s a0 lt p0)
unsubstFreshRArg x c s (RAPhant a0 a1) lt (FRArgRAPhant p0 p1) = FRArgRAPhant (unsubstFreshTy x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1)

-- | Reflect freshness below a substitution cutoff in List RArg.
unsubstFreshRArgs :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: List RArg) -> LTNat x c -> FreshRArgs x (substRArgs c s t) -> FreshRArgs x t
unsubstFreshRArgs _ _ _ [] _ RArgsNil = RArgsNil
unsubstFreshRArgs x c s (a : as) lt (RArgsCons p0 p1) = RArgsCons (unsubstFreshRArg x c s a lt p0) (unsubstFreshRArgs x c s as lt p1)

-- | Reflect freshness below a substitution cutoff in Expr.
unsubstFreshE :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: Expr) -> LTNat x c -> FreshE x (substE c s t) -> FreshE x t
unsubstFreshE x _ _ (EVar y) lt fresh = case Ord.tri x y of
    Ord.TriLt p -> FEVar (NeqLt p)
    Ord.TriGt _ eq le -> FEVar (NeqGt (Ord.triGtToLt eq le))
    Ord.TriEq Refl -> case thickLtE lt of Refl -> case fresh of FEVar n -> neqIrrefl n
unsubstFreshE _ _ _ (EMatch _) _ FEEMatch = FEEMatch
unsubstFreshE x c s (ELam a0 a1) lt (FEELam p0 p1) = FEELam (unsubstFreshTy x c s a0 lt p0) (unsubstFreshE (Succ x) (Succ c) (shiftRepl Zero s) a1 (LESucc lt) p1)
unsubstFreshE x c s (ELamR _ a1 a2) lt (FEELamR p0 p1) = FEELamR (unsubstFreshTy x c s a1 lt p0) (unsubstFreshE (Succ x) (Succ c) (shiftRepl Zero s) a2 (LESucc lt) p1)
unsubstFreshE x c s (EApp a0 a1) lt (FEEApp p0 p1) = FEEApp (unsubstFreshE x c s a0 lt p0) (unsubstFreshE x c s a1 lt p1)
unsubstFreshE x c s (ETLam a0 a1) lt (FEETLam p0 p1) = FEETLam (unsubstFreshK x c s a0 lt p0) (unsubstFreshE (Succ x) (Succ c) (shiftRepl Zero s) a1 (LESucc lt) p1)
unsubstFreshE x c s (ETApp a0 a1) lt (FEETApp p0 p1) = FEETApp (unsubstFreshE x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1)
unsubstFreshE x c s (ECoLam a0 a1 a2) lt (FEECoLam p0 p1 p2) = FEECoLam (unsubstFreshTy x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1) (unsubstFreshE (Succ x) (Succ c) (shiftRepl Zero s) a2 (LESucc lt) p2)
unsubstFreshE x c s (ECoLamR a0 a1 a2) lt (FEECoLamR p0 p1 p2) = FEECoLamR (unsubstFreshTy x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1) (unsubstFreshE (Succ x) (Succ c) (shiftRepl Zero s) a2 (LESucc lt) p2)
unsubstFreshE x c s (EPack a0 a1 a2) lt (FEEPack p0 p1 p2) = FEEPack (unsubstFreshTy x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1) (unsubstFreshE x c s a2 lt p2)
unsubstFreshE x c s (EUnpack a0 a1 a2 a3) lt (FEEUnpack p0 p1 p2 p3) = FEEUnpack (unsubstFreshTy x c s a0 lt p0) (unsubstFreshE x c s a1 lt p1) (unsubstFreshTy x c s a2 lt p2) (unsubstFreshE (Succ (Succ x)) (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) a3 (LESucc (LESucc lt)) p3)
unsubstFreshE x c s (EObservedCase a0 a1 a2 a3 a4) lt (FEEObservedCase p0 p1 p2 p3 p4) = FEEObservedCase (unsubstFreshTy x c s a0 lt p0) (unsubstFreshE x c s a1 lt p1) (unsubstFreshE x c s a2 lt p2) (unsubstFreshTy x c s a3 lt p3) (unsubstFreshEs (Succ (Succ x)) (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) a4 (LESucc (LESucc lt)) p4)
unsubstFreshE x c s (EObservedField a0 a1 a2) lt (FEEObservedField p0 p1 p2) = FEEObservedField (unsubstFreshTy x c s a0 lt p0) (unsubstFreshE x c s a1 lt p1) (unsubstFreshE x c s a2 lt p2)
unsubstFreshE x c s (EPrivateField a0 a1 a2) lt (FEEPrivateField p0 p1 p2) = FEEPrivateField (unsubstFreshTy x c s a0 lt p0) (unsubstFreshE x c s a1 lt p1) (unsubstFreshE x c s a2 lt p2)
unsubstFreshE x c s (EUnpackNested a0 a1 a2 a3) lt (FEEUnpackNested p0 p1 p2 p3) = FEEUnpackNested (unsubstFreshTy x c s a0 lt p0) (unsubstFreshE x c s a1 lt p1) (unsubstFreshTy x c s a2 lt p2) (unsubstFreshEs (Succ (Succ x)) (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) a3 (LESucc (LESucc lt)) p3)
unsubstFreshE x c s (EUnpackCase a0 a1 a2 a3) lt (FEEUnpackCase p0 p1 p2 p3) = FEEUnpackCase (unsubstFreshTy x c s a0 lt p0) (unsubstFreshE x c s a1 lt p1) (unsubstFreshTy x c s a2 lt p2) (unsubstFreshEs (Succ x) (Succ c) (shiftRepl Zero s) a3 (LESucc lt) p3)
unsubstFreshE x c s (EUnpackPack a0 a1 a2 a3) lt (FEEUnpackPack p0 p1 p2 p3) = FEEUnpackPack (unsubstFreshTy x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1) (unsubstFreshE x c s a2 lt p2) (unsubstFreshE (Succ (Succ x)) (Succ (Succ c)) (shiftRepl Zero (shiftRepl Zero s)) a3 (LESucc (LESucc lt)) p3)
unsubstFreshE x c s (ECoApp a0 a1) lt (FEECoApp p0 p1) = FEECoApp (unsubstFreshE x c s a0 lt p0) (unsubstFreshCo x c s a1 lt p1)
unsubstFreshE x c s (ECoAppR a0 a1) lt (FEECoAppR p0 p1) = FEECoAppR (unsubstFreshE x c s a0 lt p0) (unsubstFreshRCo x c s a1 lt p1)
unsubstFreshE x c s (ECast a0 a1) lt (FEECast p0 p1) = FEECast (unsubstFreshE x c s a0 lt p0) (unsubstFreshCo x c s a1 lt p1)
unsubstFreshE x c s (ECastR a0 a1) lt (FEECastR p0 p1) = FEECastR (unsubstFreshE x c s a0 lt p0) (unsubstFreshRCo x c s a1 lt p1)
unsubstFreshE x c s (ECon _ _ a2 _ a4 a5 a6) lt (FEECon p0 p1 p2 p3) = FEECon (unsubstFreshTys x c s a2 lt p0) (unsubstFreshTys x c s a4 lt p1) (unsubstFreshRArgs x c s a5 lt p2) (unsubstFreshEs x c s a6 lt p3)
unsubstFreshE x c s (ECaseLit a0 a1 _ a3 a4) lt (FEECaseLit p0 p1 p2 p3) = FEECaseLit (unsubstFreshE x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1) (unsubstFreshEs (Succ x) (Succ c) (shiftRepl Zero s) a3 (LESucc lt) p2) (unsubstFreshE (Succ x) (Succ c) (shiftRepl Zero s) a4 (LESucc lt) p3)
unsubstFreshE x c s (ECase a0 a1 a2) lt (FEECase p0 p1 p2) = FEECase (unsubstFreshE x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1) (unsubstFreshEs x c s a2 lt p2)
unsubstFreshE x c s (ECaseMatch a0 a1 a2 a3) lt (FEECaseMatch p0 p1 p2 p3) = FEECaseMatch (unsubstFreshE x c s a0 lt p0) (unsubstFreshTy x c s a1 lt p1) (unsubstFreshE x c s a2 lt p2) (unsubstFreshE x c s a3 lt p3)
unsubstFreshE x c s (ECaseR a0 a1 a2 a3 a4) lt (FEECaseR p0 p1 p2 p3 p4) = FEECaseR (unsubstFreshTy x c s a0 lt p0) (unsubstFreshE x c s a1 lt p1) (unsubstFreshCo x c s a2 lt p2) (unsubstFreshTy x c s a3 lt p3) (unsubstFreshEs x c s a4 lt p4)
unsubstFreshE x c s (ELet a0 a1 a2) lt (FEELet p0 p1 p2) = FEELet (unsubstFreshTy x c s a0 lt p0) (unsubstFreshE x c s a1 lt p1) (unsubstFreshE (Succ x) (Succ c) (shiftRepl Zero s) a2 (LESucc lt) p2)
unsubstFreshE x c s (EFix a0 a1) lt (FEEFix p0 p1) = FEEFix (unsubstFreshTy x c s a0 lt p0) (unsubstFreshE (Succ x) (Succ c) (shiftRepl Zero s) a1 (LESucc lt) p1)
unsubstFreshE _ _ _ (ELit _) _ FEELit = FEELit
unsubstFreshE x c s (ETy a0) lt (FEETy p0) = FEETy (unsubstFreshTy x c s a0 lt p0)
unsubstFreshE x c s (EAbsurd a0 a1) lt (FEEAbsurd p0 p1) = FEEAbsurd (unsubstFreshTy x c s a0 lt p0) (unsubstFreshCo x c s a1 lt p1)

-- | Reflect freshness below a substitution cutoff in List Expr.
unsubstFreshEs :: foreach (x :: Nat) (c :: Nat) (s :: Repl) (t :: List Expr) -> LTNat x c -> FreshEs x (substEs c s t) -> FreshEs x t
unsubstFreshEs _ _ _ [] _ EsNil = EsNil
unsubstFreshEs x c s (a : as) lt (EsCons p0 p1) = EsCons (unsubstFreshE x c s a lt p0) (unsubstFreshEs x c s as lt p1)
