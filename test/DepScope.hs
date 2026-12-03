{-# LANGUAGE DependentTypes #-}

-- | Raw syntax at declaration and local binder boundaries.
module DepScope (scopeTests) where

import DHCore.Dep.Check (CheckRoles (NoRoles), checkRCoClosed, coSynth, rcoSynth)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Reduce as I
import DHCore.Dep.Scoped (checkScopedTy, scopedTySize)
import DHCore.Dep.Sig (Is (..))
import qualified DHCore.Dep.Syntax as R
import DHCore.Dep.Typing (Entry (..))
import Data.Maybe (isJust, isNothing)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- | Each accepted expression must project back to precisely its input.
roundTrip :: Nat -> Nat -> R.Expr -> Bool
roundTrip d n e = case I.elaborateE d n e of
    Just (I.ImageE (Is tree) Refl) -> I.forgetE tree == e
    Nothing -> False

-- | Reduce a binder through finite substitution and inspect its raw projection.
reducesTo :: R.Expr -> R.Expr -> Bool
reducesTo source expected = case I.elaborateE Zero Zero source of
    Just (I.ImageE (Is e) Refl) -> case I.reduceBinder e of
        Just (I.Reduced target _) -> I.forgetE target == expected
        Nothing -> False
    Nothing -> False

-- | Scope tests for local binders and declaration parameters.
scopeTests :: [(String, Bool)]
scopeTests =
    [
        ( "last finite type position"
        , case checkScopedTy Zero (Succ (Succ Zero)) (R.TVar (Succ Zero)) of
            Just tree -> scopedTySize tree > 0
            Nothing -> False
        )
    , ("reject a free index in closed reflexive role evidence", isNothing (checkRCoClosed [] (R.RCoRefl (R.TVar Zero))))
    , ("finite application steps its function", reducesTo (R.EApp lazyFlag flag) (R.EApp flag flag))
    , ("finite package steps its payload", reducesTo (R.EPack R.TMatchability R.TMatchability lazyFlag) (R.EPack R.TMatchability R.TMatchability flag))
    , ("finite case steps its scrutinee", reducesTo (R.ECaseMatch lazyFlag R.TMatchability flag other) (R.ECaseMatch flag R.TMatchability flag other))
    , ("finite retained case extends its scrutinee evidence", reducesTo (R.ECaseR R.TMatchability lazyFlag refl R.TMatchability []) (R.ECaseR R.TMatchability flag (R.CoTrans refl (R.CoStep lazyFlag flag)) R.TMatchability []))
    , ("finite case selects a cast flag", reducesTo (R.ECaseMatch (R.ECastR other (R.RCoRefl R.TMatchability)) R.TMatchability flag other) other)
    , ("finite nominal evidence beta reaches its body", reducesTo (R.ECoApp (R.ECoLam R.TMatchability R.TMatchability flag) (R.CoRefl R.TMatchability)) flag)
    , ("finite representational evidence beta reaches its body", reducesTo (R.ECoAppR (R.ECoLamR R.TMatchability R.TMatchability flag) (R.RCoRefl R.TMatchability)) flag)
    , ("nominal reflexivity checks the scope of its entire operand", isNothing (coSynth [] NoRoles [] (R.CoRefl rawType)))
    , ("representational reflexivity checks the scope of its entire operand", isNothing (rcoSynth [] NoRoles [] (R.RCoRefl rawType)))
    , ("nominal coercion refers to the last local assumption", isJust (coSynth [] NoRoles [ETerm R.TMatchability, ECoer R.TMatchability R.TMatchability] (R.CoVar (Succ Zero))))
    , ("representational coercion rejects a nominal assumption at a valid position", isNothing (rcoSynth [] NoRoles [ECoer R.TMatchability R.TMatchability] (R.RCoVar Zero)))
    , ("reject type position at its bound", isNothing (checkScopedTy Zero (Succ Zero) (R.TVar (Succ Zero))))
    , ("reject declaration coercion inside reflexivity", isNothing (I.elaborateCo Zero (Succ Zero) (R.CoRefl rawType)))
    , ("allow local coercion under a declaration binder", roundTrip Zero (Succ Zero) (R.ETLam R.KType rawApp))
    , ("reject coercion referring past a local binder", isNothing (I.elaborateE Zero (Succ Zero) (R.ETLam R.KType (R.ECoApp (R.EVar Zero) (R.CoVar (Succ Zero))))))
    , ("representational assumption under its binder", roundTrip Zero (Succ Zero) (R.ECoLamR R.TMatchability R.TMatchability (R.ECoAppR (R.EVar (Succ Zero)) (R.RCoVar Zero))))
    , ("representational assumption cannot refer to a declaration parameter", isNothing (I.elaborateRCo Zero (Succ Zero) (R.RCoVar Zero)))
    , ("representational index at the coercion bound", isNothing (I.elaborateRCo (Succ Zero) (Succ (Succ Zero)) (R.RCoVar (Succ Zero))))
    , ("two binders in an unpack body", roundTrip Zero Zero (R.EUnpackPack R.TMatchability R.TMatchability flag (R.EVar (Succ Zero))))
    , ("unpack metadata remains in the outer scope", isNothing (I.elaborateE Zero Zero (R.EUnpackPack (R.TVar Zero) R.TMatchability flag (R.EVar (Succ Zero)))))
    , ("literal branches bind the observed scrutinee", roundTrip Zero Zero (R.ECaseLit flag R.TMatchability [] [R.EVar Zero] (R.EVar Zero)))
    , ("literal result annotation remains in the outer scope", isNothing (I.elaborateE Zero Zero (R.ECaseLit flag (R.TVar Zero) [] [] (R.EVar Zero))))
    ]
  where
    refl = R.CoRefl R.TMatchability
    other = R.EMatch R.Unmatchable
    lazyFlag = R.ELet R.TMatchability flag (R.EVar Zero)
    flag = R.EMatch R.Matchable
    rawApp = R.ECoApp (R.EVar Zero) (R.CoVar Zero)
    rawType = R.TTm rawApp
