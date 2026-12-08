{-# LANGUAGE DependentTypes #-}

-- | Kernel tests for checked module environments ("DHCore.Dep.Env").
module DepEnv (envTests) where

import DHCore.Dep.Check (InferredIn (..), checkedRolesOf, synthInContext, wfSig)
import DHCore.Dep.Env (
    CheckedDefs (..),
    CheckedExt (..),
    ClosedTerm (..),
    EnvMode (..),
    TransparentExt (..),
    checkedDefsSize,
    checkedDefsWf,
    closeCheckedDefs,
    extendAssumedIn,
    extendCheckedIn,
    extendTransparentIn,
 )
import DHCore.Dep.Force (derivSize, wfSigSize)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as IC
import DHCore.Dep.LocalContext (WfCtx (..), WfEntry (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Is (..), Sig, Slot (..))
import DHCore.Dep.Syntax (Co (..), Expr (..), Kind (..), SlotTag (..), TermMode (..), Ty (..), tConApp)
import Data.Maybe (isNothing)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

n0, n1 :: Nat
n0 = Zero
n1 = Succ Zero

natTy :: Ty
natTy = TCon n0

tagTy :: Ty -> Ty
tagTy i = tConApp n1 [i]

zeroE :: Expr
zeroE = ECon n0 n0 [] [] [] [] []

succE :: Expr -> Expr
succE x = ECon n0 n1 [] [TagTm] [] [] [x]

proZ :: Ty
proZ = TPro n0 n0 [] []

mkTagE :: Ty -> Expr
mkTagE i = ECon n1 n0 [i] [] [] [] []

sigEnv :: Sig
sigEnv =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany natTy]]
    , MkDecl [KTy natTy] [MkCon []]
    ]

-- | Opaque 'DefChecked' definition checks and closes to a closed derivation.
testOpaqueClose :: Sig -> Ty -> Expr -> Expr -> Expr -> Bool
testOpaqueClose sig a e1 e2 expected = case wfSig sig of
    Just ws
        | wfSigSize ws > 0 ->
            let cr = checkedRolesOf sig ws
             in case (I.elaborateTy Zero Zero a, I.elaborateE Zero Zero e1) of
                    (Just (I.ImageTy (Is tNat) Refl), Just (I.ImageE (Is eOne) Refl)) ->
                        case extendCheckedIn sig cr IC.Empty EmptyCtx tNat eOne of
                            Just (CheckedExt wg1 rt1 de1) ->
                                let defs1 = DefChecked (Is (I.forgetTy tNat)) (Is (I.forgetE eOne)) rt1 de1 DefsEmpty
                                 in case I.elaborateE (Succ Zero) (Succ Zero) e2 of
                                        Just (I.ImageE (Is eTwo) Refl) ->
                                            case synthInContext sig cr (IC.Extend (IC.TermVar tNat) IC.Empty) wg1 eTwo of
                                                Just (InferredIn (Is aTwo) dTwo) ->
                                                    case closeCheckedDefs sig (IC.forgetContext (IC.Extend (IC.TermVar tNat) IC.Empty)) defs1 (I.forgetE eTwo) (I.forgetTy aTwo) dTwo of
                                                        ClosedTerm (Is closedE) (Is closedA) dClosed ->
                                                            checkedDefsSize defs1 > 0
                                                                && derivSize dClosed > 0
                                                                && closedE == expected
                                                                && closedA == a
                                                Nothing -> False
                                        Nothing -> False
                            Nothing -> False
                    _ -> False
    _ -> False

-- | Transparent 'DefTransparent' exposes @z ~ 'Z@ via @CoVar 0@ and closes cleanly.
testTransparentUnfoldClose :: Sig -> Ty -> Expr -> Expr -> Ty -> Ty -> Bool
testTransparentUnfoldClose sig a e0 useExpr expectedOpen expectedClosed = case wfSig sig of
    Just ws
        | wfSigSize ws > 0 ->
            let cr = checkedRolesOf sig ws
             in case (I.elaborateTy Zero Zero a, I.elaborateE Zero Zero e0) of
                    (Just (I.ImageTy (Is tNat) Refl), Just (I.ImageE (Is eZero) Refl)) ->
                        case extendTransparentIn sig cr IC.Empty EmptyCtx tNat eZero of
                            Just (TransparentExt (Is g2) Refl wg2 rt0 de0) ->
                                let defs2 = DefTransparent (Is (I.forgetTy tNat)) (Is (I.forgetE eZero)) rt0 de0 DefsEmpty
                                    wg2FromDefs = checkedDefsWf sig (IC.forgetContext g2) defs2
                                 in case I.elaborateE (Succ (Succ Zero)) (Succ (Succ Zero)) useExpr of
                                        Just (I.ImageE (Is eUse) Refl) ->
                                            case synthInContext sig cr g2 wg2 eUse of
                                                Just (InferredIn (Is aUse) dUse) ->
                                                    case (wg2FromDefs, closeCheckedDefs sig (IC.forgetContext g2) defs2 (I.forgetE eUse) (I.forgetTy aUse) dUse) of
                                                        (ExtendCtx _ _, ClosedTerm (Is _) (Is closedA) dClosed) ->
                                                            checkedDefsSize defs2 > 0
                                                                && I.forgetTy aUse == expectedOpen
                                                                && closedA == expectedClosed
                                                                && derivSize dClosed > 0
                                                Nothing -> False
                                        Nothing -> False
                            Nothing -> False
                    _ -> False
    _ -> False

-- | Assumed declaration extends the telescope cleanly; mismatched bodies are rejected.
testAssumedAndReject :: Sig -> Ty -> Expr -> Bool
testAssumedAndReject sig a badExpr = case wfSig sig of
    Just ws
        | wfSigSize ws > 0 ->
            let cr = checkedRolesOf sig ws
             in case (I.elaborateTy Zero Zero a, I.elaborateE Zero Zero badExpr) of
                    (Just (I.ImageTy (Is tNat) Refl), Just (I.ImageE (Is badBody) Refl)) ->
                        let rejectOpaque = isNothing (extendCheckedIn sig cr IC.Empty EmptyCtx tNat badBody)
                            rejectTrans = isNothing (extendTransparentIn sig cr IC.Empty EmptyCtx tNat badBody)
                            assumedOk = case extendAssumedIn sig cr IC.Empty EmptyCtx tNat of
                                Just rt ->
                                    let defs = DefAssumed (Is (I.forgetTy tNat)) rt DefsEmpty
                                     in checkedDefsSize defs > 0
                                Nothing -> False
                         in rejectOpaque && rejectTrans && assumedOk
                    _ -> False
    _ -> False

-- | Kernel tests for "DHCore.Dep.Env".
envTests :: [(String, Bool)]
envTests =
    [ ("CheckedDefs opaque binding checks and closes", testOpaqueClose sigEnv natTy (succE zeroE) (succE (EVar n0)) (succE (succE zeroE)))
    ,
        ( "CheckedDefs transparent binding unfolds via CoVar 0 and closes"
        , testTransparentUnfoldClose sigEnv natTy zeroE (ECast (mkTagE proZ) (CoCon n1 [CoSym (CoVar n0)])) (tagTy (TVar n1)) (tagTy proZ)
        )
    , ("CheckedDefs assumed extension succeeds and mismatched bodies fail", testAssumedAndReject sigEnv natTy (mkTagE proZ))
    ]
