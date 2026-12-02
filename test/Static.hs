{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}

{- | Compile-time tests: typing derivations that GHC checks while it
compiles this module. Each derivation needs the type operations of
"DHCore.Type" to reduce in types.
-}
module Static (
    derivId (..),
    derivSelfApp (..),
    derivConst (..),
    traceSelfApp (..),
    BoolSig,
    derivNotTrue (..),
    stepCaseTrue (..),
) where

import DHCore.Eval (Star (..), Step (..), StepsTo)
import DHCore.Expr (Expr (..))
import DHCore.Type (Ty (..))
import DHCore.Typing

{- | @/\a. \(x :: a). x@ has type @forall a. a -> a@. The rule for type
abstraction needs @shiftTys 0 []@ to reduce to @[]@.
-}
derivId ::
    HasType sig 0 [] (ETLam (ELam (TVar 0) (EVar 0))) (TAll (TArr (TVar 0) (TVar 0)))
derivId = TyTLam (TyLam (WfVar ltZeroSucc) (TyVar LHere))

{- | @id \@(forall a. a -> a) id@. The rule for type application needs
'DHCore.Type.instTy' to reduce on a concrete type.
-}
derivSelfApp ::
    HasType
        sig
        0
        []
        (EApp (ETApp (ETLam (ELam (TVar 0) (EVar 0))) (TAll (TArr (TVar 0) (TVar 0)))) (ETLam (ELam (TVar 0) (EVar 0))))
        (TAll (TArr (TVar 0) (TVar 0)))
derivSelfApp = TyApp (TyTApp (WfAll (WfArr (WfVar ltZeroSucc) (WfVar ltZeroSucc))) derivId) derivId

{- | @/\a b. \(x :: a) (y :: b). x@, in a context with one term variable.
The rule for type abstraction shifts the context type twice.
-}
derivConst ::
    HasType
        sig
        0
        [TAll (TVar 0)]
        (ETLam (ETLam (ELam (TVar 1) (ELam (TVar 0) (EVar 1)))))
        (TAll (TAll (TArr (TVar 1) (TArr (TVar 0) (TVar 1)))))
derivConst =
    TyTLam (TyTLam (TyLam (WfVar (LESucc ltZeroSucc)) (TyLam (WfVar ltZeroSucc) (TyVar (LThere LHere)))))

{- | @id \@(forall a. a -> a) id@ reduces to @id@ in two steps: a type beta
step under the application, then a beta step. Each step needs
'DHCore.Subst.substTE' or 'DHCore.Subst.substE' to reduce on a concrete
expression.
-}
traceSelfApp ::
    StepsTo
        (EApp (ETApp (ETLam (ELam (TVar 0) (EVar 0))) (TAll (TArr (TVar 0) (TVar 0)))) (ETLam (ELam (TVar 0) (EVar 0))))
        (ETLam (ELam (TVar 0) (EVar 0)))
traceSelfApp = StarStep (SAppL STBeta) (StarStep SBeta StarRefl)

-- | A signature with one datatype: @data Bool = False | True@.
type BoolSig = [MkDecl 0 [[], []]]

{- | @(\(b :: Bool). case b of { False -> True; True -> False }) True@ has type
@Bool@. The rule for case needs 'DHCore.Typing.arrows' and
'DHCore.Type.substParamsList' to reduce.
-}
derivNotTrue ::
    HasType
        BoolSig
        0
        []
        (EApp (ELam (TCon 0 []) (ECase (EVar 0) (TCon 0 []) [ECon 0 1 [] [], ECon 0 0 [] []])) (ECon 0 1 [] []))
        (TCon 0 [])
derivNotTrue =
    TyApp
        ( TyLam
            bool
            ( TyCase
                (TyVar LHere)
                LHere
                WfNil
                bool
                (AltsCons true (AltsCons false AltsNil))
            )
        )
        true
  where
    bool = WfCon LHere WfNil
    false = TyCon LHere LHere WfNil ArgsNil
    true = TyCon LHere (LThere LHere) WfNil ArgsNil

{- | A case of @True@ takes the second alternative. The rule needs
'DHCore.Subst.applyArgs' to reduce.
-}
stepCaseTrue ::
    Step
        (ECase (ECon 0 1 [] []) (TCon 0 []) [ECon 0 1 [] [], ECon 0 0 [] []])
        (ECon 0 0 [] [])
stepCaseTrue = SCase (LThere LHere)
