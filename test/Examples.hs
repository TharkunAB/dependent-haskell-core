{-# LANGUAGE DependentTypes #-}

-- | Example kernel programs, shared by the static and the runtime tests.
module Examples (
    sigBase (..),
    tBool (..),
    tNat (..),
    tList (..),
    eFalse (..),
    eTrue (..),
    eNot (..),
    eZ (..),
    eS (..),
    eNat (..),
    ePlus (..),
    eNil (..),
    eCons (..),
    eMap (..),
    eMapNot (..),
    ePlusTwoTwo (..),
    eLetShadow (..),
    badConArity (..),
    badAltCount (..),
    badCaseFun (..),
    badUnknownCon (..),
    badFieldType (..),
    sigHole (..),
    eHole (..),
    tId (..),
    eId (..),
    eConst (..),
    tChurch (..),
    eZero (..),
    eSucc (..),
    eTwo (..),
    eSelfApp (..),
    eTwoApplied (..),
    eConstApplied (..),
    eUnderBinders (..),
    badApp (..),
    badVar (..),
    badScope (..),
    badTApp (..),
    badArg (..),
) where

import DHCore.Expr (Expr (..))
import DHCore.Type (Ty (..))
import DHCore.Typing (Decl (..), Sig)

{- | The datatypes of the examples:

> data Bool = False | True
> data Nat = Z | S Nat
> data List a = Nil | Cons a (List a)
-}
sigBase :: Sig
sigBase =
    [ MkDecl 0 [[], []]
    , MkDecl 0 [[], [TCon 1 []]]
    , MkDecl 1 [[], [TVar 0, TCon 2 [TVar 0]]]
    ]

tBool, tNat :: Ty
tBool = TCon 0 []
tNat = TCon 1 []

-- | @List t@
tList :: Ty -> Ty
tList t = TCon 2 [t]

eFalse, eTrue :: Expr
eFalse = ECon 0 0 [] []
eTrue = ECon 0 1 [] []

-- | @\(b :: Bool). case b of { False -> True; True -> False }@
eNot :: Expr
eNot = ELam tBool (ECase (EVar 0) tBool [eTrue, eFalse])

eZ :: Expr
eZ = ECon 1 0 [] []

-- | @S n@
eS :: Expr -> Expr
eS n = ECon 1 1 [] [n]

-- | A numeral.
eNat :: Int -> Expr
eNat 0 = eZ
eNat k = eS (eNat (k - 1))

{- | Addition by recursion on the first argument:

> fix (plus :: Nat -> Nat -> Nat). \m n. case m of
>   { Z -> n; S m' -> S (plus m' n) }
-}
ePlus :: Expr
ePlus =
    EFix
        (TArr tNat (TArr tNat tNat))
        ( ELam
            tNat
            ( ELam
                tNat
                ( ECase
                    (EVar 1)
                    tNat
                    [EVar 0, ELam tNat (eS (EApp (EApp (EVar 3) (EVar 0)) (EVar 1)))]
                )
            )
        )

-- | @plus 2 2@
ePlusTwoTwo :: Expr
ePlusTwoTwo = EApp (EApp ePlus (eNat 2)) (eNat 2)

-- | @Nil \@t@
eNil :: Ty -> Expr
eNil t = ECon 2 0 [t] []

-- | @Cons \@t x xs@
eCons :: Ty -> Expr -> Expr -> Expr
eCons t x xs = ECon 2 1 [t] [x, xs]

{- | Polymorphic map:

> /\a b. \(f :: a -> b). fix (m :: List a -> List b). \xs. case xs of
>   { Nil -> Nil \@b; Cons x xs' -> Cons \@b (f x) (m xs') }
-}
eMap :: Expr
eMap =
    ETLam
        ( ETLam
            ( ELam
                (TArr (TVar 1) (TVar 0))
                ( EFix
                    (TArr (tList (TVar 1)) (tList (TVar 0)))
                    ( ELam
                        (tList (TVar 1))
                        ( ECase
                            (EVar 0)
                            (tList (TVar 0))
                            [ eNil (TVar 0)
                            , ELam
                                (TVar 1)
                                ( ELam
                                    (tList (TVar 1))
                                    (eCons (TVar 0) (EApp (EVar 4) (EVar 1)) (EApp (EVar 3) (EVar 0)))
                                )
                            ]
                        )
                    )
                )
            )
        )

-- | @map \@Bool \@Bool not [True, False]@
eMapNot :: Expr
eMapNot =
    EApp
        (EApp (ETApp (ETApp eMap tBool) tBool) eNot)
        (eCons tBool eTrue (eCons tBool eFalse (eNil tBool)))

{- | @let x = True in let y = not x in x@: the variable @x@ under a second
binder. The value is @True@.
-}
eLetShadow :: Expr
eLetShadow = ELet tBool eTrue (ELet tBool (EApp eNot (EVar 0)) (EVar 1))

-- | Ill-typed: a constructor with too few arguments.
badConArity :: Expr
badConArity = ECon 1 1 [] []

{- | Ill-typed: a case with one alternative for a datatype with two
constructors.
-}
badAltCount :: Expr
badAltCount = ECase eTrue tBool [eTrue]

-- | Ill-typed: a case on a function.
badCaseFun :: Expr
badCaseFun = ECase eNot tBool [eTrue, eFalse]

-- | Ill-typed: a constructor that the datatype does not have.
badUnknownCon :: Expr
badUnknownCon = ECon 0 2 [] []

{- | An ill-formed signature: 'sigBase' and a datatype with no parameters
whose field type is the free type variable 0. See Note [Well-formed
signatures] in "DHCore.Typing".
-}
sigHole :: Sig
sigHole = sigBase ++ [MkDecl 0 [[TVar 0]]]

{- | With 'sigHole': a constructor hides a 'Bool', and a case gives it back
as a 'Nat'.

> (/\a. \(y :: T3). case y of { C f -> f :: a }) \@Nat
>   ((/\a. \(x :: a). C x) \@Bool True)
-}
eHole :: Expr
eHole = EApp (ETApp unHole tNat) (EApp (ETApp mkHole tBool) eTrue)
  where
    mkHole = ETLam (ELam (TVar 0) (ECon 3 0 [] [EVar 0]))
    unHole = ETLam (ELam (TCon 3 []) (ECase (EVar 0) (TVar 0) [ELam (TVar 0) (EVar 0)]))

-- | Ill-typed: a field of the wrong type.
badFieldType :: Expr
badFieldType = eCons tBool eZ (eNil tBool)

-- | @forall a. a -> a@
tId :: Ty
tId = TAll (TArr (TVar 0) (TVar 0))

-- | @/\a. \(x :: a). x@
eId :: Expr
eId = ETLam (ELam (TVar 0) (EVar 0))

-- | @/\a b. \(x :: a) (y :: b). x@
eConst :: Expr
eConst = ETLam (ETLam (ELam (TVar 1) (ELam (TVar 0) (EVar 1))))

-- | Church numerals: @forall a. (a -> a) -> a -> a@
tChurch :: Ty
tChurch = TAll (TArr (TArr (TVar 0) (TVar 0)) (TArr (TVar 0) (TVar 0)))

-- | @/\a. \(s :: a -> a) (z :: a). z@
eZero :: Expr
eZero = ETLam (ELam (TArr (TVar 0) (TVar 0)) (ELam (TVar 0) (EVar 0)))

-- | @\(n :: Church). /\a. \(s :: a -> a) (z :: a). s (n \@a s z)@
eSucc :: Expr
eSucc =
    ELam
        tChurch
        ( ETLam
            ( ELam
                (TArr (TVar 0) (TVar 0))
                ( ELam
                    (TVar 0)
                    (EApp (EVar 1) (EApp (EApp (ETApp (EVar 2) (TVar 0)) (EVar 1)) (EVar 0)))
                )
            )
        )

-- | @succ (succ zero)@
eTwo :: Expr
eTwo = EApp eSucc (EApp eSucc eZero)

-- | @id \@(forall a. a -> a) id@: impredicative self-application.
eSelfApp :: Expr
eSelfApp = EApp (ETApp eId tId) eId

{- | @two \@(forall a. a -> a) (\(f :: forall a. a -> a). f) id@: applies the
identity on @forall a. a -> a@ two times to @id@. The value is @id@.
-}
eTwoApplied :: Expr
eTwoApplied = EApp (EApp (ETApp eTwo tId) (ELam tId (EVar 0))) eId

-- | @const \@(forall a. a -> a) \@Church id two@. The value is @id@.
eConstApplied :: Expr
eConstApplied = EApp (EApp (ETApp (ETApp eConst tId) tChurch) eId) eTwo

{- | @(/\a. \(x :: a). /\b. \(y :: b). x) \@(forall a. a -> a) id@. The value
is @/\b. \(y :: b). id@: the substitution goes under a type binder and a
term binder.
-}
eUnderBinders :: Expr
eUnderBinders =
    EApp (ETApp (ETLam (ELam (TVar 0) (ETLam (ELam (TVar 0) (EVar 1))))) tId) eId

-- | Ill-typed: an application of a non-function.
badApp :: Expr
badApp = ETLam (ELam (TVar 0) (EApp (EVar 0) (EVar 0)))

-- | Ill-typed: an unbound term variable.
badVar :: Expr
badVar = ELam (TAll (TVar 0)) (EVar 1)

-- | Ill-typed: a binder annotation with an unbound type variable.
badScope :: Expr
badScope = ELam (TVar 0) (EVar 0)

-- | Ill-typed: a type application of a non-polymorphic expression.
badTApp :: Expr
badTApp = ETApp (ETApp eId tId) tId

-- | Ill-typed: an argument of the wrong type.
badArg :: Expr
badArg = EApp (ETApp eId (TArr tId tId)) eId
