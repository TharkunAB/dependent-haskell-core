{-# LANGUAGE DependentTypes #-}

-- | Check package transport through a newtype wrapped around an existential.
module DepNewPackage (newPackageTest) where

import DHCore.Dep.Check (Found (..), RCoChecked (..), check, checkKind, checkRCoClosed, checkRolesOf, lookupAt)
import DHCore.Dep.EraseThm (eraseTerm, evalRTerm)
import DHCore.Dep.Force (derivSize, rcoSize)
import DHCore.Dep.Preserve.Package (PackageView (..), transportNewRep)
import DHCore.Dep.Roles (LeastRoles (..))
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

{- | Four declarations are enough to distinguish data, a payload newtype,
a binary constructor, and the newtype wrapped around the existential.
-}
signature :: Sig
signature =
    [ MkDecl [] [MkCon []]
    , MkNewDecl [] (TCon Zero)
    , MkDecl [KType, KType] [MkCon [SField (TVar (Succ Zero)), SField (TVar Zero)]]
    , MkNewDecl
        [KType]
        ( TExists
            ExplicitExists
            KType
            (tConApp (Succ (Succ Zero)) [TVar (Succ Zero), TVar Zero])
        )
    ]

-- | Use the actual inferred roles, newtype axiom, and typed package eliminator.
probe :: foreach (sig :: Sig) (n :: Nat) (param :: RCo) -> Maybe Bool
probe sig n param = do
    RCoChecked ws rt (MkLeastRoles rs _) s1 s2 dp <- checkRCoClosed sig param
    Found (MkNewDecl [KType] (TExists flag KType (TApp (TApp (TCon f) (TVar (Succ Zero))) (TVar Zero)))) decl <- lookupAt sig n
    Found [RRep] ln <- lookupAt rt n
    Found [RRep, RRep] lf <- lookupAt rt f
    let cr = checkRolesOf sig ws
        w = TCon Zero
        z = ECon Zero Zero [] [] [] [] []
        payload = ECon f Zero [s1, w] [TagTm, TagTm] [] [] [ECastR z (RCoSym param), z]
        b1 = tConApp f [shiftTy Zero s1, TVar Zero]
        b2 = tConApp f [shiftTy Zero s2, TVar Zero]
        src = TExists flag KType b1
        tgt = TExists flag KType b2
        path = RCoTrans (RCoSym (RCoNew n [s1])) (RCoTrans (RCoCon n [RARep param]) (RCoNew n [s2]))
        cast = ECastR (EPack src w payload) path
        body =
            ECase
                (EVar Zero)
                (TCon Zero)
                [ELam (TCon Zero) (ELam (TVar (Succ (Succ Zero))) (EVar (Succ Zero)))]
    k1 <- checkKind sig cr [] s1 KType
    k2 <- checkKind sig cr [] s2 KType
    target <- checkKind sig cr [] (TAll (TTm (EMatch Unmatchable)) KType (tConApp f [shiftTy Zero s2, TVar Zero])) KType
    kw <- checkKind sig cr [] w KType
    de <- check sig cr [] payload (instTy (tConApp f [shiftTy Zero s1, TVar Zero]) w)
    dcast <- check sig cr [] cast tgt
    case transportNewRep sig n f flag s1 s2 param w payload ws rs ln lf decl k1 k2 dp target kw de of
        (gamma, PackageView (Is w2) (Is e2) _ _ Refl) -> do
            let opened = EUnpackPack tgt w2 e2 body
            openedProof <- check sig cr [] opened (TCon Zero)
            case eval sig ws 80 opened openedProof of
                Evaluated v _ _ _ ->
                    pure
                        ( rcoSize gamma > 0
                            && derivSize dcast > 0
                            && w2 == w
                            && v == z
                            && eraseTerm cast == eraseTerm e2
                            && evalRTerm 80 (eraseTerm opened) == Just (eraseTerm z)
                        )
                OutOfFuel _ _ _ -> pure False

-- | Compare typed and erased evaluation of the transported payload.
newPackageTest :: IO Bool
newPackageTest = do
    let result = probe signature (Succ (Succ (Succ Zero))) (RCoNew (Succ Zero) [])
        ok = result == Just True
    putStrLn ((if ok then "PASS " else "FAIL ") ++ "dep existential newtype transport: " ++ show result)
    pure ok
