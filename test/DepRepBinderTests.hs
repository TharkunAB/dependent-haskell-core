{-# LANGUAGE GADTs #-}

-- | Check role separation, dictionary case strictness and primitive evidence order.
module DepRepBinderTests (repBinderTests) where

import DHCore.Dep.Check (CheckRoles (NoRoles), Checked (..), Stepped (..), checkClosed, stepOf)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Con (..), Decl (..), Eqn (..), Sig, Slot (..))

-- | Exercise representational binders in both evidence judgments and evaluation.
repBinderTests :: IO [Bool]
repBinderTests = do
    let bit = TCon 0
        age = TCon 1
        sig =
            [ MkDecl [] [MkCon [], MkCon []]
            , MkNewDecl [] bit
            , MkDecl [KType, KType] [MkCon [SEqR (MkEqn (TVar 1) (TVar 0))]]
            , MkDecl [KType, KType] [MkCon [SField TMultMany bit, SEqR (MkEqn (TVar 2) (TVar 1)), SEq (MkEqn bit bit)]]
            , MkDecl [KType] [MkCon [SField TMultMany (TCoArrR (TVar 0) bit bit)]]
            ]
        v = ECon 0 1 [] [] [] [] []
        n = RCoNew 1 []
        a = ECastR v (RCoSym n)
        dict = ECon 2 0 [age, bit] [TagCo] [] [RARep n] []
        body = ECastR a (RCoVar 0)
        alt = ECoLamR age bit body
        unpack scrut = ECase TMultMany scrut bit [alt]
        dt = tConApp 2 [age, bit]
        loop = EFix dt (EVar 0)
        changedDict = RCoCon 2 [RARep n, RARep (RCoRefl bit)]
        arrow = RCoField 0 0 [] [] [alt] (RCoCon 4 [RARep n])
        pushedCall = ECoAppR (ECastR alt arrow) (RCoRefl bit)
        pushedDict = ECase TMultMany (ECastR dict changedDict) bit [ECoLamR bit bit (ECastR v (RCoVar 0))]
        mixed args = ECon 3 0 [age, bit] [TagTm, TagCo, TagCo] [] args [v]
        nom = RANom (CoRefl bit)
        rep = RARep n
        ok e = case checkClosed sig e of Just (Checked _ _ _) -> True; _ -> False
        checks =
            [ ("newtype dictionary", ok dict)
            , ("dictionary case", ok (unpack dict))
            , ("direct abstraction and application", ok (ECoAppR alt n))
            , ("symmetric evidence", ok (ECoAppR (ECoLamR bit age (ECastR v (RCoVar 0))) (RCoSym n)))
            , ("reversed endpoints", not (ok (ECoAppR alt (RCoSym n))))
            , ("nominal use of a representational assumption", not (ok (ECoLamR age bit (ECast a (CoVar 0)))))
            , ("representational evidence with an unboxed endpoint", not (ok (ECoLamR (TPrim PInt) (TPrim PInt) v)))
            , ("interleaved equality roles", ok (mixed [rep, nom]))
            , ("swapped roles", not (ok (mixed [nom, rep])))
            , ("phantom slot", not (ok (mixed [RAPhant age bit, nom])))
            , ("wrong dictionary endpoint", not (ok (ECon 2 0 [bit, age] [TagCo] [] [rep] [])))
            , ("nominal projection of representational binder", not (ok (ECast a (CoCoArrL (RCoRefl (TCoArrR age bit bit))))))
            , ("nominal projection of representational slot", not (ok (ECast a (CoFieldR 0 0 [] [rep] [] (RCoRefl dt)))))
            , ("representational projection of representational slot", ok (ECastR a (RCoField 0 0 [] [rep] [] (RCoRefl dt))))
            , ("representational projection of representational binder", ok (ECastR v (RCoRCoArrL (RCoRefl (TCoArrR bit bit bit)))))
            , ("representational projection of nominal binder", not (ok (ECastR v (RCoRCoArrL (RCoRefl (TCoArr bit bit bit))))))
            , ("representational instantiation of representational binder", ok (ECastR v (RCoRCoInst (RCoRefl (TCoArrR age bit bit)) n)))
            , ("representational instantiation of nominal binder", not (ok (ECastR v (RCoRCoInst (RCoRefl (TCoArr age bit bit)) n))))
            , ("nominal instantiation of nominal binder", ok (ECastR v (RCoCoInst (RCoRefl (TCoArr bit bit bit)) (CoRefl bit))))
            , ("nominal instantiation of representational binder", not (ok (ECastR v (RCoCoInst (RCoRefl (TCoArrR bit bit bit)) (CoRefl bit)))))
            , ("representational application of nominal abstraction", not (ok (ECoAppR (ECoLam bit bit v) (RCoRefl bit))))
            , ("nominal application of representational abstraction", not (ok (ECoApp (ECoLamR bit bit v) (CoRefl bit))))
            , ("lifted nominal evidence for representational abstraction", ok (ECoAppR (ECoLamR bit bit v) (RCoSub (CoRefl bit))))
            , ("dictionary case forces bottom", ok (unpack loop) && next sig (unpack loop) == Just (unpack loop))
            , ("case dispatch keeps the supplied evidence", next sig (unpack dict) == Just (ECoAppR alt n))
            , ("representational beta substitutes it", next sig (ECoAppR alt n) == Just (ECastR a n))
            ]
    let evaluatesTo e expected = case checkClosed sig e of
            Just (Checked ws _ dt) -> case eval sig ws 30 e dt of
                Evaluated value _ _ _ -> value == expected
                _ -> False
            _ -> False
        runtime =
            [ ("checked preservation through dictionary case and beta", evaluatesTo (unpack dict) v)
            , ("nominal constructor push transports representational evidence", evaluatesTo (unpack (ECast dict (CoRefl dt))) v)
            , ("representational constructor push transports a changed endpoint", evaluatesTo pushedDict v)
            , ("representational coercion application push transports the argument", evaluatesTo pushedCall v)
            ]
    mapM (\(name, result) -> putStrLn ((if result then "PASS" else "FAIL") ++ " dep representational " ++ name) >> pure result) (checks ++ runtime)

-- | Return the target of one checked reduction.
next :: Sig -> Expr -> Maybe Expr
next sig e = case stepOf sig NoRoles e of
    Just (Stepped e' _) -> Just e'
    Nothing -> Nothing
