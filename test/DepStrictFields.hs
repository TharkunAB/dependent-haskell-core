{-# LANGUAGE GADTs #-}

-- | Check evaluation of primitive fields in mixed constructor telescopes.
module DepStrictFields (strictFieldTests) where

import DHCore.Dep.Check (Checked (..), Stepped (..), checkClosed, stepOf)
import DHCore.Dep.EraseThm.Step (eraseTerm, rStepOf)
import DHCore.Dep.Prim (charLit, doubleBits, floatBits, intLit)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Con (..), Decl (..), Slot (..))
import Data.Maybe (isNothing)

-- | Demand each primitive field in source order before constructor observation.
strictFieldTests :: IO [Bool]
strictFieldTests = mapM report cases
  where
    bit = TCon 0
    yes = ECon 0 1 [] [] [] [] []
    no = ECon 0 0 [] [] [] [] []
    slots = [SField bit, SPrimField PInt, SPrimField PChar]
    sig = [MkDecl [] [MkCon [], MkCon []], MkDecl [] [MkCon slots]]
    i = ELit (intLit 7)
    c = ELit (charLit 'a')
    lazyField = EFix bit (EVar 0)
    build x y = ECon 1 0 [] [TagTm, TagPrim, TagPrim] [] [] [lazyField, x, y]
    identityCase x p = ECaseLit x (TPrim p) [] [] (EVar 0)
    first = identityCase i PInt
    second = identityCase c PChar
    box = build first second
    ready = build i c
    constTy p = TArr unmatchableTy TMatchability (TPrim p)
    readField n = EApp (EVar n) (EMatch Matchable)
    observe =
        ELam
            bit
            ( ELam
                (constTy PInt)
                ( ELam
                    (constTy PChar)
                    ( ECaseLit
                        (readField 1)
                        bit
                        [intLit 7]
                        [ECaseLit (readField 1) bit [charLit 'a'] [yes] no]
                        no
                    )
                )
            )
    discard = ELam bit (ELam (constTy PInt) (ELam (constTy PChar) yes))
    loop p = EApp (EFix (TArr unmatchableTy bit (TPrim p)) (EVar 0)) yes
    stuck = build i (loop PChar)
    outer = ECase stuck bit [discard]
    castInput = build (ECastR i (RCoRefl (TPrim PInt))) c
    next e = case stepOf sig e of
        Just (Stepped v _) -> Just v
        Nothing -> Nothing
    run e v = case checkClosed sig e of
        Just (Checked ws _ t) -> case eval sig ws 60 e t of
            Evaluated result _ _ _ -> result == v
            _ -> False
        Nothing -> False
    diverges e = case checkClosed sig e of
        Just (Checked ws _ t) -> case eval sig ws 12 e t of
            OutOfFuel _ _ _ -> True
            _ -> False
        Nothing -> False
    rejected e = isNothing (checkClosed sig e)
    boxedBits p lit =
        let ds = [MkDecl [] [MkCon [SPrimField p]]]
            store x = ECon 0 0 [] [TagPrim] [] [] [x]
            expression = store (EApp (ELam TMatchability (ELit lit)) (EMatch Matchable))
            expected = store (ELit lit)
         in case checkClosed ds expression of
                Just (Checked ws _ t) -> case eval ds ws 5 expression t of
                    Evaluated value _ _ _ -> value == expected && rStepOf (eraseTerm expression) == Just (eraseTerm expected)
                    _ -> False
                Nothing -> False
    cases =
        [ ("typed field order", next box == Just (build i second) && next (build i second) == Just ready)
        ,
            ( "erased field order"
            , rStepOf (eraseTerm box) == Just (eraseTerm (build i second))
                && rStepOf (eraseTerm (build i second)) == Just (eraseTerm ready)
            )
        , ("ready constructor leaves its ordinary field lazy", run box ready && isNothing (rStepOf (eraseTerm ready)))
        , ("alternate binder reads preserve primitive positions", run (ECase box bit [observe]) yes)
        , ("an ignored strict field diverges before constructor observation", diverges outer && next outer == Just outer)
        , ("erased case demands an ignored strict field", rStepOf (eraseTerm outer) == Just (eraseTerm outer))
        , ("primitive cast is removed before storage", next castInput == Just ready && eraseTerm castInput == eraseTerm ready && run castInput ready)
        , ("representational constructor push preserves the literal", run (ECase (ECastR ready (RCoRefl (TCon 1))) bit [observe]) yes)
        , ("nominal constructor push preserves the literal", run (ECase (ECast ready (CoRefl (TCon 1))) bit [observe]) yes)
        , ("strict boxed Float preserves the binary32 encoding", boxedBits PFloat (floatBits 0x3fc00000))
        , ("strict boxed Double preserves negative zero", boxedBits PDouble (doubleBits 0x8000000000000000))
        , ("reject wrong primitive type", rejected (build c i))
        , ("reject a lifted operand in a primitive slot", rejected (build no c))
        , ("reject lazy tag for primitive data", rejected (ECon 1 0 [] [TagTm, TagTm, TagPrim] [] [] [lazyField, i, c]))
        , ("reject a missing primitive field", rejected (ECon 1 0 [] [TagTm, TagPrim, TagPrim] [] [] [lazyField, i]))
        ]
    report (name, ok) = putStrLn ((if ok then "PASS" else "FAIL") ++ " strict constructor " ++ name) >> pure ok
