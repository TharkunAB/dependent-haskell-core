{-# LANGUAGE GADTs #-}

-- | Check evaluation of primitive fields in mixed constructor telescopes.
module DepStrictFields (strictFieldTests) where

import DHCore.Dep.Check (CheckRoles (NoRoles), Checked (..), Stepped (..), checkClosed, stepOf)
import DHCore.Dep.EraseThm.Step (eraseTerm, rStepOf)
import DHCore.Dep.Prim (PrimLit (LUnit), eqPrimLit, litLT)
import DHCore.Dep.PrimCase (validKeys)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Con (..), Decl (..), Slot (..))
import DHCoreHost.Prim (bigNatLit, charLit, doubleBits, floatBits, intLit, litInteger, wordLit)
import Data.Maybe (isJust, isNothing)

-- | Demand each primitive field in source order before constructor observation.
strictFieldTests :: IO [Bool]
strictFieldTests = mapM report cases
  where
    bit = TCon 0
    yes = ECon 0 1 [] [] [] [] []
    no = ECon 0 0 [] [] [] [] []
    slots = [SField TMultMany bit, SPrimField PInt, SPrimField PChar]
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
    constTy p = TArr ModeP unmatchableTy TMultMany TMatchability (TPrim p)
    readField n = EApp (EVar n) (EMatch Matchable)
    observe =
        ELam
            ModeP
            TMultMany
            bit
            ( ELam
                ModeP
                TMultMany
                (constTy PInt)
                ( ELam
                    ModeP
                    TMultMany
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
    discard = ELam ModeP TMultMany bit (ELam ModeP TMultMany (constTy PInt) (ELam ModeP TMultMany (constTy PChar) yes))
    loop p = EApp (EFix (TArr ModeP unmatchableTy TMultMany bit (TPrim p)) (EVar 0)) yes
    stuck = build i (loop PChar)
    outer = ECase TMultMany stuck bit [discard]
    castInput = build (ECastR i (RCoRefl (TPrim PInt))) c
    next e = case stepOf sig NoRoles e of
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
            expression = store (EApp (ELam ModeP TMultMany TMatchability (ELit lit)) (EMatch Matchable))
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
        , ("alternate binder reads preserve primitive positions", run (ECase TMultMany box bit [observe]) yes)
        , ("an ignored strict field diverges before constructor observation", diverges outer && next outer == Just outer)
        , ("erased case demands an ignored strict field", rStepOf (eraseTerm outer) == Just (eraseTerm outer))
        , ("primitive cast is removed before storage", next castInput == Just ready && eraseTerm castInput == eraseTerm ready && run castInput ready)
        , ("representational constructor push preserves the literal", run (ECase TMultMany (ECastR ready (RCoRefl (TCon 1))) bit [observe]) yes)
        , ("nominal constructor push preserves the literal", run (ECase TMultMany (ECast ready (CoRefl (TCon 1))) bit [observe]) yes)
        , ("strict boxed Float preserves the binary32 encoding", boxedBits PFloat (floatBits 0x3fc00000))
        , ("strict boxed Double preserves negative zero", boxedBits PDouble (doubleBits 0x8000000000000000))
        , ("boxed BigNat preserves a magnitude above two machine words", boxedBits PByteArray (bigNatLit (2 ^ (129 :: Int) + 3)))
        , ("BigNat admits the default branch and rejects literal keys", validKeys PByteArray [] && not (validKeys PByteArray [bigNatLit 0]))
        , ("canonical BigNat order and equality distinguish all boundary bits", canonicalMagnitudes)
        , ("host literal round trips retain integer, code point and IEEE bounds", hostRoundTrips)
        , ("unit has no numeric representation", isNothing (litInteger LUnit))
        , ("reject wrong primitive type", rejected (build c i))
        , ("reject a lifted operand in a primitive slot", rejected (build no c))
        , ("reject lazy tag for primitive data", rejected (ECon 1 0 [] [TagTm, TagTm, TagPrim] [] [] [lazyField, i, c]))
        , ("reject a missing primitive field", rejected (ECon 1 0 [] [TagTm, TagPrim, TagPrim] [] [] [lazyField, i]))
        ]
    report (name, ok) = putStrLn ((if ok then "PASS" else "FAIL") ++ " strict constructor " ++ name) >> pure ok

-- | Compare the algebraic decision and order against nonnegative host magnitudes.
canonicalMagnitudes :: Bool
canonicalMagnitudes =
    let ns = [0, 1, 2, 3, 255, 256, 2 ^ (64 :: Int) - 1, 2 ^ (64 :: Int), 2 ^ (129 :: Int) + 3]
        same :: PrimLit -> PrimLit -> Bool
        same a b = isJust (eqPrimLit a b)
        comparePair x y = same (bigNatLit x) (bigNatLit y) == (x == y) && litLT (bigNatLit x) (bigNatLit y) == (x < y)
     in all (\x -> litInteger (bigNatLit x) == Just (toInteger x) && not (same (bigNatLit x) (wordLit x))) ns
            && and [comparePair x y | x <- ns, y <- ns]

-- | Moving the host encoders preserves boundary values and exact floating-point bits.
hostRoundTrips :: Bool
hostRoundTrips =
    let magnitudes = [0, 1, 2 ^ (64 :: Int), 2 ^ (129 :: Int) + 3]
        signed = [-1, -2, -3] ++ magnitudes ++ map negate magnitudes
        chars = ['\0', '\xD800', maxBound]
     in all (\n -> litInteger (intLit n) == Just n) signed
            && all (\n -> litInteger (wordLit (fromInteger n)) == Just n) magnitudes
            && all (\c -> litInteger (charLit c) == Just (toInteger (fromEnum c))) chars
            && all (\b -> litInteger (floatBits b) == Just (toInteger b)) [0, 0x80000000, 0x7fc00001, maxBound]
            && all (\b -> litInteger (doubleBits b) == Just (toInteger b)) [0, 0x8000000000000000, 0x7ff8000000000001, maxBound]
