{-# LANGUAGE GADTs #-}

-- | Positive and malformed certificates at a Nat-indexed vector constructor.
module DepScopedSelector (selectorTests) where

import DHCore.Dep.Check (checkRolesOf, wfSig)
import DHCore.Dep.ScopedSelector (Certificate (..), certifySelector)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Is (..), Sig)
import Data.Maybe (isNothing)
import Data.Nat.Dependent (Nat (..))

-- | Check the supplied vector signature, with or without a fixed element parameter.
selectorTests :: Sig -> Ty -> Ty -> [(String, Bool)]
selectorTests sig bool@(TCon bt) hidden@(TExists _ ki@(KTy (TCon nt)) (TApp vecAt (TVar Zero))) = case (tConSpine vecAt, wfSig sig) of
    (IsConSpine vec params, Just ws) ->
        let one = Succ Zero
            ix = TVar one
            zero = TPro nt Zero [] []
            succIx n = TPro nt one [] [n]
            truth = ECon bt one [] [] [] [] []
            falsehood = ECon bt Zero [] [] [] [] []
            pack witness tailValue = EPack hidden witness (ECon vec one (params ++ [succIx ix]) [TagTyK, TagCo, TagTm, TagTm] [ix] [RANom (CoRefl (succIx ix))] [truth, tailValue])
            alternatives = [ECoLam (TVar Zero) zero falsehood, ETLam ModeP ki (ECoLam (TVar one) (succIx (TVar Zero)) (ELam ModeP TMultMany bool (ELam ModeP TMultMany (TApp vecAt (TVar (Succ one))) (EVar one))))]
            observer = EUnpackCase hidden (EVar Zero) bool alternatives
            original = EFix hidden (EVar Zero)
            checked fuel producer = case certifySelector fuel sig (checkRolesOf sig ws) [] hidden original hidden producer observer bool of
                Just (Certified (Is outer) _ _ _ _ _ _) -> Just outer
                Nothing -> Nothing
            enough = Succ (Succ (Succ (Succ Zero)))
            good = pack (succIx ix) (EVar Zero)
         in [ ("scoped selector returns the head of a transformed package", checked enough good == Just truth)
            , ("scoped selector rejects a truncated beta trace", isNothing (checked Zero good))
            , ("scoped selector rejects the wrong result witness", isNothing (checked enough (pack zero (EVar Zero))))
            , ("scoped selector rejects a field of the wrong type", isNothing (checked enough (pack (succIx ix) truth)))
            ]
    _ -> [("scoped selector fixture has a well-formed signature", False)]
selectorTests _ _ _ = [("scoped selector fixture has the expected existential vector", False)]
