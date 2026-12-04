{-# LANGUAGE DependentTypes #-}

-- | Endpoint evidence under a type binder and across heterogeneous intermediate types.
module DepEndpointKinds (endpointTests) where

import DHCore.Dep.Check
import DHCore.Dep.Check.EndpointKinds
import DHCore.Dep.Force (kindSize)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

endpointTests :: [(String, Bool)]
endpointTests = run [MkDecl [KType] [], MkNewDecl [KType] (TVar Zero)]

run :: foreach (sig :: Sig) -> [(String, Bool)]
run sig = case wfSig sig of
    Nothing -> [("endpoint test signature checks", False)]
    Just ws ->
        let roles = checkRolesOf sig ws
            index = TVar Zero
            k = KType
            open = [EType k]
            allN = CoAll unmatchableTy k (CoRefl index)
            allR = RCoAll unmatchableTy k (RCoRefl index)
            app = CoApp (CoCon Zero []) (CoRefl index)
            target = TApp (TCon Zero) index
            bad = TApp TMatchability TMatchability
            good = TMatchability
            phantom = RCoCon Zero [RAPhant good bad]
            outer = RCoTrans phantom (RCoSym phantom)
            unit = Just (TApp (TCon Zero) good, KType)
            both t = Just (t, t)
         in [ ("nominal forall instantiation preserves the open argument", nom sig roles ws open (CoInst allN index) == both (Just (index, k)))
            , ("representational forall instantiation preserves the open argument", rep sig roles ws open (RCoInst allR index) == both (Just (index, k)))
            , ("nominal application endpoints contain the open datatype argument", nom sig roles ws open app == both (Just (target, k)))
            , ("nominal application argument projection recovers its kind", nom sig roles ws open (CoAppR app) == both (Just (index, k)))
            , ("nominal application function projection recovers its constructor kind", fmap (fmap fst . snd) (nom sig roles ws open (CoAppL app)) == Just (Just (TCon Zero)))
            , ("representational application endpoints contain the open datatype argument", rep sig roles ws open (RCoApp (RCoRefl (TCon Zero)) (CoRefl index)) == both (Just (target, k)))
            , ("newtype instantiation retains its checked open representation", rep sig roles ws open (RCoNew (Succ Zero) [index]) == Just (Just (TApp (TCon (Succ Zero)) index, k), Just (index, k)))
            , ("phantom application exposes only its kinded endpoint", rep sig roles ws [] phantom == Just (unit, Nothing))
            , ("symmetry demands the opposite endpoint", rep sig roles ws [] (RCoSym phantom) == Just (Nothing, unit))
            , ("transitivity skips an ill-kinded intermediate", rep sig roles ws [] outer == both unit)
            , ("a reflexive proof can lack endpoint kinding", nom sig roles ws [] (CoRefl bad) == both Nothing)
            , ("an ill-kinded forall body cannot justify instantiated kinding", nom sig roles ws [] (CoInst (CoAll unmatchableTy k (CoRefl bad)) good) == both Nothing)
            ]

type Results = Maybe (Maybe (Ty, Kind), Maybe (Ty, Kind))

nom :: foreach (sig :: Sig) -> CheckRoles sig -> WfSig sig -> foreach (g :: List Entry) (c :: Co) -> Results
nom sig roles ws g c = case coSynth sig roles g c of
    Nothing -> Nothing
    Just (CoSynth l r d) ->
        Just (result l (nominalEnd sig lookupEntry (Just ws) g c d LeftEnd), result r (nominalEnd sig lookupEntry (Just ws) g c d RightEnd))

rep :: foreach (sig :: Sig) -> CheckRoles sig -> WfSig sig -> foreach (g :: List Entry) (c :: RCo) -> Results
rep sig roles ws g c = case rcoSynth sig roles g c of
    Nothing -> Nothing
    Just (RCoSynth l r d) ->
        Just (result l (repEnd sig lookupEntry (Just ws) g c d LeftEnd), result r (repEnd sig lookupEntry (Just ws) g c d RightEnd))

result :: Ty -> Maybe (SynthKind sig g t) -> Maybe (Ty, Kind)
result t (Just (SynthKind k d)) | kindSize d > 0 = Just (t, k)
result _ _ = Nothing
