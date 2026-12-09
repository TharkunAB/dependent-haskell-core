{-# LANGUAGE DependentTypes #-}

-- | Endpoint evidence under a type binder and across heterogeneous intermediate types.
module DepEndpointKinds (endpointTests) where

import DHCore.Dep.Check
import DHCore.Dep.Check.EndpointKinds
import DHCore.Dep.Context (rcoEnds)
import DHCore.Dep.Force (kindSize)
import DHCore.Dep.Prim (PrimTy (..), UnliftedRep (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import DepFieldEndpointKinds (fieldEndpointTests)
import GHC.List (List)

endpointTests :: [(String, Bool)]
endpointTests = projectedEntryTests ++ unreflectionControls ++ fieldEndpointTests ++ reflectionControls ++ run [MkDecl [KType] [], MkNewDecl [KType] (TVar Zero)]

run :: foreach (sig :: Sig) -> [(String, Bool)]
run sig = case wfSig sig of
    Nothing -> [("endpoint test signature checks", False)]
    Just ws ->
        let roles = checkRolesOf sig ws
            index = TVar Zero
            k = KType
            open = [EType k]
            allN = CoAll ModeP unmatchableTy k (CoRefl index)
            allR = RCoAll ModeP unmatchableTy k (RCoRefl index)
            app = CoApp (CoCon Zero []) (CoRefl index)
            target = TApp (TCon Zero) index
            bad = TApp TMatchability TMatchability
            good = TMatchability
            phantom = RCoCon Zero [RAPhant good bad]
            outer = RCoTrans phantom (RCoSym phantom)
            unit = Just (TApp (TCon Zero) good, KType)
            both t = Just (t, t)
            fun = TArr ModeP unmatchableTy TMultMany good good
            body = TArr ModeP (TVar Zero) TMultMany good good
            a2 = TApp (TCon Zero) good
            dg = [ECoer good a2]
            dc = CoVar Zero
            rbody = instTm (shiftTy (Succ Zero) body) (ECast (EVar Zero) (CoSym (shiftCo Zero dc)))
            piN = CoPiD ModeP Specified Inferred (CoRefl TMultMany) dc (CoRefl body)
            piR = RCoPiD ModeP Dictionary Dictionary (CoRefl TMultMany) dc (RCoRefl body)
            primFun = TArr ModeP unmatchableTy TMultMany good (TPrim PInt)
            pInt = Just (TPrim PInt, KUnboxed IntRep)
            matchable = [EType (KFun matchableTy KType KType)]
            unmatchable = [EType (KFun unmatchableTy KType KType)]
            flexible = CoApp (CoRefl (TVar Zero)) (CoRefl good)
            termCtx = [ETerm good]
            indexCtx = [EType (KTy good)]
            primIndexCtx = [EType (KTy (TPrim PInt))]
            variable = EVar Zero
            piSource = RCoRefl (TPi ModeP Specified TMultMany good body)
            indexSource = RCoRefl (TAll ModeP unmatchableTy (KTy good) body)
            primSource = RCoRefl (TAll ModeP unmatchableTy (KTy (TPrim PInt)) index)
            appBody = TApp index good
            funSource = RCoRefl (TAll ModeP unmatchableTy (KFun matchableTy KType KType) appBody)
            checkedType t = RCoSub (CoAppR (CoApp (CoRefl (TCon Zero)) (CoRefl t)))
            rvar = RCoVar Zero
            nomBody = TArr ModeP (TTm (ECast (EMatch Matchable) dc)) TMultMany good good
            repBody = TArr ModeP (TTm (ECastR (EMatch Matchable) rvar)) TMultMany good good
            nomBinder = checkedType (TCoArr good good nomBody)
            nomBinderN = CoAppR (CoApp (CoRefl (TCon Zero)) (CoRefl (TCoArr good good nomBody)))
            repBinder = checkedType (TCoArrR good good repBody)
            outerR = RCoVar (Succ Zero)
            primCtx make b = ECoerR (make (TPrim PInt) b) (make (TPrim PChar) b)
            primAll a = TAll ModeP unmatchableTy (KTy a)
            byIndex b = [EType (KTy (TPrim PChar)), primCtx primAll b]
            castFlag = TTm (ECast (EMatch Matchable) (CoRefl good))
            uncheckedBody = TArr ModeP castFlag TMultMany good good
            needsCheck = RCoInstR (RCoRefl (TPi ModeP Specified TMultMany good uncheckedBody)) variable
            known k e = Just (e, k)
            storedAll c = case nom sig roles ws [] c of
                Just (Just (_, KType), Just (_, KType)) -> True
                _ -> False
         in [ ("nominal forall instantiation preserves the open argument", nom sig roles ws open (CoInst allN (CoRefl index)) == both (Just (index, k)))
            , ("nominal forall instantiation separates coercion-variable endpoints", nom sig roles ws dg (CoInst (CoRefl (TAll ModeP unmatchableTy KType (TVar Zero))) dc) == Just (known KType good, known KType a2))
            , ("nominal retained instantiation recovers the dependent kind from a relevant term variable", nom sig roles ws termCtx (CoInstR (CoRefl (TPi ModeP Specified TMultMany good body)) (CoRefl index)) == both (known KType (instTy body index)))
            , ("nominal coercion instantiation preserves different evidence coercions", nom sig roles ws [ECoer good good] (CoCoInst nomBinderN dc (CoRefl good)) == Just (known KType (instCo nomBody dc), known KType (instCo nomBody (CoRefl good))))
            , ("nominal independent coercion instantiation skips malformed endpoint annotations", nom sig roles ws open (CoCoInst (CoRefl (TCoArr bad bad (TVar (Succ Zero)))) (CoRefl bad) (CoRefl bad)) == both (known KType index))
            , ("representational forall instantiation preserves the open argument", rep sig roles ws open (RCoInst allR index) == both (Just (index, k)))
            , ("nominal application endpoints contain the open datatype argument", nom sig roles ws open app == both (Just (target, k)))
            , ("nominal application argument projection recovers its kind", nom sig roles ws open (CoAppR app) == both (Just (index, k)))
            , ("nominal application function projection recovers its constructor kind", fmap (fmap fst . snd) (nom sig roles ws open (CoAppL app)) == Just (Just (TCon Zero)))
            , ("representational application endpoints contain the open datatype argument", rep sig roles ws open (RCoApp (RCoRefl (TCon Zero)) (CoRefl index)) == both (Just (target, k)))
            , ("newtype instantiation retains its checked open representation", rep sig roles ws open (RCoNew (Succ Zero) [index]) == Just (Just (TApp (TCon (Succ Zero)) index, k), Just (index, k)))
            , ("newtype head kinding is independent of its unchecked representation", rawNewtypeHead [MkNewDecl [KType] bad] open index)
            , ("phantom application with an ill-kinded endpoint is rejected", rep sig roles ws [] phantom == Nothing)
            , ("symmetry of a phantom application with an ill-kinded endpoint is rejected", rep sig roles ws [] (RCoSym phantom) == Nothing)
            , ("transitivity through an ill-kinded phantom application is rejected", rep sig roles ws [] outer == Nothing)
            , ("stored forall function body supplies both checked endpoints", storedAll (CoAllD ModeP (CoRefl unmatchableTy) (KCoFunK (CoRefl matchableTy) (KCoRefl KType) (KCoRefl KType)) (CoRefl good)))
            , ("stored forall index domain supplies both checked endpoints", storedAll (CoAllD ModeP (CoRefl unmatchableTy) (KCoFunK (CoRefl matchableTy) (KCoTy (CoRefl good)) (KCoRefl KType)) (CoRefl good)))
            , ("stored forall function flag supplies both checked endpoints", storedAll (CoAllD ModeP (CoRefl unmatchableTy) (KCoTy (CoRefl good)) (CoRefl good)))
            , ("an unused required product has ordinary lifted kinding", nom sig roles ws [] (CoPi ModeP Required Required TMultMany good (CoRefl good)) == both (known KType fun))
            , ("a used required product retains its dependent body", rep sig roles ws [] (RCoPi ModeP Required Required TMultMany good (RCoRefl body)) == both (known KType (TPi ModeP Required TMultMany good body)))
            , ("nominal PiD types its right body in the changed domain", nom sig roles ws dg piN == Just (known KType (TPi ModeP Specified TMultMany good body), known KType (TPi ModeP Inferred TMultMany a2 rbody)))
            , ("representational dictionary PiD types its changed right domain", rep sig roles ws dg piR == Just (known KType (TPi ModeP Dictionary TMultMany good body), known KType (TPi ModeP Dictionary TMultMany a2 rbody)))
            , ("dependent PiD domains retain different endpoint types", nom sig roles ws dg (CoPiDom piN) == Just (known KType good, known KType a2))
            , ("common representational domains retain different endpoint types", rep sig roles ws dg (RCoFunDom piR) == Just (known KType good, known KType a2))
            , ("nominal primitive arrow codomain has its unboxed kind", nom sig roles ws [] (CoCod (CoRefl primFun)) == both pInt)
            , ("representational primitive arrow codomain has its unboxed kind", rep sig roles ws [] (RCoCod (RCoRefl primFun)) == both pInt)
            , ("nominal coercion arrow projection retains the unboxed index kind", nom sig roles ws [] (CoCoArrL (RCoRefl (TCoArr (TPrim PInt) (TPrim PInt) good))) == both pInt)
            , ("representational coercion arrow projection retains a lifted domain", rep sig roles ws [] (RCoRCoArrR (RCoRefl (TCoArrR good good good))) == both (known KType good))
            , ("a rigid projection needs no kind for its raw function application", acceptsCoEmpty (CoAppL (CoRefl (TApp (TCon (Succ (Succ Zero))) good))))
            , ("a nonrigid matchable head uses its stored application domain", nom sig roles ws matchable (CoAppR flexible) == both (known KType good))
            , ("a typed matchable head has a kind independent of its raw argument", nom sig roles ws matchable (CoAppL (CoRefl (TApp (TVar Zero) (TPrim PInt)))) == both (known (KFun matchableTy KType KType) (TVar Zero)))
            , ("an unmatchable nonrigid head rejects the same projection", nom sig roles ws unmatchable (CoAppR flexible) == Nothing)
            , ("retained instantiation casts only the left open argument", rep sig roles ws termCtx (RCoInstR piSource variable) == Just (known KType (instTm body (ECastR variable (RCoSym (RCoPiDom piSource)))), known KType (instTm body variable)))
            , ("common function instantiation transports the left retained argument", rep sig roles ws termCtx (RCoFunInst piSource variable) == Just (known KType (instTm body (ECastR variable (RCoSym (RCoFunDom piSource)))), known KType (instTm body variable)))
            , ("ordinary function instantiation skips an ill-kinded domain and flag", badOrdinary sig ws)
            , ("index instantiation relaxes the open type context for the left cast", rep sig roles ws indexCtx (RCoInstK indexSource index) == Just (known KType (instTy body (TTm (ECast (unreflect index) (CoSym (CoKindDom (KCoAllDom indexSource)))))), known KType (instTy body index)))
            , ("primitive index instantiation preserves the unboxed cast target", rep sig roles ws primIndexCtx (RCoInstK primSource index) == Just (known (KTy (TPrim PInt)) (TTm (ECast (unreflect index) (CoSym (CoKindDom (KCoAllDom primSource))))), known (KTy (TPrim PInt)) index))
            , ("arrow-kind instantiation uses the original scoped forall to transport its head", rep sig roles ws matchable (RCoInstArr funSource index) == Just (known KType (instTy appBody (TCast index (KCoSym (KCoAllDom funSource)))), known KType (instTy appBody index)))
            , ("nominal evidence instantiation preserves an outer coercion under substitution", rep sig roles ws [ECoer good good] (RCoCoInst nomBinder dc) == Just (known KType (instCo nomBody (CoTrans (CoCoArrL nomBinder) (CoTrans dc (CoSym (CoCoArrR nomBinder))))), known KType (instCo nomBody dc)))
            , ("representational evidence instantiation transports all three equality steps", rep sig roles ws [ECoerR good good] (RCoRCoInst repBinder rvar) == Just (known KType (instRCo repBody (RCoTrans (RCoRCoArrL repBinder) (RCoTrans rvar (RCoSym (RCoRCoArrR repBinder))))), known KType (instRCo repBody rvar)))
            , ("independent equality body skips both malformed endpoint annotations", rep sig roles ws open (RCoCoInst (RCoRefl (TCoArr bad bad (TVar (Succ Zero)))) (CoRefl bad)) == both (known KType index))
            , ("an unused index transport does not demand the malformed left index type", badUnused sig ws)
            , ("a demanded left index transport retains its missing kind while the right succeeds", badUsed sig ws)
            , ("index instantiation agrees with raw rejection of a demanded Char# to Int# cast", badIndex sig ws)
            , ("an unused index can cross a heterogeneous raw assumption", rep sig roles ws (byIndex good) (RCoInstK outerR index) == both (known KType good))
            , ("retained instantiation agrees with raw rejection of a demanded Char# to Int# cast", badRet sig ws)
            , ("common function instantiation checks the demanded cast representation", badCommon sig ws)
            ,
                ( "a reflexive coercion with an unstored term-index kind uses the existing raw fallback"
                , case (rep sig roles ws termCtx needsCheck, checkKind sig roles termCtx uncheckedBody KType) of
                    (Just (Nothing, Nothing), Just _) -> True
                    _ -> False
                )
            , ("a reflexive proof can lack endpoint kinding", nom sig roles ws [] (CoRefl bad) == both Nothing)
            , ("an ill-kinded forall body cannot justify instantiated kinding", nom sig roles ws [] (CoInst (CoAll ModeP unmatchableTy k (CoRefl bad)) (CoRefl good)) == both Nothing)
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

-- | Only the constructor parameter telescope is required to kind the newtype head.
rawNewtypeHead :: foreach (sig :: Sig) (g :: List Entry) (t :: Ty) -> Bool
rawNewtypeHead sig g t = case rcoSynth sig NoRoles g (RCoNew Zero [t]) of
    Just (RCoSynth l r d) ->
        result l (repEnd sig lookupEntry Nothing g (RCoNew Zero [t]) d LeftEnd) == Just (TApp (TCon Zero) t, KType)
            && result r (repEnd sig lookupEntry Nothing g (RCoNew Zero [t]) d RightEnd) == Nothing
    Nothing -> False

acceptsCoEmpty :: Co -> Bool
acceptsCoEmpty c = case coSynth [] NoRoles [] c of
    Just _ -> True
    Nothing -> False

-- | The public checker rejects a malformed context. A raw derivation still tests each endpoint directly.
rawRejected :: foreach (sig :: Sig) -> WfSig sig -> foreach (g :: List Entry) (c :: RCo) -> RCoHas sig g c a b -> Results -> Bool
rawRejected sig ws g c d expected = case (rcoSynth sig (checkRolesOf sig ws) g c, rcoEnds sig g c d) of
    (Nothing, Is2 a b) -> Just (result a (repEnd sig lookupEntry (Just ws) g c d LeftEnd), result b (repEnd sig lookupEntry (Just ws) g c d RightEnd)) == expected
    _ -> False

badOrdinary :: foreach (sig :: Sig) -> WfSig sig -> Bool
badOrdinary sig ws = rawRejected sig ws [ETerm (TApp TMatchability TMatchability)] (RCoFunInst (RCoRefl (TArr ModeP TMatchability TMultMany (TApp TMatchability TMatchability) (TPrim PInt))) (EVar Zero)) (RCFunInst OrdinaryFun OrdinaryFun RCRefl (TyVar EHere)) (Just (Just ((TPrim PInt), KUnboxed IntRep), Just ((TPrim PInt), KUnboxed IntRep)))

badUnused :: foreach (sig :: Sig) -> WfSig sig -> Bool
badUnused sig ws = rawRejected sig ws [ECoerR (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (TApp TMatchability TMatchability)) TMatchability) (TAll ModeP (TTm (EMatch Unmatchable)) (KTy TMatchability) TMatchability)] (RCoInstK (RCoVar Zero) (TTm (EMatch Matchable))) (RCInstK (RCVar EHere) (KTm TyMatch Refl)) (Just (Just (TMatchability, KType), Just (TMatchability, KType)))

badUsed :: foreach (sig :: Sig) -> WfSig sig -> Bool
badUsed sig ws = rawRejected sig ws [ECoerR (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (TApp TMatchability TMatchability)) (TVar Zero)) (TAll ModeP (TTm (EMatch Unmatchable)) (KTy TMatchability) (TVar Zero))] (RCoInstK (RCoVar Zero) (TTm (EMatch Matchable))) (RCInstK (RCVar EHere) (KTm TyMatch Refl)) (Just (Nothing, Just ((TTm (EMatch Matchable)), KTy TMatchability)))

badIndex :: foreach (sig :: Sig) -> WfSig sig -> Bool
badIndex sig ws = rawRejected sig ws [EType (KTy (TPrim PChar)), ECoerR (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (TPrim PInt)) (TVar Zero)) (TAll ModeP (TTm (EMatch Unmatchable)) (KTy (TPrim PChar)) (TVar Zero))] (RCoInstK (RCoVar (Succ Zero)) (TVar Zero)) (RCInstK (RCVar (EThere EHere)) (KVarT EHere)) (Just (Nothing, Just ((TVar Zero), KTy (TPrim PChar))))

badRet :: foreach (sig :: Sig) -> WfSig sig -> Bool
badRet sig ws = rawRejected sig ws [ETerm (TPrim PChar), ECoerR (TPi ModeP Specified TMultMany (TPrim PInt) (TVar Zero)) (TPi ModeP Specified TMultMany (TPrim PChar) (TVar Zero))] (RCoInstR (RCoVar (Succ Zero)) (EVar Zero)) (RCInstR (RCVar (EThere EHere)) (TyVar EHere)) (Just (Nothing, Just ((TVar Zero), KTy (TPrim PChar))))

badCommon :: foreach (sig :: Sig) -> WfSig sig -> Bool
badCommon sig ws = rawRejected sig ws [ETerm (TPrim PChar), ECoerR (TPi ModeP Specified TMultMany (TPrim PInt) (TVar Zero)) (TPi ModeP Specified TMultMany (TPrim PChar) (TVar Zero))] (RCoFunInst (RCoVar (Succ Zero)) (EVar Zero)) (RCFunInst RetainedFun RetainedFun (RCVar (EThere EHere)) (TyVar EHere)) (Just (Nothing, Just ((TVar Zero), KTy (TPrim PChar))))

-- | Demand both endpoints of a call or reduction at the kind of a promoted Box.
reflectionControls :: [(String, Bool)]
reflectionControls =
    let one = Succ Zero
        sig = [MkDecl [] [MkCon [SField TMultMany TMatchability]], MkDecl [KTy (TCon Zero)] []]
        open = [EType (KTy TMatchability)]
        box e = ECon Zero Zero [] [TagTm] [] [] [e]
        reduct = box (EVar Zero)
        source ty = EApp (ELam ModeP TMultMany ty (box (EVar one))) (EMatch Matchable)
        step = CoStep (source TMatchability) reduct
        demand co = CoApp (CoRefl (TCon one)) co
        verifies g co = case coSynth sig NoRoles g (demand co) of
            Just (CoSynth _ _ (CApp _ _ l r)) -> kindSize l > 0 && kindSize r > 0
            Nothing -> False
     in [ ("a demanded beta reduct reflects an original type-bound field", verifies open step)
        , ("a nullary call reflects the type-bound field of its original constructor", verifies open (CoCall reduct []))
        , ("a declared promoted field rejects a type-bound variable of the wrong index type", not (verifies [EType (KTy (TCon Zero))] (CoCall reduct [])))
        , ("a typed reduct does not justify an ill-typed source", not (verifies open (CoStep (source (TCon Zero)) reduct)))
        , ("a demanded coercion rejects a reduct different from the actual step", not (verifies open (CoStep (source TMatchability) (box (EMatch Matchable)))))
        ]

-- | Unreflection accepts noncanonical type spellings exactly when they denote typed terms.
unreflectionControls :: [(String, Bool)]
unreflectionControls =
    let one = Succ Zero
        boxed = TCon Zero
        sig = [MkDecl [] [MkCon [SField TMultMany TMatchability]], MkDecl [KTy boxed] []]
        g = [EType (KTy TMatchability)]
        box f = TPro Zero Zero [] [f]
        argument t = CoCall (ELam ModeP TMultMany boxed (EVar Zero)) [CoRefl t]
        verifies co = case coSynth sig NoRoles g co of
            Just (CoSynth _ _ (CApp _ _ l r)) -> kindSize l > 0 && kindSize r > 0
            _ -> False
        demand t = verifies (CoApp (CoRefl (TCon one)) (argument t))
        spelling = box (TTm (EVar Zero))
     in [ ("a noncanonical embedded variable remains a typed unreflected constructor field", demand spelling)
        , ("the same field spelling is not itself a canonical promoted index", case checkKind sig NoRoles g spelling (KTy boxed) of Nothing -> True; _ -> False)
        , ("an ordinary type has no term typing when unreflected as a field", not (demand (box boxed)))
        ]

-- | A GADT alternative supplies a checked local equality between constructor applications.
projectedEntryTests :: [(String, Bool)]
projectedEntryTests = runProjections [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero), SField TMultMany (TCon Zero)]], MkDecl [KTy (TCon Zero)] []]

runProjections :: foreach (sig :: Sig) -> [(String, Bool)]
runProjections sig = case wfSig sig of
    Nothing -> [("local projection signature checks", False)]
    Just ws ->
        let one = Succ Zero
            leaf = TPro Zero Zero [] []
            node a b = TPro Zero one [] [a, b]
            nested = node leaf leaf
            box = TApp (TCon one)
            cr = checkRolesOf sig ws
            promoted = [ECoer (node nested leaf) (node leaf nested)]
            applied = [ECoer (box nested) (box leaf)]
            both g i = case coSynth sig cr g (CoApp (CoRefl (TCon one)) (CoNth i (CoSym (CoVar Zero)))) of
                Just (CoSynth a b _) -> Just (a, b)
                Nothing -> Nothing
         in [ ("a projected local promoted equality keeps its nested field and symmetry", both promoted Zero == Just (box leaf, box nested))
            , ("a projected local datatype application recovers the kind of its argument", both applied Zero == Just (box leaf, box nested))
            , ("local promoted projection rejects a field beyond the constructor's arity", both promoted (Succ one) == Nothing)
            ]
