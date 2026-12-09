{-# LANGUAGE DependentTypes #-}

-- | Raw syntax at declaration and local binder boundaries.
module DepScope (scopeTests) where

import DHCore.Dep.Check (CheckRoles (NoRoles), Stepped (..), Synth (..), apartDec, checkRCoClosed, coSynth, rcoSynth, stepOf, stepOfIn, stepPure, synth)
import DHCore.Dep.Family.Pattern (FamilyMode (..))
import DHCore.Dep.Force (derivSize)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Reduce as I
import DHCore.Dep.Indexed.Reduce.Lift (checkScopedCtx, liftStep)
import DHCore.Dep.Prim (PrimTy (..), UnliftedRep (WordRep))
import DHCore.Dep.Scoped (checkScopedTy, scopedTySize)
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Is (..), Sig, Slot (..))
import qualified DHCore.Dep.Syntax as R
import DHCore.Dep.Typing (Entry (..), lenCtx)
import DHCoreHost.Prim (intLit)
import Data.Maybe (isJust, isNothing)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import DepFiniteTyping (finiteTypingTests)

-- | Each accepted expression must project back to precisely its input.
roundTrip :: Nat -> Nat -> R.Expr -> Bool
roundTrip d n e = case I.elaborateE d n e of
    Just (I.ImageE (Is tree) Refl) -> I.forgetE tree == e
    Nothing -> False

-- | Reduce a binder through finite substitution and inspect its raw projection.
reducesTo :: R.Expr -> R.Expr -> Bool
reducesTo source expected = case I.elaborateE Zero Zero source of
    Just (I.ImageE (Is e) Refl) -> case I.reduceBinder e of
        Just (I.Reduced target _) -> I.forgetE target == expected
        Nothing -> False
    Nothing -> False

-- | Compare premise-free finite reduction against the premise-free raw step.
sameStep :: Nat -> Nat -> Sig -> Bool -> R.Expr -> Bool
sameStep d n sig moves source = case I.elaborateE d n source of
    Just (I.ImageE (Is e) Refl) -> case (I.reduce d n sig e, stepPure sig source) of
        (Just (I.Reduced target _), Just (Stepped raw _)) -> moves && I.forgetE target == raw
        (Nothing, Nothing) -> not moves
        _ -> False
    Nothing -> False

-- | Check the full contextual step relation (including coercion premises) in context @g@.
checkedStepIn :: Sig -> [Entry] -> Bool -> R.Expr -> Bool
checkedStepIn sig g moves source = isJust (stepOfIn sig NoRoles g source) == moves

-- | Recover the precise target supplied by a contextual step in a scoped context @g@.
liftsLocal :: [Entry] -> Sig -> R.Expr -> Bool
liftsLocal g sig source = case (checkScopedCtx g, I.elaborateE (lenCtx g) (lenCtx g) source) of
    (Just sc, Just (I.ImageE (Is e) Refl)) -> case stepOfIn sig NoRoles g source of
        Just (Stepped target st) -> case liftStep (lenCtx g) sig g Refl sc e target st of
            I.ImageE (Is result) Refl -> I.forgetE result == target
        Nothing -> False
    _ -> False

-- | Some well-scoped raw terms are stuck without being values.
finiteValue :: R.Expr -> Bool
finiteValue source = case I.elaborateE Zero Zero source of
    Just (I.ImageE (Is e) Refl) -> isJust (I.value [] e)
    Nothing -> False

-- | Direct coercion variables use the scope of their stored endpoints.
castVariableTests :: [(String, Bool)]
castVariableTests =
    [ ("nominal cast target crosses two newer binders", infer (deep ECoer) (R.ECast flag (R.CoVar 2)) == Just (R.TVar 3))
    , ("representational cast target crosses two newer binders", infer (deep ECoerR) (R.ECastR flag (R.RCoVar 2)) == Just (R.TVar 3))
    , ("a cast target may use an older coercion in a term index", infer [ECoer ty indexed, ECoer ty ty] (R.ECast flag (R.CoVar 0)) == Just (R.shiftTy Zero indexed))
    , ("nominal cast rejects a representational entry", isNothing (infer (deep ECoerR) (R.ECast flag (R.CoVar 2))))
    , ("representational cast rejects a nominal entry", isNothing (infer (deep ECoer) (R.ECastR flag (R.RCoVar 2))))
    , ("cast variable rejects a target free at its declaration", isNothing (infer [ECoer ty (R.TVar 0)] (R.ECast flag (R.CoVar 0))))
    , ("cast variable checks the source kind in a raw context", isNothing (infer [ETerm (R.TTm flag), ECoer (R.TTm flag) ty] (R.ECast (R.EVar 0) (R.CoVar 1))))
    , ("nominal primitive cast permits equal representations", infer (prim ECoer PWord PChar) (R.ECast (R.EVar 0) (R.CoVar 1)) == Just (R.TPrim PChar))
    , ("representational primitive cast permits equal representations", infer (prim ECoerR PWord PChar) (R.ECastR (R.EVar 0) (R.RCoVar 1)) == Just (R.TPrim PChar))
    , ("abstract unboxed variable rejected in a raw context", isNothing (infer [ETerm (R.TVar 1), ECoerR (R.TVar 0) (R.TPrim PChar), EType (R.KUnboxed WordRep)] (R.ECastR (R.EVar 0) (R.RCoVar 1))))
    , ("unused free entry invalidates the raw context", isNothing (infer [ETerm ty, ETerm (R.TVar 99), ECoer ty (R.TVar 0), EType R.KType] (R.ECast flag (R.CoVar 2))))
    , ("primitive cast variable rejects unequal representations", isNothing (infer (prim ECoerR PInt PChar) (R.ECastR (R.EVar 0) (R.RCoVar 1))))
    ]
  where
    ty = R.TMatchability
    flag = R.EMatch R.Matchable
    indexed = R.TApp (R.TCon 0) (R.TTm (R.ECast flag (R.CoVar 0)))
    deep entry = [ETerm ty, ETerm (R.TVar 1), entry ty (R.TVar 0), EType R.KType]
    prim entry a b = [ETerm (R.TPrim a), entry (R.TPrim a) (R.TPrim b)]
    infer g e = case synth [MkDecl [R.KTy ty] []] NoRoles g e of
        Just (Synth result proof) | derivSize proof > 0 -> Just result
        _ -> Nothing

-- | Scope tests for local binders and declaration parameters.
scopeTests :: [(String, Bool)]
scopeTests =
    castVariableTests
        ++ finiteTypingTests
        ++ [
               ( "last finite type position"
               , case checkScopedTy Zero (Succ (Succ Zero)) (R.TVar (Succ Zero)) of
                    Just tree -> scopedTySize tree > 0
                    Nothing -> False
               )
           , ("reject a free index in closed reflexive role evidence", isNothing (checkRCoClosed [] (R.RCoRefl (R.TVar Zero))))
           , ("finite application steps its function", reducesTo (R.EApp lazyFlag flag) (R.EApp flag flag))
           , ("finite package steps its payload", reducesTo (R.EPack R.TMatchability R.TMatchability lazyFlag) (R.EPack R.TMatchability R.TMatchability flag))
           , ("finite case steps its scrutinee", reducesTo (R.ECaseMatch lazyFlag R.TMatchability flag other) (R.ECaseMatch flag R.TMatchability flag other))
           , ("finite retained case extends its scrutinee evidence", reducesTo (R.ECaseR R.TMultMany R.TMatchability lazyFlag refl R.TMatchability []) (R.ECaseR R.TMultMany R.TMatchability flag (R.CoTrans refl (R.CoStep lazyFlag flag)) R.TMatchability []))
           , ("finite case selects a cast flag", reducesTo (R.ECaseMatch (R.ECastR other (R.RCoRefl R.TMatchability)) R.TMatchability flag other) other)
           , ("finite nominal evidence beta reaches its body", reducesTo (R.ECoApp (R.ECoLam R.TMatchability R.TMatchability flag) (R.CoRefl R.TMatchability)) flag)
           , ("finite representational evidence beta reaches its body", reducesTo (R.ECoAppR (R.ECoLamR R.TMatchability R.TMatchability flag) (R.RCoRefl R.TMatchability)) flag)
           , ("contextual constructor observes the first pending strict field cast", checkedStep (con [R.TagTm, R.TagPrim, R.TagPrim] [lazyFlag, R.ECastR literal repInt, lazyFlag]))
           , ("contextual strict field rejects a bogus coercion on a primitive literal", checkedStuck (con [R.TagTm, R.TagPrim, R.TagPrim] [lazyFlag, R.ECastR literal rep, lazyFlag]))
           , ("finite constructor steps a computation in a strict field", step (con [R.TagTy, R.TagPrim] [lazyFlag]))
           , ("finite constructor leaves a lazy field alone", stuck (con [R.TagTm] [lazyFlag]))
           , ("finite constructor with a missing strict field is stuck", stuck (con [R.TagPrim] []))
           , ("finite ordinary arm applies all telescope slot forms", step (R.ECase R.TMultMany telescope R.TMatchability [flag]))
           , ("finite retained arm applies a thunk for a strict field", step (R.ECaseR R.TMultMany R.TMatchability (con [R.TagPrim] [literal]) refl R.TMatchability [flag]))
           , ("finite retained arm steps a strict scrutinee first", step (R.ECaseR R.TMultMany R.TMatchability (con [R.TagPrim] [lazyFlag]) refl R.TMatchability [flag]))
           , ("finite case with an absent alternative is stuck", stuck (R.ECase R.TMultMany (con [] []) R.TMatchability []))
           , ("finite retained case rejects an existential spine", stuck (R.ECaseR R.TMultMany R.TMatchability telescope refl R.TMatchability [flag]))
           , ("finite literal arm substitutes its observed scrutinee", step (R.ECaseLit literal R.TMatchability [intLit 1] [R.EVar Zero] other))
           , ("contextual literal default unwraps a well-typed observed cast", checkedStep (R.ECaseLit (R.ECastR literal repInt) R.TMatchability [intLit 2] [other] (R.EVar Zero)))
           , ("contextual literal default rejects a bogus cast on a literal", checkedStuck (R.ECaseLit (R.ECastR literal rep) R.TMatchability [intLit 2] [other] (R.EVar Zero)))
           , ("contextual nominal constructor push transports all slot roles", checkedStepIn sigTelescope [] True (R.ECast telescope targetNom))
           , ("contextual representational constructor push transports all slot roles", checkedStepIn sigTelescope [] True (R.ECastR telescope (R.RCoSub targetNom)))
           , ("contextual nominal cast retains an opaque constructor target", checkedStepIn sigOpaque [] True (R.ECast telescope (R.CoRefl (R.TFam (Succ Zero) []))))
           , ("contextual cast retains distinct constructor heads", checkedStuck (R.ECastR telescope (R.RCoRefl (R.TCon (Succ Zero)))))
           , ("contextual nominal cast merges a distinct-head representational value", checkedStep (R.ECast (R.ECastR telescope (R.RCoRefl (R.TCon (Succ Zero)))) refl))
           , ("contextual nominal cast merges an opaque-head representational value", checkedStep (R.ECast (R.ECastR telescope (R.RCoRefl (R.TFam Zero []))) refl))
           , ("contextual constructor push rejects an untyped target head", checkedStuck (R.ECast telescope refl))
           , ("contextual nominal push steps in an inconsistent coercion context", checkedStepIn [MkDecl [] [MkCon []], MkNewDecl [] (R.TCon Zero)] [ECoer (R.TCon Zero) (R.TCon (Succ Zero))] True (R.ECast (R.ECon Zero Zero [] [] [] [] []) (R.CoTrans (R.CoVar Zero) (R.CoSym (R.CoVar Zero)))))
           , ("finite lexical opening suspends the original package", step (R.EUnpack R.TMultMany (schema R.KType) (R.EPack (schema R.KType) R.TMatchability lazyFlag) R.TMatchability (R.EVar Zero)))
           , ("finite lexical opening rejects a reifiable witness", stuck (R.EUnpack R.TMultMany (schema (R.KTy R.TMatchability)) flag R.TMatchability (R.EVar Zero)))
           , ("finite private witness cannot be an unboxed value", stuck (R.EUnpack R.TMultMany (schema (R.KUnboxed R.WordRep)) flag R.TMatchability (R.EVar Zero)))
           , ("finite lexical opening preserves a function-kind witness", step (R.EUnpack R.TMultMany (schema hk) (R.EPack (schema hk) R.TMatchability flag) R.TMatchability (R.EVar Zero)))
           , ("finite private field replays the transported function-kind witness", step (R.EPrivateField (schema hk) other (R.ECastR (R.EPack (schema hk) R.TMatchability flag) rep)))
           , ("finite private field rejects mismatched witness kind tags", stuck (R.EPrivateField (schema hk) other (R.ECastR (R.EPack (schema R.KType) R.TMatchability flag) rep)))
           , ("finite private field steps the current package", step (R.EPrivateField (schema R.KType) other (R.EPack (schema R.KType) R.TMatchability lazyFlag)))
           , ("finite private field replays the original witness", step (R.EPrivateField (schema R.KType) other (R.EPack (schema R.KType) R.TMatchability flag)))
           , ("finite private field transports a cast package", step (R.EPrivateField (schema R.KType) other (R.ECastR (R.EPack (schema R.KType) R.TMatchability flag) rep)))
           , ("finite observed case substitutes the witness and suspended field", step (observed terminal))
           , ("finite observed case transports a cast witness", step (observed (R.ECastR terminal rep)))
           , ("finite observed case advances its current occurrence", step (observed pending))
           , ("finite observed field releases its own value", step (R.EObservedField observedSchema terminal terminal))
           , ("finite observed field transports its own cast", step (R.EObservedField observedSchema (R.ECastR terminal rep) (R.ECastR terminal rep)))
           , ("finite observed field advances its own occurrence", step (R.EObservedField observedSchema pending terminal))
           , ("finite observed case alternatives have two private binders", not (roundTrip Zero Zero (R.EObservedCase R.TMatchability flag flag R.TMatchability [R.EVar (Succ (Succ Zero))])))
           , ("finite nested opening substitutes beneath the inner witness", step (nestedDemand (R.EPack (schema R.KType) R.TMatchability flag)))
           , ("finite nested opening transports through the outer cast", step (nestedDemand (R.ECastR (R.EPack (schema R.KType) R.TMatchability flag) rep)))
           , ("finite nested opening advances only the demanded package", step (nestedDemand (R.EPack (schema R.KType) R.TMatchability lazyFlag)))
           , ("finite nested case arms reject a third private binder", not (roundTrip Zero Zero (R.EUnpackNested (schema R.KType) flag R.TMatchability [R.EVar (Succ (Succ Zero))])))
           , ("finite existential demand waits for the payload", step (demand R.KType (R.EPack (schema R.KType) R.TMatchability lazyFlag)))
           , ("finite existential demand substitutes the observable witness", step (demand R.KType (R.EPack (schema R.KType) R.TMatchability flag)))
           , ("finite cast package opens at a lifted kind", step (castDemand R.KType))
           , ("finite cast package opens at an indexed kind", step (castDemand (R.KTy R.TMatchability)))
           , ("finite cast package opens at a function kind", step (castDemand (R.KFun R.unmatchableTy R.KType R.KType)))
           , ("finite cast package opens at an unboxed kind", step (castDemand (R.KUnboxed R.IntRep)))
           , ("finite cast package rejects mismatched witness kind tags", stuck (demand (R.KTy R.TMatchability) (R.ECastR (R.EPack (schema R.KType) R.TMatchability flag) rep)))
           , ("finite representational cast merges a cast package value", step (R.ECastR (R.ECastR (R.EPack R.TMatchability R.TMatchability flag) rep) rep))
           , ("finite cast checks a nested package for a value", step (R.ECast (R.EPack R.TMatchability R.TMatchability telescope) refl))
           , ("finite lambda push preserves retained arguments", step (R.EApp (R.ECastR (R.ELamR R.ModeP R.Required R.TMultMany R.TMatchability flag) rep) other))
           , ("contextual type-lambda push casts the argument at a term kind", checkedStep (R.ETApp (R.ECastR (R.ETLam R.ModeP (R.KTy R.TMatchability) flag) repAllK) (R.TTm other)))
           , ("contextual type-lambda push rejects a bogus non-forall coercion", checkedStuck (R.ETApp (R.ECastR (R.ETLam R.ModeP (R.KTy R.TMatchability) flag) rep) (R.TTm other)))
           , ("contextual type-lambda push preserves an unsupported unboxed binder", checkedStuck (R.ETApp (R.ECastR (R.ETLam R.ModeP (R.KUnboxed R.IntRep) flag) rep) R.TMatchability))
           , ("finite coercion-lambda push preserves nominal evidence", step (R.ECoApp (R.ECastR (R.ECoLam R.TMatchability R.TMatchability flag) rep) refl))
           , ("finite coercion-lambda push preserves representational evidence", step (R.ECoAppR (R.ECastR (R.ECoLamR R.TMatchability R.TMatchability flag) rep) rep))
           , ("contextual constructor pushes signature-derived parameters", checkedStepIn sigNew [] True (R.ECastR telescope (R.RCoNew (Succ Zero) [])))
           , ("contextual constructor keeps open arguments in their source telescope", checkedStepIn sigTelescope [EType R.KType] True (R.ECast telescope (R.CoRefl (R.TApp (R.TCon Zero) (R.TVar Zero)))))
           , ("premise-free raw cast on an out-of-scope input still steps", isJust (stepPure [] (R.ECast flag (R.CoRefl (R.TVar Zero)))))
           , ("contextual cast on an out-of-scope input is rejected", isNothing (stepOf [] NoRoles (R.ECast flag (R.CoRefl (R.TVar Zero)))))
           , ("finite representational lambda values have no step", finiteValue (R.ECastR (R.ELam R.ModeP R.TMultMany R.TMatchability flag) rep) && stuck (R.ECastR (R.ELam R.ModeP R.TMultMany R.TMatchability flag) rep))
           , ("finite cast package stores only a value", finiteValue (R.ECastR (R.EPack R.TMatchability R.TMatchability flag) rep) && not (finiteValue (R.ECastR (R.EPack R.TMatchability R.TMatchability lazyFlag) rep)))
           , ("a missing strict field is neither a value nor a step", not (finiteValue (con [R.TagPrim] [])) && stuck (con [R.TagPrim] []))
           , ("every closed strict-field step has a finite target", liftsLocal [] [] (R.ECaseR R.TMultMany R.TMatchability (con [R.TagPrim] [lazyFlag]) refl R.TMatchability [flag]))
           , ("contextual cast evidence stays finite under an open local assumption", liftsLocal [ECoer R.TMatchability R.TMatchability, EType R.KType] [] (R.ECast (R.ECastR telescope (R.RCoRefl (R.TFam Zero [R.TVar (Succ Zero)]))) (R.CoVar Zero)))
           , ("contextual signature endpoint arguments have a finite image", liftsLocal [] sigNew (R.ECastR telescope (R.RCoNew (Succ Zero) [])))
           , ("matchability apartness rejects identical flags", isNothing (apartDec R.matchableTy R.matchableTy))
           , ("matchability apartness rejects an open variable", isNothing (apartDec R.matchableTy (R.TVar Zero)))
           , ("matchability apartness rejects computed metadata", isNothing (apartDec (arrow (R.TTm lazyFlag)) (arrow R.unmatchableTy)))
           , ("ordinary arrows with equal flags stay compatible", isNothing (apartDec (arrow R.matchableTy) (arrow R.matchableTy)))
           , ("representational assumptions cannot refute flag equality", isNothing (coSynth [] NoRoles [ECoerR R.matchableTy R.unmatchableTy] (R.CoVar Zero)))
           , ("nominal reflexivity checks the scope of its entire operand", isNothing (coSynth [] NoRoles [] (R.CoRefl rawType)))
           , ("representational reflexivity checks the scope of its entire operand", isNothing (rcoSynth [] NoRoles [] (R.RCoRefl rawType)))
           , ("nominal coercion refers to the last local assumption", isJust (coSynth [] NoRoles [ETerm R.TMatchability, ECoer R.TMatchability R.TMatchability] (R.CoVar (Succ Zero))))
           , ("representational coercion rejects a nominal assumption at a valid position", isNothing (rcoSynth [] NoRoles [ECoer R.TMatchability R.TMatchability] (R.RCoVar Zero)))
           , ("reject type position at its bound", isNothing (checkScopedTy Zero (Succ Zero) (R.TVar (Succ Zero))))
           , ("reject declaration coercion inside reflexivity", isNothing (I.elaborateCo Zero (Succ Zero) (R.CoRefl rawType)))
           , ("allow local coercion under a declaration binder", roundTrip Zero (Succ Zero) (R.ETLam R.ModeP R.KType rawApp))
           , ("reject coercion referring past a local binder", isNothing (I.elaborateE Zero (Succ Zero) (R.ETLam R.ModeP R.KType (R.ECoApp (R.EVar Zero) (R.CoVar (Succ Zero))))))
           , ("representational assumption under its binder", roundTrip Zero (Succ Zero) (R.ECoLamR R.TMatchability R.TMatchability (R.ECoAppR (R.EVar (Succ Zero)) (R.RCoVar Zero))))
           , ("representational assumption cannot refer to a declaration parameter", isNothing (I.elaborateRCo Zero (Succ Zero) (R.RCoVar Zero)))
           , ("representational index at the coercion bound", isNothing (I.elaborateRCo (Succ Zero) (Succ (Succ Zero)) (R.RCoVar (Succ Zero))))
           , ("two binders in an unpack body", roundTrip Zero Zero (R.EUnpackPack R.TMultMany R.TMatchability R.TMatchability flag (R.EVar (Succ Zero))))
           , ("unpack metadata remains in the outer scope", isNothing (I.elaborateE Zero Zero (R.EUnpackPack R.TMultMany (R.TVar Zero) R.TMatchability flag (R.EVar (Succ Zero)))))
           , ("literal branches bind the observed scrutinee", roundTrip Zero Zero (R.ECaseLit flag R.TMatchability [] [R.EVar Zero] (R.EVar Zero)))
           , ("literal result annotation remains in the outer scope", isNothing (I.elaborateE Zero Zero (R.ECaseLit flag (R.TVar Zero) [] [] (R.EVar Zero))))
           ]
  where
    step = sameStep Zero Zero [] True
    stuck = sameStep Zero Zero [] False
    checkedStep = checkedStepIn [] [] True
    checkedStuck = checkedStepIn [] [] False
    sigNew = [MkDecl [R.KType] [], MkNewDecl [] (R.TApp (R.TCon Zero) R.TMatchability)]
    sigTelescope =
        [ MkDecl
            [R.KType]
            [ MkCon
                [ SEx R.KType
                , SEx (R.KTy R.TMatchability)
                , SEx hk
                , SEq (MkEqn R.TMatchability R.TMatchability)
                , SEqR (MkEqn R.TMatchability R.TMatchability)
                , SEqR (MkEqn R.TMatchability R.TMatchability)
                , SField R.TMultMany R.TMatchability
                , SPrimField PInt
                , SField R.TMultMany R.TMatchability
                ]
            ]
        ]
    sigOpaque = sigTelescope ++ [MkFamilyDecl [] ClosedEquations []]
    observedSchema = schema (R.KTy R.TMatchability)
    terminal = R.EPack observedSchema (R.TTm flag) flag
    pending = R.EPack observedSchema (R.TTm flag) lazyFlag
    observed current = R.EObservedCase observedSchema pending current R.TMatchability [R.EVar Zero, R.ETy (R.TVar (Succ Zero))]
    nestedDemand p = R.EUnpackNested (schema R.KType) p R.TMatchability [R.ETy (R.TVar (Succ Zero)), R.ETy (R.TVar Zero)]
    hk = R.KFun R.unmatchableTy R.KType R.KType
    schema k = R.TExists R.ExplicitExists k R.TMatchability
    demand k pkg = R.EUnpackCase (schema k) pkg R.TMatchability [R.ETy (R.TVar Zero)]
    castDemand k = demand k (R.ECastR (R.EPack (schema k) R.TMatchability flag) rep)
    literal = R.ELit (intLit 1)
    con ord = R.ECon Zero Zero [] ord [] []
    telescope = R.ECon Zero Zero [] [R.TagTy, R.TagTyK, R.TagTyArr, R.TagCo, R.TagCo, R.TagCo, R.TagTm, R.TagPrim, R.TagTm] [R.TMatchability, R.TTm flag, R.TMatchability] [R.RANom refl, R.RARep rep, R.RAPhant R.TMatchability R.TMatchability] [other, literal, lazyFlag]
    targetNom = R.CoRefl (R.TApp (R.TCon Zero) R.TMatchability)
    rep = R.RCoRefl R.TMatchability
    repInt = R.RCoRefl (R.TPrim PInt)
    repAllK = R.RCoRefl (R.TAll R.ModeP R.unmatchableTy (R.KTy R.TMatchability) R.TMatchability)
    arrow mf = R.TArr R.ModeP mf R.TMultMany R.TMatchability R.TMatchability
    refl = R.CoRefl R.TMatchability
    other = R.EMatch R.Unmatchable
    lazyFlag = R.ELet R.TMultMany R.TMatchability flag (R.EVar Zero)
    flag = R.EMatch R.Matchable
    rawApp = R.ECoApp (R.EVar Zero) (R.CoVar Zero)
    rawType = R.TTm rawApp
