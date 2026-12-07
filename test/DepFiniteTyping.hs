{-# LANGUAGE DependentTypes #-}

-- | Finite typing, structural rules, and scope-preserving evaluation.
module DepFiniteTyping (finiteTypingTests) where

import DHCore.Dep.Check (CheckRoles (NoRoles), InferredIn (..), checkIn, extendTermContext, synthIn, synthInContext)
import qualified DHCore.Dep.Context as RC
import qualified DHCore.Dep.EraseThm as E
import DHCore.Dep.Force (derivSize)
import qualified DHCore.Dep.Indexed as I
import qualified DHCore.Dep.Indexed.Context as C
import qualified DHCore.Dep.Indexed.Context.Action as A
import qualified DHCore.Dep.Indexed.Erasure as IE
import qualified DHCore.Dep.Indexed.Params as P
import qualified DHCore.Dep.Indexed.Reflect as F
import qualified DHCore.Dep.Indexed.Typing as T
import DHCore.Dep.LocalContext (WfCtx (EmptyCtx))
import DHCore.Dep.Prim (PrimTy (PInt))
import DHCore.Dep.Run (FiniteResult (..), evalFinite)
import DHCore.Dep.Sig (Is (..))
import qualified DHCore.Dep.Subst as Raw
import qualified DHCore.Dep.Syntax as R
import qualified DHCore.Dep.Typing as Raw
import Data.Fin.Dependent (Fin (..))
import Data.Maybe (isNothing)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

finiteTypingTests :: [(String, Bool)]
finiteTypingTests =
    [ ("finite lookup weakens annotations from the declaration site", lookupDepends)
    , ("finite inference returns a type in the input telescope", inferLocal)
    , ("a checked telescope accepts a lifted variable", storedType I.TMatchability == Just R.TMatchability)
    , ("a checked telescope accepts an unboxed variable", storedType (I.TPrim PInt) == Just (R.TPrim PInt))
    , ("an ill-kinded assumption cannot extend a checked telescope", isNothing (storedType (I.TApp I.TMatchability I.TMatchability)))
    , ("finite checking refuses a coercion variable as a term", isNothing (checkIn [] NoRoles (C.Extend (C.NominalVar I.TMatchability I.TMatchability) C.Empty) (I.EVar FZ) I.TMatchability))
    , ("finite weakening preserves a typing derivation", weakened)
    , ("finite substitution instantiates both the term and its derivation", substituted)
    , ("finite insertion crosses a dependent annotation", nestedInsertion)
    , ("finite substitution crosses a newer entry", nestedSubstitution)
    , ("finite evaluation preserves scope and type across a retained case choice", evaluated)
    , ("finite evaluation with zero fuel retains its input", exhausted)
    , ("finite forward and converse simulations retain the runtime result", finiteSimulation)
    , ("declaration substitution keeps an inner nominal variable", nominalLocal)
    , ("declaration substitution closes an outer representational variable", repOutside)
    , ("declaration substitution uses a closed type for a missing parameter", missingParam)
    , ("declaration substitution projects arguments with their original order", reversed)
    ]

lookupDepends :: Bool
lookupDepends = case C.lookupEntry (C.Extend (C.TermVar (I.TVar FZ)) (C.Extend (C.TypeVar I.KType) C.Empty)) FZ of
    C.Found (Is en) _ -> C.forgetEntry en == Raw.ETerm (R.TVar (Succ Zero))

inferLocal :: Bool
inferLocal = case synthIn [] NoRoles (C.Extend (C.TermVar I.TMatchability) C.Empty) (I.EVar FZ) of
    Just (InferredIn (Is t) d) -> I.forgetTy t == R.TMatchability && derivSize d > 0
    Nothing -> False

weakened :: Bool
weakened = derivSize (T.weakenTyping [] FZ C.Empty (C.Extend (C.TypeVar I.KType) C.Empty) (I.EMatch R.Matchable) I.TMatchability A.InsertHere Raw.TyMatch) > 0

substituted :: Bool
substituted = case F.unitAt of
    F.UnitAt u Refl ->
        derivSize (T.substituteTyping [] FZ (C.Extend (C.TermVar I.TMatchability) C.Empty) C.Empty (I.RANom (I.CoRefl u)) (I.EMatch R.Matchable) (I.EVar FZ) I.TMatchability (A.ReplaceHere (Is (C.TermVar I.TMatchability)) (Raw.HitTerm (Is (R.EMatch R.Matchable)) Raw.TyMatch)) (Raw.TyVar Raw.EHere)) > 0

evaluated :: Bool
evaluated = case synthIn [] NoRoles C.Empty program of
    Just (InferredIn (Is ty) typing) -> case evalFinite [] Raw.WfDeclsNil (Succ (Succ (Succ Zero))) program ty typing of
        FiniteValue (Is v) _ _ proof -> I.forgetE v == R.EMatch R.Unmatchable && derivSize proof > 0
        FiniteLimit{} -> False
    Nothing -> False
  where
    program :: I.Expr (C.Local Zero)
    program = I.ECaseMatch (I.ELet I.TMultMany I.TMatchability (I.EMatch R.Matchable) (I.EVar FZ)) I.TMatchability (I.EMatch R.Unmatchable) (I.EMatch R.Matchable)

exhausted :: Bool
exhausted = case evalFinite [] Raw.WfDeclsNil Zero (I.EMatch R.Matchable) I.TMatchability Raw.TyMatch of
    FiniteLimit (Is e) _ d -> I.forgetE e == R.EMatch R.Matchable && derivSize d > 0
    FiniteValue{} -> False

nominalLocal :: Bool
nominalLocal = case P.instantiateCo (Succ Zero) (P.Under P.Root) ([] :: [I.Ty (I.Bounds (Succ Zero) (Succ Zero))]) (R.CoVar Zero) of
    I.ImageCo (Is co) Refl -> I.forgetCo co == R.CoVar Zero

repOutside :: Bool
repOutside = case P.instantiateRCo Zero P.Root ([] :: [I.Ty (I.Bounds Zero (Succ Zero))]) (R.RCoVar Zero) of
    I.ImageRCo (Is co) Refl -> I.forgetRCo co == R.RCoSub (R.CoRefl R.unitBody)

missingParam :: Bool
missingParam = case P.instantiateTy Zero P.Root ([] :: [I.Ty (I.Bounds Zero Zero)]) (R.TVar (Succ Zero)) of
    I.ImageTy (Is t) Refl -> I.forgetTy t == R.unitBody

reversed :: Bool
reversed = case P.reverseArguments ([I.TMatchability, I.TCon Zero] :: [I.Ty (I.Bounds Zero Zero)]) of
    I.ImageTys (Is ts) Refl -> I.forgetTys ts == [R.TCon Zero, R.TMatchability]

finiteSimulation :: Bool
finiteSimulation = case synthIn [] NoRoles C.Empty program of
    Just (InferredIn (Is ty) typing) ->
        case evalFinite [] Raw.WfDeclsNil (Succ (Succ Zero)) program ty typing of
            FiniteValue (Is result) steps _ _ ->
                case IE.eraseFiniteSteps [] Raw.WfDeclsNil program ty result typing steps of
                    runtime@(E.StarStep _ E.StarRefl) -> case IE.reflectFiniteSteps [] Raw.WfDeclsNil program ty typing runtime of
                        IE.Reflected (Is observed) _ _ proof -> I.forgetE observed == R.EMatch R.Matchable && derivSize proof > 0
                    _ -> False
            FiniteLimit{} -> False
    Nothing -> False
  where
    program :: I.Expr (C.Local Zero)
    program = I.ELet I.TMultMany I.TMatchability (I.EMatch R.Matchable) (I.EVar FZ)

nestedInsertion :: Bool
nestedInsertion = insertBelow (C.TermVar (I.TVar FZ))
  where
    insertBelow :: C.Entry (Succ Zero) -> Bool
    insertBelow en = case A.forgetInsertion (A.InsertUnder (Is FZ) (Is en) (A.InsertHere :: A.Insertion FZ (C.Extend (C.TypeVar I.KType) C.Empty) (C.Extend (C.TermVar I.TMatchability) (C.Extend (C.TypeVar I.KType) C.Empty)) (Raw.ETerm R.TMatchability))) of
        RC.InsS RC.InsZ -> C.forgetEntry (C.weakenEntry FZ en) == Raw.ETerm (R.TVar (Succ Zero))

nestedSubstitution :: Bool
nestedSubstitution = case F.unitAt of
    F.UnitAt u Refl -> case A.forgetSubstitution [] (A.ReplaceUnder (Is FZ) (Is (C.TermVar I.TMatchability)) (Is C.Empty) (Is (I.RANom (I.CoRefl u))) (Is (I.EMatch R.Matchable)) (A.ReplaceHere (Is (C.TermVar I.TMatchability)) (Raw.HitTerm (Is (R.EMatch R.Matchable)) Raw.TyMatch))) of
        Raw.SS _ _ (Raw.SZ _ _) -> True

-- | Demand the stored assumption through the same finite variable lookup as the importer.
storedType :: foreach (t :: I.Ty (C.Local Zero)) -> Maybe R.Ty
storedType t = case extendTermContext [] NoRoles C.Empty EmptyCtx t of
    Nothing -> Nothing
    Just wg -> case synthInContext [] NoRoles (C.Extend (C.TermVar t) C.Empty) wg (I.EVar FZ) of
        Just (InferredIn (Is a) d) | derivSize d > 0 -> Just (I.forgetTy a)
        _ -> Nothing
