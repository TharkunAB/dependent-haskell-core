{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Values and steps of an open body under suspended existential packages.
module DHCore.Dep.ScopedSelector.Closing (closeFrames (..), closeValue (..), substStep (..), closeStep (..), reflectClose (..)) where

import DHCore.Arith (LE (..))
import DHCore.Dep.EraseThm.RuntimeLemmas (substSubstRTerm)
import DHCore.Dep.EraseThm.Step
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Sig (Is (..), Lookup (..), lookupVal)
import DHCore.Dep.Step (Value)
import DHCore.Dep.StrictFields
import DHCore.Dep.Syntax (Expr, SlotTag (..))
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (..))
import GHC.List (List)

substReady :: foreach (c :: Nat) (s :: RTerm) (es :: List RTerm) -> FieldsReady RLit ord es -> FieldsReady RLit ord (substRTerms c s es)
substReady _ _ _ ReadyEnd = ReadyEnd
substReady c s es (ReadyErased tag rest) = ReadyErased tag (substReady c s es rest)
substReady c s (_ : es) (ReadyLazy tag rest) = ReadyLazy tag (substReady c s es rest)
substReady c s (RLit _ : es) (ReadyPrim rest) = ReadyPrim (substReady c s es rest)

substAt :: foreach (c :: Nat) (s :: RTerm) (xs :: List RTerm) -> Lookup xs i x -> Lookup (substRTerms c s xs) i (substRTerm c s x)
substAt _ _ [] hit = case hit of {}
substAt _ _ (_ : _) LHere = LHere
substAt c s (_ : xs) (LThere h) = LThere (substAt c s xs h)

substBranch ::
    foreach (c :: Nat) (s :: RTerm) (m :: Maybe Nat) (xs :: List RTerm) (def :: RTerm) ->
    substRTerm c s (branchAt m xs def) :~: branchAt m (substRTerms c s xs) (substRTerm c s def)
substBranch _ _ Nothing _ _ = Refl
substBranch _ _ (Just _) [] _ = Refl
substBranch c s (Just i) (_ : xs) def = case i of
    Zero -> Refl
    Succ j -> substBranch c s (Just j) xs def

substApply ::
    foreach (c :: Nat) (s :: RTerm) (ord :: List SlotTag) (alt :: RTerm) (es :: List RTerm) ->
    FieldsReady RLit ord es -> substRTerm c s (rApplyOrd ord alt es) :~: rApplyOrd ord (substRTerm c s alt) (substRTerms c s es)
substApply _ _ [] _ _ ReadyEnd = Refl
substApply c s (tag : ord) a es (ReadyErased t rest) = case t of
    EraseTy -> substApply c s ord (RUnbox a) es rest
    EraseTyK -> substApply c s ord (RUnbox a) es rest
    EraseTyArr -> substApply c s ord (RUnbox a) es rest
    EraseCo -> substApply c s ord (RCoApp a) es rest
substApply c s (_ : ord) a (e : es) (ReadyLazy t rest) = case t of
    LazyTm -> substApply c s ord (RApp a e) es rest
substApply c s (_ : ord) a (RLit l : es) (ReadyPrim rest) = substApply c s ord (RApp a (RLam (RLit l))) es rest

-- | A runtime step is stable under substitution of any runtime term.
substStep :: foreach (c :: Nat) (s :: RTerm) (e :: RTerm) -> RStep e e' -> RStep (substRTerm c s e) (substRTerm c s e')
substStep c s (RApp (RLam b) a) RSBeta = case substSubstRTerm Zero c LEZero s a b of Refl -> RSBeta
substStep c s (RUnbox (RBox b)) RSUnbox = case substSubstRTerm Zero c LEZero s RAbsurd b of Refl -> RSUnbox
substStep c s (RCoApp (RCoLam b)) RSCoBeta = case substSubstRTerm Zero c LEZero s RAbsurd b of Refl -> RSCoBeta
substStep c s (RApp f _) (RSAppL st) = RSAppL (substStep c s f st)
substStep c s (RUnbox f) (RSUnboxCong st) = RSUnboxCong (substStep c s f st)
substStep c s (RCoApp f) (RSCoAppCong st) = RSCoAppCong (substStep c s f st)
substStep c s (RCase e _) (RSCaseScrut st) = RSCaseScrut (substStep c s e st)
substStep c s (RCaseR e _) (RSCaseRScrut st) = RSCaseRScrut (substStep c s e st)
substStep c s (RCase (RCon _ _ ord es) arms) (RSCase ready hit) = case lookupVal arms hit of
    Is a -> case substApply c s ord a es ready of Refl -> RSCase (substReady c s es ready) (substAt c s arms hit)
substStep c s (RCaseR (RCon _ _ ord es) arms) (RSCaseR ready hit) = case lookupVal arms hit of
    Is a -> case substApply c s ord a es ready of Refl -> RSCaseR (substReady c s es ready) (substAt c s arms hit)
substStep c s (RIntAdd _ a _) (RSIntAddLeft st) = RSIntAddLeft (substStep c s a st)
substStep c s (RIntAdd _ _ b) (RSIntAddRight st) = RSIntAddRight (substStep c s b st)
substStep _ _ (RIntAdd _ (RLit _) (RLit _)) RSIntAddValues = RSIntAddValues
substStep c s (RCaseLit e _ _ _) (RSCaseLitScrut st) = RSCaseLitScrut (substStep c s e st)
substStep c s (RCaseLit (RLit l) keys arms def) RSLitCase =
    case substSubstRTerm Zero c LEZero s (RLit l) (branchAt (findLit l keys) arms def) of
        Refl -> case substBranch (Succ c) (shiftRTerm Zero s) (findLit l keys) arms def of Refl -> RSLitCase
substStep c s (RLet a b) RSLet = case substSubstRTerm Zero c LEZero s a b of Refl -> RSLet
substStep c s (RFix b) RSFix = case substSubstRTerm Zero c LEZero s (RFix b) b of Refl -> RSFix
substStep c s (RCon _ _ _ es) (RSConField st) = RSConField (substField c s es st)

substField ::
    foreach (c :: Nat) (s :: RTerm) (es :: List RTerm) ->
    FieldStep RLit RStep ord es fs -> FieldStep RLit RStep ord (substRTerms c s es) (substRTerms c s fs)
substField c s (e : _) (FieldHere st) = FieldHere (substStep c s e st)
substField c s (RLit _ : es) (FieldPastPrim st) = FieldPastPrim (substField c s es st)
substField c s (_ : es) (FieldPastLazy tag st) = FieldPastLazy tag (substField c s es st)
substField c s es (FieldPastErased tag st) = FieldPastErased tag (substField c s es st)

-- | Close packages from the innermost binder pair to the outermost pair.
closeFrames :: List Expr -> RTerm -> RTerm
closeFrames [] body = body
closeFrames (p : ps) body = closeFrames ps (substRTerm Zero (eraseTerm p) (substRTerm (Succ Zero) RAbsurd body))

-- | Substitution preserves a runtime value for every replacement, even a diverging one.
substValue :: foreach (c :: Nat) (s :: RTerm) (e :: RTerm) -> RValue e -> RValue (substRTerm c s e)
substValue _ _ (RLam _) RVLam = RVLam
substValue _ _ (RBox _) RVBox = RVBox
substValue _ _ (RCoLam _) RVCoLam = RVCoLam
substValue _ _ (RLit _) RVLit = RVLit
substValue c s (RCon _ _ _ xs) (RVCon ready) = RVCon (substReady c s xs ready)

-- | Closing each frame preserves the value of the body.
closeRuntimeValue :: foreach (ps :: List Expr) (body :: RTerm) -> RValue body -> RValue (closeFrames ps body)
closeRuntimeValue [] _ v = v
closeRuntimeValue (p : ps) body v =
    let underWitness = substRTerm (Succ Zero) RAbsurd body
        afterWitness = substValue (Succ Zero) RAbsurd body v
        afterField = substValue Zero (eraseTerm p) underWitness afterWitness
     in closeRuntimeValue ps (substRTerm Zero (eraseTerm p) underWitness) afterField

-- | A local typed value remains a runtime value under any number of suspended openings.
closeValue :: foreach (ps :: List Expr) (body :: Expr) -> Value sig g body -> RValue (closeFrames ps (eraseTerm body))
closeValue ps body v = closeRuntimeValue ps (eraseTerm body) (eraseValue v)

-- | Close an existing runtime step under all suspended package fields.
closeStep :: foreach (ps :: List Expr) (body :: RTerm) -> RStep body next -> RStep (closeFrames ps body) (closeFrames ps next)
closeStep [] _ st = st
closeStep (p : ps) body st =
    let underWitness = substRTerm (Succ Zero) RAbsurd body
        afterWitness = substStep (Succ Zero) RAbsurd body st
        afterField = substStep Zero (eraseTerm p) underWitness afterWitness
     in closeStep ps (substRTerm Zero (eraseTerm p) underWitness) afterField

-- | When the open body steps, its closed step determines the target of every observed step.
reflectClose :: foreach (ps :: List Expr) (body :: RTerm) -> RStep body next -> RStep (closeFrames ps body) out -> out :~: closeFrames ps next
reflectClose ps body local outer = rStepUnique outer (closeStep ps body local)
