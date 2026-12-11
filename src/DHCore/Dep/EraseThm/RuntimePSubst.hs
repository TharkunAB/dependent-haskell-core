{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Parallel substitution on runtime terms ('RTerm'), and its composition
with single substitution. See Note [Parallel runtime substitution].
-}
module DHCore.Dep.EraseThm.RuntimePSubst (
    shiftRN (..),
    lookupTailR (..),
    lookupAtDepthR (..),
    psubstR (..),
    psubstRs (..),
    psubstRNil,
    psubstRsNil,
    psubstRCons,
    psubstRsCons,
    psubstRApplyOrdNil,
    psubstRBranchAt,
) where

import DHCore.Dep.EraseThm.Runtime (RTerm (..), shiftRTerm (..), substRTerm (..), substRTerms (..), substRVar (..))
import DHCore.Dep.EraseThm.RuntimeLemmas (shiftShiftRTerm, substShiftRTerm)
import DHCore.Dep.EraseThm.Step (rApplyOrd (..))
import DHCore.Dep.PrimCase (branchAt (..))
import DHCore.Dep.Syntax (SlotTag (..))
import Data.List.Thinning.Dependent (thick (..), thickEq, thickGt, thickLt)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (leRefl, plusSucc, plusZero)
import Data.Nat.Order.Dependent (LE (..), LTNat, Tri (..), leAddR, leSuccR, tri)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Parallel runtime substitution]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
@psubstR u es t@ substitutes the list @es@ for the variables of @t@ from
index @u@. A variable below @u@ is bound inside the substitution, and it
does not change. The variable @u + j@ becomes the entry @j@ of @es@,
shifted by @u@. A variable past the end of @es@ moves down by the length
of @es@. A binder ('RLam', 'RBox', 'RCoLam', the body of 'RLet', 'RFix',
the arms and the default of 'RCaseLit') increments @u@.

The entries live at depth 0. 'psubstR' shifts each entry by the binder
depth, so the substitution avoids capture also when an entry has free
variables. 'psubstRCons' is the composition with one beta step: the
single substitution of @a@ at @u@ after the parallel substitution of @es@
from @u + 1@ is the parallel substitution of @a : es@ from @u@. It holds
for open entries, so the binary relation of erasure soundness needs no
closedness predicate on runtime terms.

The definitions and proofs copy 'psubstL' and 'psubstLCons' of
"Data.Lambda.Substitution.Dependent" in @dhcore-lib@ to 'RTerm'. The
generic de Bruijn library ("Data.Syntax.DeBruijn.Dependent") has single
substitution only, so the proofs are direct and not by transport.
-}

-- | Shift free runtime variables at cutoff 'Zero' by @k@.
shiftRN :: Nat -> RTerm -> RTerm
shiftRN Zero t = t
shiftRN (Succ k) t = shiftRTerm Zero (shiftRN k t)

-- | Look up offset @j@ in @es@ shifted by @orig@, or the variable @orig + r@ past the end.
lookupTailR :: Nat -> List RTerm -> Nat -> RTerm
lookupTailR orig [] r = RVar (plus orig r)
lookupTailR orig (e : _) Zero = shiftRN orig e
lookupTailR orig (_ : es) (Succ j) = lookupTailR orig es j

-- | Compare @x@ with the binder depth @u@ and keep the original variable @origX@ and depth @origU@.
lookupAtDepthR :: Nat -> Nat -> List RTerm -> Nat -> Nat -> RTerm
lookupAtDepthR origU _ es Zero x = lookupTailR origU es x
lookupAtDepthR _ origX _ (Succ _) Zero = RVar origX
lookupAtDepthR origU origX es (Succ u) (Succ x) = lookupAtDepthR origU origX es u x

-- | Parallel substitution of @es@ from the de Bruijn depth @u@. See Note [Parallel runtime substitution].
psubstR :: Nat -> List RTerm -> RTerm -> RTerm
psubstR u es (RVar x) = lookupAtDepthR u x es u x
psubstR u es (RLam b) = RLam (psubstR (Succ u) es b)
psubstR u es (RIntAdd w f e) = RIntAdd w (psubstR u es f) (psubstR u es e)
psubstR u es (RApp f e) = RApp (psubstR u es f) (psubstR u es e)
psubstR u es (RBox b) = RBox (psubstR (Succ u) es b)
psubstR u es (RUnbox e) = RUnbox (psubstR u es e)
psubstR u es (RCoLam b) = RCoLam (psubstR (Succ u) es b)
psubstR u es (RCoApp e) = RCoApp (psubstR u es e)
psubstR u es (RCon d i ord fs) = RCon d i ord (psubstRs u es fs)
psubstR u es (RCase e alts) = RCase (psubstR u es e) (psubstRs u es alts)
psubstR u es (RCaseR e alts) = RCaseR (psubstR u es e) (psubstRs u es alts)
psubstR u es (RLet e b) = RLet (psubstR u es e) (psubstR (Succ u) es b)
psubstR u es (RFix e) = RFix (psubstR (Succ u) es e)
psubstR u es (RCaseLit e keys arms def) = RCaseLit (psubstR u es e) keys (psubstRs (Succ u) es arms) (psubstR (Succ u) es def)
psubstR _ _ (RLit l) = RLit l
psubstR _ _ RAbsurd = RAbsurd

-- | 'psubstR' on each term of a list.
psubstRs :: Nat -> List RTerm -> List RTerm -> List RTerm
psubstRs _ _ [] = []
psubstRs u es (t : ts) = psubstR u es t : psubstRs u es ts

-- | Shifting at @c <= u@ a term shifted @u@ times gives the term shifted @Succ u@ times.
shiftRShiftRN ::
    foreach (c :: Nat) (u :: Nat) ->
    LE c u ->
    foreach (t :: RTerm) ->
    shiftRTerm c (shiftRN u t) :~: shiftRN (Succ u) t
shiftRShiftRN Zero _ LEZero _ = Refl
shiftRShiftRN (Succ _) Zero le _ = case le of {}
shiftRShiftRN (Succ c) (Succ u) (LESucc le) t =
    case shiftShiftRTerm @Zero @c LEZero (shiftRN u t) of
        Refl -> case shiftRShiftRN c u le t of Refl -> Refl

-- | Evidence that @y = u + r@ for some @r@.
data SplitGe (u :: Nat) (y :: Nat) where
    SplitGe :: foreach (r :: Nat) -> y :~: plus u r -> SplitGe u y

-- | Split @LE u y@ into @y = u + r@.
splitGe :: foreach (u :: Nat) (y :: Nat) -> LE u y -> SplitGe u y
splitGe Zero y LEZero = SplitGe y Refl
splitGe (Succ u) (Succ y) (LESucc le) = case splitGe u y le of
    SplitGe r Refl -> SplitGe r Refl

-- | Below the depth, 'lookupAtDepthR' keeps the original variable.
lookupAtDepthRLt ::
    foreach (origU :: Nat) (origX :: Nat) (es :: List RTerm) (u :: Nat) (x :: Nat) ->
    LTNat x u ->
    lookupAtDepthR origU origX es u x :~: RVar origX
lookupAtDepthRLt _ _ _ Zero _ lt = case lt of {}
lookupAtDepthRLt _ _ _ (Succ _) Zero _ = Refl
lookupAtDepthRLt origU origX es (Succ u) (Succ x) (LESucc lt) = lookupAtDepthRLt origU origX es u x lt

-- | At or above the depth, 'lookupAtDepthR' looks up the offset.
lookupAtDepthRPlus ::
    foreach (origU :: Nat) (origX :: Nat) (es :: List RTerm) (u :: Nat) (r :: Nat) ->
    lookupAtDepthR origU origX es u (plus u r) :~: lookupTailR origU es r
lookupAtDepthRPlus _ _ _ Zero _ = Refl
lookupAtDepthRPlus origU origX es (Succ u) r = lookupAtDepthRPlus origU origX es u r

-- | The empty parallel substitution is the identity at each depth.
psubstRNil :: foreach (u :: Nat) (t :: RTerm) -> psubstR u [] t :~: t
psubstRNil u (RVar x) = case tri x u of
    TriLt lt -> lookupAtDepthRLt u x [] u x lt
    TriEq Refl -> case plusZero u of
        Refl -> case lookupAtDepthRPlus u u [] u Zero of Refl -> Refl
    TriGt y Refl le -> case splitGe u y le of
        SplitGe r Refl -> case plusSucc u r of
            Refl -> case lookupAtDepthRPlus u (Succ (plus u r)) [] u (Succ r) of Refl -> Refl
psubstRNil u (RLam b) = case psubstRNil (Succ u) b of Refl -> Refl
psubstRNil u (RIntAdd _ f e) = case psubstRNil u f of Refl -> case psubstRNil u e of Refl -> Refl
psubstRNil u (RApp f e) = case psubstRNil u f of Refl -> case psubstRNil u e of Refl -> Refl
psubstRNil u (RBox b) = case psubstRNil (Succ u) b of Refl -> Refl
psubstRNil u (RUnbox e) = case psubstRNil u e of Refl -> Refl
psubstRNil u (RCoLam b) = case psubstRNil (Succ u) b of Refl -> Refl
psubstRNil u (RCoApp e) = case psubstRNil u e of Refl -> Refl
psubstRNil u (RCon _ _ _ fs) = case psubstRsNil u fs of Refl -> Refl
psubstRNil u (RCase e alts) = case psubstRNil u e of Refl -> case psubstRsNil u alts of Refl -> Refl
psubstRNil u (RCaseR e alts) = case psubstRNil u e of Refl -> case psubstRsNil u alts of Refl -> Refl
psubstRNil u (RLet e b) = case psubstRNil u e of Refl -> case psubstRNil (Succ u) b of Refl -> Refl
psubstRNil u (RFix e) = case psubstRNil (Succ u) e of Refl -> Refl
psubstRNil u (RCaseLit e _ arms def) = case psubstRNil u e of
    Refl -> case psubstRsNil (Succ u) arms of
        Refl -> case psubstRNil (Succ u) def of Refl -> Refl
psubstRNil _ (RLit _) = Refl
psubstRNil _ RAbsurd = Refl

-- | 'psubstRNil' on each term of a list.
psubstRsNil :: foreach (u :: Nat) (ts :: List RTerm) -> psubstRs u [] ts :~: ts
psubstRsNil _ [] = Refl
psubstRsNil u (t : ts) = case psubstRNil u t of Refl -> case psubstRsNil u ts of Refl -> Refl

{- | The single substitution of the head entry after the parallel
substitution of the tail is the parallel substitution of the whole list.
See Note [Parallel runtime substitution].
-}
psubstRCons ::
    foreach (u :: Nat) (a :: RTerm) (es :: List RTerm) (t :: RTerm) ->
    substRTerm u (shiftRN u a) (psubstR (Succ u) es t) :~: psubstR u (a : es) t
psubstRCons u a es (RVar x) = case tri x u of
    TriLt lt -> case lookupAtDepthRLt (Succ u) x es (Succ u) x (leSuccR lt) of
        Refl -> case thickLt u x lt of
            Refl -> case lookupAtDepthRLt u x (a : es) u x lt of Refl -> Refl
    TriEq Refl -> case lookupAtDepthRLt (Succ u) u es (Succ u) u (leRefl (Succ u)) of
        Refl -> case thickEq u of
            Refl -> case plusZero u of
                Refl -> case lookupAtDepthRPlus u u (a : es) u Zero of Refl -> Refl
    TriGt y Refl le -> case splitGe u y le of
        SplitGe r Refl -> case plusSucc u r of
            Refl -> case lookupAtDepthRPlus (Succ u) (Succ (plus u r)) es (Succ u) r of
                Refl -> case lookupAtDepthRPlus u (Succ (plus u r)) (a : es) u (Succ r) of
                    Refl -> substTail u a es r
  where
    substTail ::
        foreach (k :: Nat) (s :: RTerm) (xs :: List RTerm) (j :: Nat) ->
        substRTerm k (shiftRN k s) (lookupTailR (Succ k) xs j) :~: lookupTailR k xs j
    substTail k _ [] j = case thickGt k (plus k j) (leAddR @j k) of Refl -> Refl
    substTail k s (e : _) Zero =
        case shiftRShiftRN k k (leRefl k) e of
            Refl -> substShiftRTerm k (shiftRN k s) (shiftRN k e)
    substTail k s (_ : xs) (Succ j) = substTail k s xs j
psubstRCons u a es (RLam b) = case psubstRCons (Succ u) a es b of Refl -> Refl
psubstRCons u a es (RIntAdd _ f e) = case psubstRCons u a es f of Refl -> case psubstRCons u a es e of Refl -> Refl
psubstRCons u a es (RApp f e) = case psubstRCons u a es f of Refl -> case psubstRCons u a es e of Refl -> Refl
psubstRCons u a es (RBox b) = case psubstRCons (Succ u) a es b of Refl -> Refl
psubstRCons u a es (RUnbox e) = case psubstRCons u a es e of Refl -> Refl
psubstRCons u a es (RCoLam b) = case psubstRCons (Succ u) a es b of Refl -> Refl
psubstRCons u a es (RCoApp e) = case psubstRCons u a es e of Refl -> Refl
psubstRCons u a es (RCon _ _ _ fs) = case psubstRsCons u a es fs of Refl -> Refl
psubstRCons u a es (RCase e alts) = case psubstRCons u a es e of Refl -> case psubstRsCons u a es alts of Refl -> Refl
psubstRCons u a es (RCaseR e alts) = case psubstRCons u a es e of Refl -> case psubstRsCons u a es alts of Refl -> Refl
psubstRCons u a es (RLet e b) = case psubstRCons u a es e of Refl -> case psubstRCons (Succ u) a es b of Refl -> Refl
psubstRCons u a es (RFix e) = case psubstRCons (Succ u) a es e of Refl -> Refl
psubstRCons u a es (RCaseLit e _ arms def) = case psubstRCons u a es e of
    Refl -> case psubstRsCons (Succ u) a es arms of
        Refl -> case psubstRCons (Succ u) a es def of Refl -> Refl
psubstRCons _ _ _ (RLit _) = Refl
psubstRCons _ _ _ RAbsurd = Refl

-- | 'psubstRCons' on each term of a list.
psubstRsCons ::
    foreach (u :: Nat) (a :: RTerm) (es :: List RTerm) (ts :: List RTerm) ->
    substRTerms u (shiftRN u a) (psubstRs (Succ u) es ts) :~: psubstRs u (a : es) ts
psubstRsCons _ _ _ [] = Refl
psubstRsCons u a es (t : ts) = case psubstRCons u a es t of Refl -> case psubstRsCons u a es ts of Refl -> Refl

-- | Parallel substitution commutes with the application of an alternative to no fields.
psubstRApplyOrdNil ::
    foreach (u :: Nat) (es :: List RTerm) (ord :: List SlotTag) (ra :: RTerm) ->
    psubstR u es (rApplyOrd ord ra []) :~: rApplyOrd ord (psubstR u es ra) []
psubstRApplyOrdNil _ _ [] _ = Refl
psubstRApplyOrdNil u es (TagTy : ord) ra = psubstRApplyOrdNil u es ord (RUnbox ra)
psubstRApplyOrdNil u es (TagTyK : ord) ra = psubstRApplyOrdNil u es ord (RUnbox ra)
psubstRApplyOrdNil u es (TagTyArr : ord) ra = psubstRApplyOrdNil u es ord (RUnbox ra)
psubstRApplyOrdNil u es (TagCo : ord) ra = psubstRApplyOrdNil u es ord (RCoApp ra)
psubstRApplyOrdNil _ _ (TagPrim : _) _ = Refl
psubstRApplyOrdNil _ _ (TagTm : _) _ = Refl

-- | Parallel substitution commutes with the selection of a literal branch.
psubstRBranchAt ::
    foreach (u :: Nat) (es :: List RTerm) (idx :: Maybe Nat) (arms :: List RTerm) (def :: RTerm) ->
    psubstR u es (branchAt idx arms def) :~: branchAt idx (psubstRs u es arms) (psubstR u es def)
psubstRBranchAt _ _ Nothing _ _ = Refl
psubstRBranchAt _ _ (Just _) [] _ = Refl
psubstRBranchAt _ _ (Just Zero) (_ : _) _ = Refl
psubstRBranchAt u es (Just (Succ k)) (_ : arms) def = psubstRBranchAt u es (Just k) arms def
