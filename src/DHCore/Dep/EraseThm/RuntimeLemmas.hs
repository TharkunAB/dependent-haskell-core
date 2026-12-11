{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime shift and substitution laws, transported generically from
"Data.Syntax.DeBruijn.Dependent".
-}
module DHCore.Dep.EraseThm.RuntimeLemmas (
    substShiftRTerm (..),
    substShiftRTerms (..),
    shiftShiftRTerm (..),
    shiftShiftRTerms (..),
    shiftSubstRTerm (..),
    shiftSubstRTerms (..),
    shiftInstRTerm (..),
    shiftInstRTerms (..),
    substSubstRTerm (..),
    substSubstRTerms (..),
) where

import DHCore.Arith (LE (..), shiftVarShiftVarE)
import DHCore.Dep.EraseThm.Runtime (
    RTerm (..),
    shiftRTerm (..),
    shiftRTerms (..),
    substRTerm (..),
    substRTerms (..),
    substRVar (..),
 )
import DHCore.Dep.Prim.IntAdd (IntWidth)
import DHCore.Dep.Prim (PrimLit)
import DHCore.Dep.Syntax (SlotTag)
import DHCore.Type (thick (..))
import Data.Fin.Dependent (Fin (..))
import Data.Nat.Dependent (Nat (..))
import Data.Syntax.DeBruijn.Dependent (
    Arg (..),
    Tm (..),
    Tm1,
    shiftInstTm,
    shiftSubstTm,
    shiftTm (..),
    shiftTms (..),
    singleRepl (..),
    substShiftTm,
    substSubstTm,
    substTm (..),
    substTms (..),
    substVar (..),
 )
import Data.Type.Equality (sym, (:~:) (Refl))
import GHC.List (List)

-- | Constructor tags with static payloads for 'RTerm'.
data RTag
    = TRLam
    | TRApp
    | TRBox
    | TRUnbox
    | TRCoLam
    | TRCoApp
    | TRCon Nat Nat (List SlotTag)
    | TRCase
    | TRCaseR
    | TRIntAdd IntWidth
    | TRCaseLit (List PrimLit)
    | TRLit PrimLit
    | TRLet
    | TRFix
    | TRAbsurd

-- | Embed 'RTerm' into the generic single-sorted representation 'Tm1'.
toDescR :: RTerm -> Tm1 RTag
toDescR (RVar x) = DVar FZ x
toDescR (RLam b) = DCon TRLam [AUnder (AOne (toDescR b))]
toDescR (RIntAdd w f e) = DCon (TRIntAdd w) [AOne (toDescR f), AOne (toDescR e)]
toDescR (RApp f e) = DCon TRApp [AOne (toDescR f), AOne (toDescR e)]
toDescR (RBox b) = DCon TRBox [AUnder (AOne (toDescR b))]
toDescR (RUnbox e) = DCon TRUnbox [AOne (toDescR e)]
toDescR (RCoLam b) = DCon TRCoLam [AUnder (AOne (toDescR b))]
toDescR (RCoApp e) = DCon TRCoApp [AOne (toDescR e)]
toDescR (RCon d i ord es) = DCon (TRCon d i ord) [AMany (toDescRs es)]
toDescR (RCase e alts) = DCon TRCase [AOne (toDescR e), AMany (toDescRs alts)]
toDescR (RCaseR e alts) = DCon TRCaseR [AOne (toDescR e), AMany (toDescRs alts)]
toDescR (RCaseLit e keys arms def) = DCon (TRCaseLit keys) [AOne (toDescR e), AUnder (AMany (toDescRs arms)), AUnder (AOne (toDescR def))]
toDescR (RLit l) = DCon (TRLit l) []
toDescR (RLet e b) = DCon TRLet [AOne (toDescR e), AUnder (AOne (toDescR b))]
toDescR (RFix e) = DCon TRFix [AUnder (AOne (toDescR e))]
toDescR RAbsurd = DCon TRAbsurd []

toDescRs :: List RTerm -> List (Tm1 RTag)
toDescRs [] = []
toDescRs (t : ts) = toDescR t : toDescRs ts

-- | Left inverse of 'toDescR' (returns 'RAbsurd' on ill-shaped 'Tm1' values).
fromDescR :: Tm1 RTag -> RTerm
fromDescR (DVar FZ x) = RVar x
fromDescR (DCon TRLam [AUnder (AOne b)]) = RLam (fromDescR b)
fromDescR (DCon (TRIntAdd w) [AOne f, AOne e]) = RIntAdd w (fromDescR f) (fromDescR e)
fromDescR (DCon TRApp [AOne f, AOne e]) = RApp (fromDescR f) (fromDescR e)
fromDescR (DCon TRBox [AUnder (AOne b)]) = RBox (fromDescR b)
fromDescR (DCon TRUnbox [AOne e]) = RUnbox (fromDescR e)
fromDescR (DCon TRCoLam [AUnder (AOne b)]) = RCoLam (fromDescR b)
fromDescR (DCon TRCoApp [AOne e]) = RCoApp (fromDescR e)
fromDescR (DCon (TRCon d i ord) [AMany es]) = RCon d i ord (fromDescRs es)
fromDescR (DCon TRCase [AOne e, AMany alts]) = RCase (fromDescR e) (fromDescRs alts)
fromDescR (DCon TRCaseR [AOne e, AMany alts]) = RCaseR (fromDescR e) (fromDescRs alts)
fromDescR (DCon (TRCaseLit keys) [AOne e, AUnder (AMany arms), AUnder (AOne def)]) =
    RCaseLit (fromDescR e) keys (fromDescRs arms) (fromDescR def)
fromDescR (DCon (TRLit l) []) = RLit l
fromDescR (DCon TRLet [AOne e, AUnder (AOne b)]) = RLet (fromDescR e) (fromDescR b)
fromDescR (DCon TRFix [AUnder (AOne e)]) = RFix (fromDescR e)
fromDescR (DCon TRAbsurd []) = RAbsurd
fromDescR _ = RAbsurd

fromDescRs :: List (Tm1 RTag) -> List RTerm
fromDescRs [] = []
fromDescRs (t : ts) = fromDescR t : fromDescRs ts

fromToR :: foreach (t :: RTerm) -> fromDescR (toDescR t) :~: t
fromToR (RVar _) = Refl
fromToR (RLam b) = case fromToR b of Refl -> Refl
fromToR (RIntAdd _ f e) = case fromToR f of Refl -> case fromToR e of Refl -> Refl
fromToR (RApp f e) = case fromToR f of Refl -> case fromToR e of Refl -> Refl
fromToR (RBox b) = case fromToR b of Refl -> Refl
fromToR (RUnbox e) = case fromToR e of Refl -> Refl
fromToR (RCoLam b) = case fromToR b of Refl -> Refl
fromToR (RCoApp e) = case fromToR e of Refl -> Refl
fromToR (RCon _ _ _ es) = case fromToRs es of Refl -> Refl
fromToR (RCase e alts) = case fromToR e of Refl -> case fromToRs alts of Refl -> Refl
fromToR (RCaseR e alts) = case fromToR e of Refl -> case fromToRs alts of Refl -> Refl
fromToR (RCaseLit e _ arms def) = case fromToR e of
    Refl -> case fromToRs arms of Refl -> case fromToR def of Refl -> Refl
fromToR (RLit _) = Refl
fromToR (RLet e b) = case fromToR e of Refl -> case fromToR b of Refl -> Refl
fromToR (RFix e) = case fromToR e of Refl -> Refl
fromToR RAbsurd = Refl

fromToRs :: foreach (ts :: List RTerm) -> fromDescRs (toDescRs ts) :~: ts
fromToRs [] = Refl
fromToRs (t : ts) = case fromToR t of Refl -> case fromToRs ts of Refl -> Refl

toDescRInj :: foreach (a :: RTerm) (b :: RTerm) -> toDescR a :~: toDescR b -> a :~: b
toDescRInj a b eq = case fromToR a of
    Refl -> case fromToR b of
        Refl -> case eq of Refl -> Refl

toShiftR :: foreach (c :: Nat) (t :: RTerm) -> toDescR (shiftRTerm c t) :~: shiftTm c (toDescR t)
toShiftR _ (RVar _) = Refl
toShiftR c (RLam b) = case toShiftR (Succ c) b of Refl -> Refl
toShiftR c (RIntAdd _ f e) = case toShiftR c f of Refl -> case toShiftR c e of Refl -> Refl
toShiftR c (RApp f e) = case toShiftR c f of Refl -> case toShiftR c e of Refl -> Refl
toShiftR c (RBox b) = case toShiftR (Succ c) b of Refl -> Refl
toShiftR c (RUnbox e) = case toShiftR c e of Refl -> Refl
toShiftR c (RCoLam b) = case toShiftR (Succ c) b of Refl -> Refl
toShiftR c (RCoApp e) = case toShiftR c e of Refl -> Refl
toShiftR c (RCon _ _ _ es) = case toShiftRs c es of Refl -> Refl
toShiftR c (RCase e alts) = case toShiftR c e of Refl -> case toShiftRs c alts of Refl -> Refl
toShiftR c (RCaseR e alts) = case toShiftR c e of Refl -> case toShiftRs c alts of Refl -> Refl
toShiftR c (RCaseLit e _ arms def) = case toShiftR c e of
    Refl -> case toShiftRs (Succ c) arms of Refl -> case toShiftR (Succ c) def of Refl -> Refl
toShiftR _ (RLit _) = Refl
toShiftR c (RLet e b) = case toShiftR c e of Refl -> case toShiftR (Succ c) b of Refl -> Refl
toShiftR c (RFix e) = case toShiftR (Succ c) e of Refl -> Refl
toShiftR _ RAbsurd = Refl

toShiftRs :: foreach (c :: Nat) (ts :: List RTerm) -> toDescRs (shiftRTerms c ts) :~: shiftTms c (toDescRs ts)
toShiftRs _ [] = Refl
toShiftRs c (t : ts) = case toShiftR c t of Refl -> case toShiftRs c ts of Refl -> Refl

toSubstRVar :: foreach (s :: RTerm) (m :: Maybe Nat) -> toDescR (substRVar s m) :~: substVar FZ (singleRepl (toDescR s)) m
toSubstRVar _ Nothing = Refl
toSubstRVar _ (Just _) = Refl

toSubstR :: foreach (c :: Nat) (s :: RTerm) (t :: RTerm) -> toDescR (substRTerm c s t) :~: substTm c (singleRepl (toDescR s)) (toDescR t)
toSubstR c s (RVar x) = toSubstRVar s (thick c x)
toSubstR c s (RLam b) = case toShiftR Zero s of
    Refl -> case toSubstR (Succ c) (shiftRTerm Zero s) b of Refl -> Refl
toSubstR c s (RIntAdd _ f e) = case toSubstR c s f of Refl -> case toSubstR c s e of Refl -> Refl
toSubstR c s (RApp f e) = case toSubstR c s f of Refl -> case toSubstR c s e of Refl -> Refl
toSubstR c s (RBox b) = case toShiftR Zero s of
    Refl -> case toSubstR (Succ c) (shiftRTerm Zero s) b of Refl -> Refl
toSubstR c s (RUnbox e) = case toSubstR c s e of Refl -> Refl
toSubstR c s (RCoLam b) = case toShiftR Zero s of
    Refl -> case toSubstR (Succ c) (shiftRTerm Zero s) b of Refl -> Refl
toSubstR c s (RCoApp e) = case toSubstR c s e of Refl -> Refl
toSubstR c s (RCon _ _ _ es) = case toSubstRs c s es of Refl -> Refl
toSubstR c s (RCase e alts) = case toSubstR c s e of Refl -> case toSubstRs c s alts of Refl -> Refl
toSubstR c s (RCaseR e alts) = case toSubstR c s e of Refl -> case toSubstRs c s alts of Refl -> Refl
toSubstR c s (RCaseLit e _ arms def) = case toSubstR c s e of
    Refl -> case toShiftR Zero s of
        Refl -> case toSubstRs (Succ c) (shiftRTerm Zero s) arms of
            Refl -> case toSubstR (Succ c) (shiftRTerm Zero s) def of Refl -> Refl
toSubstR _ _ (RLit _) = Refl
toSubstR c s (RLet e b) = case toSubstR c s e of
    Refl -> case toShiftR Zero s of
        Refl -> case toSubstR (Succ c) (shiftRTerm Zero s) b of Refl -> Refl
toSubstR c s (RFix e) = case toShiftR Zero s of
    Refl -> case toSubstR (Succ c) (shiftRTerm Zero s) e of Refl -> Refl
toSubstR _ _ RAbsurd = Refl

toSubstRs :: foreach (c :: Nat) (s :: RTerm) (ts :: List RTerm) -> toDescRs (substRTerms c s ts) :~: substTms c (singleRepl (toDescR s)) (toDescRs ts)
toSubstRs _ _ [] = Refl
toSubstRs c s (t : ts) = case toSubstR c s t of Refl -> case toSubstRs c s ts of Refl -> Refl

-- ---------------------------------------------------------------------------
-- Transported commutation laws (proved generically in Data.Syntax.DeBruijn.Dependent)
-- ---------------------------------------------------------------------------

-- | A substitution at a fresh variable cancels a shift.
substShiftRTerm :: foreach (c :: Nat) (s :: RTerm) (t :: RTerm) -> substRTerm c s (shiftRTerm c t) :~: t
substShiftRTerm c s t =
    toDescRInj (substRTerm c s (shiftRTerm c t)) t $
        case toSubstR c s (shiftRTerm c t) of
            Refl -> case toShiftR c t of
                Refl -> substShiftTm c (singleRepl (toDescR s)) (toDescR t)

-- | 'substShiftRTerm' on each term of a list.
substShiftRTerms :: foreach (c :: Nat) (s :: RTerm) (t :: List RTerm) -> substRTerms c s (shiftRTerms c t) :~: t
substShiftRTerms _ _ [] = Refl
substShiftRTerms c s (x : xs) = case substShiftRTerm c s x of
    Refl -> case substShiftRTerms c s xs of Refl -> Refl

-- | Two shifts commute: for @i <= c@.
shiftShiftRTerm ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: RTerm) ->
    shiftRTerm (Succ c) (shiftRTerm i t) :~: shiftRTerm i (shiftRTerm c t)
shiftShiftRTerm le (RVar x) = case shiftVarShiftVarE le x of Refl -> Refl
shiftShiftRTerm le (RLam x) = case shiftShiftRTerm (LESucc le) x of Refl -> Refl
shiftShiftRTerm le (RIntAdd _ f e) = case shiftShiftRTerm le f of Refl -> case shiftShiftRTerm le e of Refl -> Refl
shiftShiftRTerm le (RApp f e) = case shiftShiftRTerm le f of Refl -> case shiftShiftRTerm le e of Refl -> Refl
shiftShiftRTerm le (RBox x) = case shiftShiftRTerm (LESucc le) x of Refl -> Refl
shiftShiftRTerm le (RUnbox e) = case shiftShiftRTerm le e of Refl -> Refl
shiftShiftRTerm le (RCoLam x) = case shiftShiftRTerm (LESucc le) x of Refl -> Refl
shiftShiftRTerm le (RCoApp e) = case shiftShiftRTerm le e of Refl -> Refl
shiftShiftRTerm le (RCon _ _ _ es) = case shiftShiftRTerms le es of Refl -> Refl
shiftShiftRTerm le (RCase e alts) = case shiftShiftRTerm le e of Refl -> case shiftShiftRTerms le alts of Refl -> Refl
shiftShiftRTerm le (RCaseR e alts) = case shiftShiftRTerm le e of Refl -> case shiftShiftRTerms le alts of Refl -> Refl
shiftShiftRTerm le (RCaseLit e _ arms def) = case shiftShiftRTerm le e of
    Refl -> case shiftShiftRTerms (LESucc le) arms of Refl -> case shiftShiftRTerm (LESucc le) def of Refl -> Refl
shiftShiftRTerm _ (RLit _) = Refl
shiftShiftRTerm le (RLet e x) = case shiftShiftRTerm le e of Refl -> case shiftShiftRTerm (LESucc le) x of Refl -> Refl
shiftShiftRTerm le (RFix e) = case shiftShiftRTerm (LESucc le) e of Refl -> Refl
shiftShiftRTerm _ RAbsurd = Refl

-- | 'shiftShiftRTerm' on each term of a list.
shiftShiftRTerms ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: List RTerm) ->
    shiftRTerms (Succ c) (shiftRTerms i t) :~: shiftRTerms i (shiftRTerms c t)
shiftShiftRTerms _ [] = Refl
shiftShiftRTerms le (x : xs) = case shiftShiftRTerm le x of
    Refl -> case shiftShiftRTerms le xs of Refl -> Refl

-- | A shift commutes with a substitution above it: for @i <= c@.
shiftSubstRTerm ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: RTerm) (t :: RTerm) ->
    substRTerm (Succ c) (shiftRTerm i s) (shiftRTerm i t) :~: shiftRTerm i (substRTerm c s t)
shiftSubstRTerm i c le s t =
    toDescRInj (substRTerm (Succ c) (shiftRTerm i s) (shiftRTerm i t)) (shiftRTerm i (substRTerm c s t)) $
        case toSubstR (Succ c) (shiftRTerm i s) (shiftRTerm i t) of
            Refl -> case toShiftR i s of
                Refl -> case toShiftR i t of
                    Refl -> case toShiftR i (substRTerm c s t) of
                        Refl -> case toSubstR c s t of
                            Refl -> sym (shiftSubstTm i c le (singleRepl (toDescR s)) (toDescR t))

-- | 'shiftSubstRTerm' on each term of a list.
shiftSubstRTerms ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: RTerm) (t :: List RTerm) ->
    substRTerms (Succ c) (shiftRTerm i s) (shiftRTerms i t) :~: shiftRTerms i (substRTerms c s t)
shiftSubstRTerms _ _ _ _ [] = Refl
shiftSubstRTerms i c le s (x : xs) = case shiftSubstRTerm i c le s x of
    Refl -> case shiftSubstRTerms i c le s xs of Refl -> Refl

-- | A shift above a substitution moves into it: for @j <= c@.
shiftInstRTerm ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: RTerm) (b :: RTerm) ->
    shiftRTerm c (substRTerm j t b) :~: substRTerm j (shiftRTerm c t) (shiftRTerm (Succ c) b)
shiftInstRTerm j c le t b =
    toDescRInj (shiftRTerm c (substRTerm j t b)) (substRTerm j (shiftRTerm c t) (shiftRTerm (Succ c) b)) $
        case toShiftR c (substRTerm j t b) of
            Refl -> case toSubstR j t b of
                Refl -> case toSubstR j (shiftRTerm c t) (shiftRTerm (Succ c) b) of
                    Refl -> case toShiftR c t of
                        Refl -> case toShiftR (Succ c) b of
                            Refl -> shiftInstTm j c le (singleRepl (toDescR t)) (toDescR b)

-- | 'shiftInstRTerm' on each term of a list.
shiftInstRTerms ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: RTerm) (b :: List RTerm) ->
    shiftRTerms c (substRTerms j t b) :~: substRTerms j (shiftRTerm c t) (shiftRTerms (Succ c) b)
shiftInstRTerms _ _ _ _ [] = Refl
shiftInstRTerms j c le t (x : xs) = case shiftInstRTerm j c le t x of
    Refl -> case shiftInstRTerms j c le t xs of Refl -> Refl

-- | Two substitutions commute: for @j <= c@.
substSubstRTerm ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: RTerm) (t :: RTerm) (b :: RTerm) ->
    substRTerm c s (substRTerm j t b) :~: substRTerm j (substRTerm c s t) (substRTerm (Succ c) (shiftRTerm j s) b)
substSubstRTerm j c le s t b =
    toDescRInj (substRTerm c s (substRTerm j t b)) (substRTerm j (substRTerm c s t) (substRTerm (Succ c) (shiftRTerm j s) b)) $
        case toSubstR c s (substRTerm j t b) of
            Refl -> case toSubstR j t b of
                Refl -> case toSubstR j (substRTerm c s t) (substRTerm (Succ c) (shiftRTerm j s) b) of
                    Refl -> case toSubstR c s t of
                        Refl -> case toSubstR (Succ c) (shiftRTerm j s) b of
                            Refl -> case toShiftR j s of
                                Refl -> substSubstTm j c le (singleRepl (toDescR t)) (singleRepl (toDescR s)) (toDescR b)

-- | 'substSubstRTerm' on each term of a list.
substSubstRTerms ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: RTerm) (t :: RTerm) (b :: List RTerm) ->
    substRTerms c s (substRTerms j t b) :~: substRTerms j (substRTerm c s t) (substRTerms (Succ c) (shiftRTerm j s) b)
substSubstRTerms _ _ _ _ _ [] = Refl
substSubstRTerms j c le s t (x : xs) = case substSubstRTerm j c le s t x of
    Refl -> case substSubstRTerms j c le s t xs of Refl -> Refl
