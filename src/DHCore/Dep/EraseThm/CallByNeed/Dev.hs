{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Complete development for parallel runtime reduction ('ParR') on erased
runtime terms ('RTerm').

Kept in its own module so 'devR' and 'devRs' export compiled source tables
before "DHCore.Dep.EraseThm.CallByNeed.Confluence" passes @devR@ to
@triangleToConfluentR@ (mirroring "DHCore.Dep.Family.Development").
-}
module DHCore.Dep.EraseThm.CallByNeed.Dev (
    fieldsReadyPrim (..),
    fieldsReadyB (..),
    nthMaybe (..),
    isRLam (..),
    isRBox (..),
    isRCoLam (..),
    isRConReady (..),
    isRLit (..),
    devRApp (..),
    devRUnbox (..),
    devRCoApp (..),
    devRCaseHit (..),
    devRCase (..),
    devRCaseRHit (..),
    devRCaseR (..),
    devRCaseLit (..),
    devR (..),
    devRs (..),
) where

import DHCore.Dep.EraseThm.Runtime (RTerm (..), intOfR (..), substRTerm (..))
import DHCore.Dep.EraseThm.Step (rApplyOrd (..))
import DHCore.Dep.Prim (Binary (..), PrimLit (..), Signed (..))
import DHCore.Dep.Prim.Internal (Bits32 (..), Bits64 (..), CodePoint (..))
import DHCore.Dep.Prim.IntAdd (IntWidth, addMachineInt (..))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Syntax (SlotTag (..))
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

-- | Helper for strict primitive field readiness without an inner @case@.
fieldsReadyPrim :: RTerm -> List SlotTag -> List RTerm -> Bool
fieldsReadyPrim (RLit _) ord es = fieldsReadyB ord es
fieldsReadyPrim _ _ _ = False

-- | Decide whether all strict primitive fields of a constructor list are literals.
fieldsReadyB :: List SlotTag -> List RTerm -> Bool
fieldsReadyB [] _ = True
fieldsReadyB (TagTy : ord) es = fieldsReadyB ord es
fieldsReadyB (TagTyK : ord) es = fieldsReadyB ord es
fieldsReadyB (TagTyArr : ord) es = fieldsReadyB ord es
fieldsReadyB (TagCo : ord) es = fieldsReadyB ord es
fieldsReadyB (TagTm : _) [] = False
fieldsReadyB (TagTm : ord) (_ : es) = fieldsReadyB ord es
fieldsReadyB (TagPrim : _) [] = False
fieldsReadyB (TagPrim : ord) (x : es) = fieldsReadyPrim x ord es

-- | Look up the @i@-th element of a list of runtime terms.
nthMaybe :: List RTerm -> Nat -> Maybe RTerm
nthMaybe [] _ = Nothing
nthMaybe (x : _) Zero = Just x
nthMaybe (_ : xs) (Succ i) = nthMaybe xs i

-- | Test whether a term is a lambda abstraction.
isRLam :: RTerm -> Bool
isRLam (RLam _) = True
isRLam _ = False

-- | Test whether a term is a boxed type abstraction.
isRBox :: RTerm -> Bool
isRBox (RBox _) = True
isRBox _ = False

-- | Test whether a term is a coercion abstraction.
isRCoLam :: RTerm -> Bool
isRCoLam (RCoLam _) = True
isRCoLam _ = False

-- | Test whether a term is a constructor value whose strict fields are literals.
isRConReady :: RTerm -> Bool
isRConReady (RCon _ _ ord es) = fieldsReadyB ord es
isRConReady _ = False

-- | Test whether a term is a primitive literal.
isRLit :: RTerm -> Bool
isRLit (RLit _) = True
isRLit _ = False

-- | Contract an application only when the original head was a lambda.
devRApp :: Bool -> RTerm -> RTerm -> RTerm
devRApp False f a = RApp f a
devRApp True (RLam b) a = substRTerm Zero a b
devRApp True f a = RApp f a

-- | Contract an unbox only when the original operand was a box.
devRUnbox :: Bool -> RTerm -> RTerm
devRUnbox False e = RUnbox e
devRUnbox True (RBox b) = substRTerm Zero RAbsurd b
devRUnbox True e = RUnbox e

-- | Contract a coercion application only when the original head was a coercion lambda.
devRCoApp :: Bool -> RTerm -> RTerm
devRCoApp False e = RCoApp e
devRCoApp True (RCoLam b) = substRTerm Zero RAbsurd b
devRCoApp True e = RCoApp e

-- | Dispatch an ordinary case redex given the looked-up developed alternative.
devRCaseHit :: Maybe RTerm -> Nat -> Nat -> List SlotTag -> List RTerm -> List RTerm -> RTerm
devRCaseHit (Just alt) _ _ ord es _ = rApplyOrd ord alt es
devRCaseHit Nothing d i ord es alts = RCase (RCon d i ord es) alts

-- | Contract an ordinary case only when the original scrutinee was a ready constructor with a matching branch.
devRCase :: Bool -> RTerm -> List RTerm -> RTerm
devRCase False e alts = RCase e alts
devRCase True (RCon d i ord es) alts = devRCaseHit (nthMaybe alts i) d i ord es alts
devRCase True e alts = RCase e alts

-- | Dispatch a retained case redex given the looked-up developed alternative.
devRCaseRHit :: Maybe RTerm -> Nat -> Nat -> List SlotTag -> List RTerm -> List RTerm -> RTerm
devRCaseRHit (Just alt) _ _ ord es _ = RCoApp (rApplyOrd ord alt es)
devRCaseRHit Nothing d i ord es alts = RCaseR (RCon d i ord es) alts

-- | Contract a retained case only when the original scrutinee was a ready constructor with a matching branch.
devRCaseR :: Bool -> RTerm -> List RTerm -> RTerm
devRCaseR False e alts = RCaseR e alts
devRCaseR True (RCon d i ord es) alts = devRCaseRHit (nthMaybe alts i) d i ord es alts
devRCaseR True e alts = RCaseR e alts

-- | Contract a literal case only when the original scrutinee was a literal.
-- | Develop both operands and contract only a ready source addition.
devRIntAdd :: Maybe Signed -> Maybe Signed -> IntWidth -> RTerm -> RTerm -> RTerm
devRIntAdd (Just a) (Just b) w _ _ = RLit (LInt (addMachineInt w a b))
devRIntAdd Nothing _ w a b = RIntAdd w a b
devRIntAdd (Just _) Nothing w a b = RIntAdd w a b

devRCaseLit :: Bool -> RTerm -> List PrimLit -> List RTerm -> RTerm -> RTerm
devRCaseLit False e keys arms def = RCaseLit e keys arms def
devRCaseLit True (RLit l) keys arms def = substRTerm Zero (RLit l) (branchAt (findLit l keys) arms def)
devRCaseLit True e keys arms def = RCaseLit e keys arms def

-- | Complete development for 'ParR'.
devR :: RTerm -> RTerm
devR (RVar x) = RVar x
devR (RLam b) = RLam (devR b)
devR (RApp f a) = devRApp (isRLam f) (devR f) (devR a)
devR (RBox b) = RBox (devR b)
devR (RUnbox e) = devRUnbox (isRBox e) (devR e)
devR (RCoLam b) = RCoLam (devR b)
devR (RCoApp e) = devRCoApp (isRCoLam e) (devR e)
devR (RCon d i ord es) = RCon d i ord (devRs es)
devR (RCase e alts) = devRCase (isRConReady e) (devR e) (devRs alts)
devR (RCaseR e alts) = devRCaseR (isRConReady e) (devR e) (devRs alts)
devR (RLet e b) = substRTerm Zero (devR e) (devR b)
devR (RFix e) = substRTerm Zero (RFix (devR e)) (devR e)
devR (RIntAdd w a b) = devRIntAdd (intOfR a) (intOfR b) w (devR a) (devR b)
devR (RCaseLit e keys arms def) = devRCaseLit (isRLit e) (devR e) keys (devRs arms) (devR def)
devR (RLit l) = RLit l
devR RAbsurd = RAbsurd

-- | Complete development on a list of runtime terms.
devRs :: List RTerm -> List RTerm
devRs [] = []
devRs (e : es) = devR e : devRs es
