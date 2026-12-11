{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Untyped de Bruijn lambda calculus ('LTerm') and Scott-encoding translation
from erased runtime terms ('RTerm').

Kept in a dedicated plain-ADT module so every syntax, substitution, and
translation helper exports compiled source tables before
"DHCore.Dep.Comb.Scott" and "DHCore.Dep.Comb.Bracket" use them in types.
-}
module DHCore.Dep.Comb.Lambda (
    LTerm (..),
    lId (..),
    shiftL (..),
    shiftLList (..),
    shiftLN (..),
    shiftLNList (..),
    substLVar (..),
    substL (..),
    substLList (..),
    lookupTailL (..),
    lookupAtDepthL (..),
    psubstL (..),
    psubstLList (..),
    subNat (..),
    wrapLams (..),
    appList (..),
    revAccL (..),
    revL (..),
    appendL (..),
    conListLen (..),
    declConCount (..),
    conCount (..),
    scottCon (..),
    lowerArgs (..),
    rtermToLam (..),
    rtermsToLam (..),
    probeListL (..),
    appProbesL (..),
) where

import DHCore.Dep.EraseThm.Runtime (RTerm (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Sig)
import DHCore.Dep.Syntax (SlotTag (..))
import Data.Lambda.Dependent
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

{- Note [Scott encoding into untyped de Bruijn lambda terms]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following Scott (1962), Mogensen (1992, JFP 2(3):345-364), and MicroHs
(@MicroHs.EncodeData@), 'rtermToLam' translates every pure erased runtime term
('RTerm') into an untyped de Bruijn lambda term ('LTerm'):

  * Erased type and coercion abstractions ('RBox', 'RCoLam') become ordinary
    lambdas; their eliminators ('RUnbox', 'RCoApp') apply 'lId' (@\x. x@),
    matching 'RAbsurd'.
  * 'RLet rhs body' becomes @(\x. [[body]]) [[rhs]]@.
  * 'RFix body' becomes @LY (\x. [[body]])@.
  * 'RCon d i ord es' looks up the constructor count @n = conCount sig d@
    (@2@ for 'MatchFlag' at @d = Zero@; @listLen cs@ for @MkDecl _ cs@ at
    @d = Succ d'@), lowers the non-primitive slot arguments via 'lowerArgs'
    (passing 'lId' for erased slots and @[[e]]@ for 'TagTm'), and
    builds the @n@-argument Scott selector @\f_0 ... f_{n-1}. f_i args@.
  * 'RCase e alts' applies @[[e]]@ to all alternatives in order; 'RCaseR'
    additionally applies 'lId' to discharge the refinement coercion binder.
-}

-- | Count constructors in a datatype constructor list.
conListLen :: List Con -> Nat
conListLen [] = Zero
conListLen (_ : xs) = Succ (conListLen xs)

-- | Constructor count of a single datatype declaration ('Zero' for newtypes and type families).
declConCount :: Decl -> Nat
declConCount (MkDecl _ cs) = conListLen cs
declConCount (MkCoDecl _ cs) = conListLen cs
declConCount (MkNewDecl _ _) = Zero
declConCount (MkFamilyDecl _ _ _) = Zero

-- | Constructor count of an erased datatype index ('Zero' is 'MatchFlag' with 2 constructors).
conCount :: Sig -> Nat -> Nat
conCount _ Zero = Succ (Succ Zero)
conCount [] (Succ _) = Zero
conCount (d0 : _) (Succ Zero) = declConCount d0
conCount (_ : ds) (Succ (Succ d)) = conCount ds (Succ d)

-- | Lower constructor field arguments in telescope slot order (pure fragment: no 'TagPrim').
lowerArgs :: Sig -> List SlotTag -> List RTerm -> List LTerm
lowerArgs _ [] _ = []
lowerArgs sig (TagTy : ord) es = LLam (LVar Zero) : lowerArgs sig ord es
lowerArgs sig (TagTyK : ord) es = LLam (LVar Zero) : lowerArgs sig ord es
lowerArgs sig (TagTyArr : ord) es = LLam (LVar Zero) : lowerArgs sig ord es
lowerArgs sig (TagCo : ord) es = LLam (LVar Zero) : lowerArgs sig ord es
lowerArgs _ (TagPrim : _) [] = []
lowerArgs sig (TagPrim : ord) (e : es) = LLam (shiftL Zero (rtermToLam sig e)) : lowerArgs sig ord es
lowerArgs _ (TagTm : _) [] = []
lowerArgs sig (TagTm : ord) (e : es) = rtermToLam sig e : lowerArgs sig ord es

-- | Translate an erased runtime term ('RTerm') to an untyped Scott-encoded lambda term ('LTerm').
rtermToLam :: Sig -> RTerm -> LTerm
rtermToLam _ (RVar x) = LVar x
rtermToLam sig (RLam b) = LLam (rtermToLam sig b)
rtermToLam sig (RApp f a) = LApp (rtermToLam sig f) (rtermToLam sig a)
rtermToLam sig (RBox b) = LLam (rtermToLam sig b)
rtermToLam sig (RUnbox e) = LApp (rtermToLam sig e) (LLam (LVar Zero))
rtermToLam sig (RCoLam b) = LLam (rtermToLam sig b)
rtermToLam sig (RCoApp e) = LApp (rtermToLam sig e) (LLam (LVar Zero))
rtermToLam sig (RCon d i ord es) = scottCon (conCount sig d) i (lowerArgs sig ord es)
rtermToLam sig (RCase e alts) = appList (rtermToLam sig e) (rtermsToLam sig alts)
rtermToLam sig (RCaseR e alts) = LApp (appList (rtermToLam sig e) (rtermsToLam sig alts)) (LLam (LVar Zero))
rtermToLam sig (RLet e b) = LApp (LLam (rtermToLam sig b)) (rtermToLam sig e)
rtermToLam sig (RFix b) = LApp LY (LLam (rtermToLam sig b))
rtermToLam _ (RIntAdd _ _ _) = LLam (LVar Zero)
rtermToLam _ (RCaseLit _ _ _ _) = LLam (LVar Zero)
rtermToLam _ (RLit _) = LLam (LVar Zero)
rtermToLam _ RAbsurd = LLam (LVar Zero)

-- | Translate a list of erased runtime terms to lambda terms.
rtermsToLam :: Sig -> List RTerm -> List LTerm
rtermsToLam _ [] = []
rtermsToLam sig (e : es) = rtermToLam sig e : rtermsToLam sig es
