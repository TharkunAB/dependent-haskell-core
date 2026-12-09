{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Open System T combinators and Turner/Curry bracket abstraction.

This module holds the plain algebraic syntax of open System T terms
('TOpen'), the bracket abstraction 'absTO' and the helpers that the
System T compiler uses to build open terms.

See Note [Open System T combinators and bracket abstraction].
-}
module Data.Logic.SystemT.Open.Dependent (
    -- * Open System T combinators and bracket abstraction
    TOpen (..),
    TIOpen,
    tIOpen,
    dropZeroTOVar (..),
    dropZeroTOAppJust (..),
    dropZeroTOApp (..),
    dropZeroTO (..),
    absTOVar (..),
    absTOAppPick (..),
    absTOAppVar (..),
    absTOApp (..),
    absTOPick (..),
    absTO (..),
    closeTO (..),
    nthTTerm (..),
    substTO (..),
    natToTOpen (..),
    zeroOfTOpen (..),
    recStepTO (..),
    appZOptApp (..),
    appZOpt (..),
    drop2ZPick2 (..),
    drop2ZPick1 (..),
    drop2ZTO (..),
    recStepOptPick2 (..),
    recStepOptPick1 (..),
    recStepOptTO (..),
    enumSwitchTO1 (..),
    enumSwitchTO (..),
    natCaseTO (..),
    natCaseRTO (..),
    matchCaseTO (..),
) where

import Data.Logic.Hilbert.OnePoint.Dependent (TTerm (..), TTy (..))
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

{- Note [Open System T combinators and bracket abstraction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
"Data.Logic.SystemT.Dependent" defines closed combinatory System T terms
('TTerm', 'HasSysT'). To compile open Dependent Core terms while keeping exact
1-to-1 de Bruijn alignment with the kernel context @g :: List Entry@,
'TOpen' adds de Bruijn variables ('TOVar') to the System T combinator basis.

'absTO' performs classic Turner/Curry bracket abstraction of variable @Zero@,
eliminating every binder into 'TOS' and 'TOK' without introducing any fixed-point
combinator. Every closed 'TOpen' converts directly to 'TTerm' via 'closeTO'.
-}

--------------------------------------------------------------------------------
-- Open System T combinators and bracket abstraction
--------------------------------------------------------------------------------

-- | Open Gödel System T combinators with de Bruijn variables (no @Y@).
data TOpen
    = TOVar Nat
    | TOS
    | TOK
    | TOZ
    | TOSucc
    | TORec
    | TOApp TOpen TOpen
    deriving (Eq, Show)

-- | Type-level abbreviation for open identity combinator @I = S K K@.
type TIOpen = TOApp (TOApp TOS TOK) TOK

-- | Derived identity combinator @I = S K K@ in 'TOpen'.
tIOpen :: TOpen
tIOpen = TOApp (TOApp TOS TOK) TOK

-- | Remove variable @Zero@ from a 'TOVar' node, decrementing remaining indices.
dropZeroTOVar :: Nat -> Maybe TOpen
dropZeroTOVar Zero = Nothing
dropZeroTOVar (Succ n) = Just (TOVar n)

-- | Combine a 'Just' function result with an argument result for 'dropZeroTO'.
dropZeroTOAppJust :: TOpen -> Maybe TOpen -> Maybe TOpen
dropZeroTOAppJust f' (Just e') = Just (TOApp f' e')
dropZeroTOAppJust _ Nothing = Nothing

-- | Combine 'dropZeroTO' results across an application node.
dropZeroTOApp :: Maybe TOpen -> Maybe TOpen -> Maybe TOpen
dropZeroTOApp (Just f') me = dropZeroTOAppJust f' me
dropZeroTOApp Nothing _ = Nothing

-- | Remove variable @Zero@ from an open term if it does not occur free.
dropZeroTO :: TOpen -> Maybe TOpen
dropZeroTO (TOVar n) = dropZeroTOVar n
dropZeroTO TOS = Just TOS
dropZeroTO TOK = Just TOK
dropZeroTO TOZ = Just TOZ
dropZeroTO TOSucc = Just TOSucc
dropZeroTO TORec = Just TORec
dropZeroTO (TOApp f e) = dropZeroTOApp (dropZeroTO f) (dropZeroTO e)

-- | Abstract de Bruijn variable @Zero@ from a 'TOVar' node.
absTOVar :: Nat -> TOpen
absTOVar Zero = TOApp (TOApp TOS TOK) TOK
absTOVar (Succ n) = TOApp TOK (TOVar n)

-- | Choose between eta-contraction @f'@ and @S af ae@ for @TOApp f (TOVar Zero)@.
absTOAppPick :: Maybe TOpen -> TOpen -> TOpen -> TOpen
absTOAppPick (Just f') _ _ = f'
absTOAppPick Nothing af ae = TOApp (TOApp TOS af) ae

-- | Dispatch eta-contraction on a 'TOVar' argument of an application.
absTOAppVar :: TOpen -> Nat -> TOpen -> TOpen -> TOpen
absTOAppVar f Zero af ae = absTOAppPick (dropZeroTO f) af ae
absTOAppVar _ (Succ _) af ae = TOApp (TOApp TOS af) ae

-- | Abstract variable @Zero@ from an application @TOApp f e@ in which @Zero@ occurs.
absTOApp :: TOpen -> TOpen -> TOpen -> TOpen -> TOpen
absTOApp f (TOVar n) af ae = absTOAppVar f n af ae
absTOApp _ TOS af ae = TOApp (TOApp TOS af) ae
absTOApp _ TOK af ae = TOApp (TOApp TOS af) ae
absTOApp _ TOZ af ae = TOApp (TOApp TOS af) ae
absTOApp _ TOSucc af ae = TOApp (TOApp TOS af) ae
absTOApp _ TORec af ae = TOApp (TOApp TOS af) ae
absTOApp _ (TOApp _ _) af ae = TOApp (TOApp TOS af) ae

-- | Choose between @K o'@ (when @Zero@ is unused) and the fallback abstraction.
absTOPick :: Maybe TOpen -> TOpen -> TOpen
absTOPick (Just o') _ = TOApp TOK o'
absTOPick Nothing fallback = fallback

{- | Abstract de Bruijn variable @Zero@ from an open System T combinator term,
applying the @K@-shortcut when @Zero@ is unused and eta-contraction on
@TOApp f (TOVar Zero)@ when @Zero@ is unused in @f@.
-}
absTO :: TOpen -> TOpen
absTO (TOVar n) = absTOVar n
absTO TOS = TOApp TOK TOS
absTO TOK = TOApp TOK TOK
absTO TOZ = TOApp TOK TOZ
absTO TOSucc = TOApp TOK TOSucc
absTO TORec = TOApp TOK TORec
absTO (TOApp f e) =
    absTOPick
        (dropZeroTO (TOApp f e))
        (absTOApp f e (absTO f) (absTO e))

-- | Convert a closed 'TOpen' term to a closed 'TTerm' (out-of-scope variables default to 'TZ').
closeTO :: TOpen -> TTerm
closeTO (TOVar _) = TZ
closeTO TOS = TS
closeTO TOK = TK
closeTO TOZ = TZ
closeTO TOSucc = TSucc
closeTO TORec = TRec
closeTO (TOApp f e) = TApp (closeTO f) (closeTO e)

-- | Look up a closing System T term at de Bruijn index @n@, defaulting to 'TZ'.
nthTTerm :: Nat -> List TTerm -> TTerm
nthTTerm _ [] = TZ
nthTTerm Zero (u : _) = u
nthTTerm (Succ n) (_ : us) = nthTTerm n us

-- | Close an open System T combinator term by substituting @us@ for 'TOVar'.
substTO :: List TTerm -> TOpen -> TTerm
substTO us (TOVar n) = nthTTerm n us
substTO _ TOS = TS
substTO _ TOK = TK
substTO _ TOZ = TZ
substTO _ TOSucc = TSucc
substTO _ TORec = TRec
substTO us (TOApp f e) = TApp (substTO us f) (substTO us e)

-- | Encode a Peano 'Nat' as an open System T numeral.
natToTOpen :: Nat -> TOpen
natToTOpen Zero = TOZ
natToTOpen (Succ n) = TOApp TOSucc (natToTOpen n)

-- | Canonical closed inhabitant of any System T type (used for vacuous 'Void' matches).
zeroOfTOpen :: TTy -> TOpen
zeroOfTOpen TNat = TOZ
zeroOfTOpen (TArr _ b) = TOApp TOK (zeroOfTOpen b)

-- | Adapt a curried step body @h :: res -> arg -> m -> res@ into @TRec@'s @m -> res -> res@.
recStepTO :: TOpen -> TOpen
recStepTO oH =
    TOApp
        ( TOApp
            TOS
            ( TOApp
                (TOApp TOS (TOApp TOK TOS))
                (TOApp (TOApp TOS (TOApp TOK (TOApp TOS oH))) (TOApp (TOApp TOS (TOApp TOK TOK)) TOSucc))
            )
        )
        TOK

-- | Dispatch @appZOpt@ on an application @TOApp f e@, collapsing @(K body) Z -> body@.
appZOptApp :: TOpen -> TOpen -> TOpen
appZOptApp TOK body = body
appZOptApp (TOVar x) e = TOApp (TOApp (TOVar x) e) TOZ
appZOptApp TOS e = TOApp (TOApp TOS e) TOZ
appZOptApp TOZ e = TOApp (TOApp TOZ e) TOZ
appZOptApp TOSucc e = TOApp (TOApp TOSucc e) TOZ
appZOptApp TORec e = TOApp (TOApp TORec e) TOZ
appZOptApp (TOApp f1 f2) e = TOApp (TOApp (TOApp f1 f2) e) TOZ

-- | Apply dummy 'TOZ' to an open term, collapsing @(K body) Z@ directly to @body@.
appZOpt :: TOpen -> TOpen
appZOpt (TOApp f e) = appZOptApp f e
appZOpt (TOVar x) = TOApp (TOVar x) TOZ
appZOpt TOS = TOApp TOS TOZ
appZOpt TOK = TOApp TOK TOZ
appZOpt TOZ = TOApp TOZ TOZ
appZOpt TOSucc = TOApp TOSucc TOZ
appZOpt TORec = TOApp TORec TOZ

-- | Second step of 'drop2ZTO'.
drop2ZPick2 :: TOpen -> Maybe TOpen -> TOpen
drop2ZPick2 _ (Just o2) = o2
drop2ZPick2 oZ Nothing = TOApp (TOApp (absTO (absTO oZ)) TOZ) TOZ

-- | First step of 'drop2ZTO'.
drop2ZPick1 :: TOpen -> Maybe TOpen -> TOpen
drop2ZPick1 oZ (Just o1) = drop2ZPick2 oZ (dropZeroTO o1)
drop2ZPick1 oZ Nothing = TOApp (TOApp (absTO (absTO oZ)) TOZ) TOZ

{- | Close two dummy leading 'TNat' variables in a primitive-recursion base
branch, dropping them directly when unused instead of emitting @(K (K oZ)) Z Z@.
-}
drop2ZTO :: TOpen -> TOpen
drop2ZTO oZ = drop2ZPick1 oZ (dropZeroTO oZ)

-- | Second step of 'recStepOptTO'.
recStepOptPick2 :: TOpen -> Maybe TOpen -> TOpen
recStepOptPick2 _ (Just o2) = TOApp TOK (absTO o2)
recStepOptPick2 oStep Nothing = recStepTO (absTO (absTO (absTO oStep)))

-- | First step of 'recStepOptTO'.
recStepOptPick1 :: TOpen -> Maybe TOpen -> TOpen
recStepOptPick1 oStep (Just o1) = recStepOptPick2 oStep (dropZeroTO o1)
recStepOptPick1 oStep Nothing = recStepTO (absTO (absTO (absTO oStep)))

{- | Compile a primitive-recursion step body @oStep@ (in context @m : n : r : g@)
into @TRec@'s @m -> r -> r@ step combinator, collapsing directly to @K (absTO o2)@
whenever @m@ and @n@ are unused.
-}
recStepOptTO :: TOpen -> TOpen
recStepOptTO oStep = recStepOptPick1 oStep (dropZeroTO oStep)

-- | Dispatch a non-empty list of finite-enumeration branch bodies.
enumSwitchTO1 :: TTy -> TOpen -> List TOpen -> TOpen
enumSwitchTO1 _ o0 [] = TOApp TOK o0
enumSwitchTO1 tR o0 (o1 : rest) =
    TOApp (TOApp TORec o0) (TOApp (TOApp TOS (TOApp TOK TOK)) (enumSwitchTO1 tR o1 rest))

{- | Compile a list of finite-enumeration branch bodies into a function
@TNat -> tR@ using iterated 'TORec'.
-}
enumSwitchTO :: TTy -> List TOpen -> TOpen
enumSwitchTO tR [] = TOApp TOK (zeroOfTOpen tR)
enumSwitchTO tR (o0 : rest) = enumSwitchTO1 tR o0 rest

-- | Compile an ordinary non-recursive 'Nat' case into @TRec oZ (S (K K) oS) oe@.
natCaseTO :: TOpen -> TOpen -> TOpen -> TOpen
natCaseTO oZ oS oe =
    TOApp (TOApp (TOApp TORec oZ) (TOApp (TOApp TOS (TOApp TOK TOK)) oS)) oe

-- | Compile a retained 'Nat' case into @TRec (oZ Z) (S (K K) (S oS (K Z))) oe@.
natCaseRTO :: TOpen -> TOpen -> TOpen -> TOpen
natCaseRTO oZ oS oe =
    TOApp
        ( TOApp
            (TOApp TORec (TOApp oZ TOZ))
            (TOApp (TOApp TOS (TOApp TOK TOK)) (TOApp (TOApp TOS oS) (TOApp TOK TOZ)))
        )
        oe

-- | Compile a 'TMatchability' case into @TRec om (K (K ou)) oe@.
matchCaseTO :: TOpen -> TOpen -> TOpen -> TOpen
matchCaseTO om ou oe =
    TOApp (TOApp (TOApp TORec om) (TOApp TOK (TOApp TOK ou))) oe
