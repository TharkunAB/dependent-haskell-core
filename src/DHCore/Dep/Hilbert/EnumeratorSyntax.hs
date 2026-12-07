{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plain algebraic syntax, Hilbert First-Order Logic checker, Peano
Arithmetic (@PA@) and Zermelo-Fraenkel (@ZF@) axiom tables, and Cantor-coded
contradiction enumerator for Track 2 (@BB_BLC@ / @BB_iota@).

Kept in a dedicated plain-ADT module so every FOL syntax operation, Cantor
encoder/decoder, axiom table, and enumerator predicate exports compiled source
tables before "DHCore.Dep.Hilbert.Enumerator" proves two-way soundness and
completeness ('haltsAtSound', 'haltsAtComplete') and compile-time halting on
an inconsistent theory ('inconsistentHaltsAt5').
-}
module DHCore.Dep.Hilbert.EnumeratorSyntax (
    -- * First-order terms, formulas, and derived connectives
    FOLTerm (..),
    FOLForm (..),
    fNot (..),
    fAnd (..),
    fOr (..),
    fIff (..),
    fEx (..),

    -- * De Bruijn shifting, substitution, and structural equality
    shiftFTerm (..),
    shiftFForm (..),
    substFTermVar (..),
    substFTerm (..),
    substFForm (..),
    eqFTerm (..),
    eqFForm (..),

    -- * First-order theories (Inconsistent, PA, ZF) and axiom tables
    TheoryTag (..),
    paAxiomList (..),
    zfAxiomList (..),
    inconsistentAxiomList (..),
    theoryAxiomList (..),
    lookupFForm (..),
    paInductionSchema (..),
    zfSeparationSchema (..),
    zfReplacementSchema (..),

    -- * Hilbert FOL proof objects and total proof checker
    FOLProof (..),
    checkFOLMPArgs (..),
    checkFOLMP (..),
    checkFOLGen (..),
    checkFOLTheoryAx (..),
    checkPAInd (..),
    checkZFSep (..),
    checkZFRep (..),
    checkFOLProof (..),
    isJustFBot (..),

    -- * Cantor coding of FOLTerm, FOLForm, and FOLProof into Nat
    encodeFOLTerm (..),
    decodeFOLTermTag (..),
    decodeFOLTermAt (..),
    decodeFOLTerm (..),
    encodeFOLForm (..),
    decodeFOLFormTag (..),
    decodeFOLFormAt (..),
    decodeFOLForm (..),
    encodeFOLProof (..),
    decodeFOLProofTag (..),
    decodeFOLProofAt (..),
    decodeFOLProof (..),
    haltsAt (..),
) where

import DHCore.Dep.Hilbert.CantorSyntax (fst2 (..), pair (..), snd2 (..), unpair (..))
import DHCore.Dep.Hilbert.Syntax (andBool (..))
import DHCore.Type (shiftVar (..), thick (..))
import Data.Nat.Dependent (Nat (..), eqNat (..))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Minimal Hilbert FOL, PA/ZF axioms, and Cantor contradiction enumeration]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
To relate Busy Beaver thresholds directly to foundational consistency
(@BB_BLC(PA)@, @BB_BLC(ZF)@, @BB_iota(PA)@, @BB_iota(ZF)@), we define a
self-contained minimal classical Hilbert First-Order Logic with:

  * Primitive connectives: falsum ('FBot'), equality ('FEq'), set membership
    ('FMem'), implication ('FImp'), and universal quantification ('FAll').
    All other connectives ('fNot', 'fAnd', 'fOr', 'fIff', 'fEx') expand
    definitionally.
  * Standard Hilbert-Bernays / Mendelson logical axiom schemes: @K@, @S@,
    double-negation elimination (@DNE@), universal instantiation (@UI@),
    quantifier distribution (@AllImp@), vacuous quantification (@AllVac@),
    and equality reflexivity / symmetry / transitivity / Leibniz congruence.
  * Two inference rules: Modus Ponens ('PMP') and Generalization ('PGen').
  * Three theories ('TheoryTag'):
      1. 'ThInconsistent': @{0 = 0, (0 = 0) -> Bot}@ (provably contradicts at
         Cantor index @5@!).
      2. 'ThPA': Peano Arithmetic (6 algebraic axioms for @0, S, +, *@ plus
         the full first-order induction scheme 'paInductionSchema').
      3. 'ThZF': Zermelo-Fraenkel Set Theory (Extensionality, Empty Set,
         Pairing, Union, Power Set, Infinity, Foundation plus the full
         first-order Separation and Replacement schemes).

'encodeFOLProof' and 'decodeFOLProof' encode every finite 'FOLProof' into
'Nat' using the verified Cantor bijection from "DHCore.Dep.Hilbert.Cantor".
'haltsAt th n' decodes proof number @n@, checks it with 'checkFOLProof th',
and tests whether it proves 'FBot'. In "DHCore.Dep.Hilbert.Enumerator",
'haltsAtSound' and 'haltsAtComplete' prove:

  @DerivesFOL th FBot  <==>  exists n. haltsAt th n == True@

Hence a dovetailing search over @n = 0, 1, 2, ...@ halts if and only if
theory @th@ is inconsistent.
-}

-- | First-order terms (de Bruijn variables + Peano arithmetic constructors @0, S, +, *@).
data FOLTerm
    = FTVar Nat
    | FTZero
    | FTSucc FOLTerm
    | FTAdd FOLTerm FOLTerm
    | FTMul FOLTerm FOLTerm
    deriving (Eq, Show)

-- | First-order formulas with falsum, equality, membership, implication, and universal quantifier.
data FOLForm
    = FBot
    | FEq FOLTerm FOLTerm
    | FMem FOLTerm FOLTerm
    | FImp FOLForm FOLForm
    | FAll FOLForm
    deriving (Eq, Show)

-- | Classical negation @~a = a -> Bot@.
fNot :: FOLForm -> FOLForm
fNot a = FImp a FBot

-- | Classical conjunction @a /\ b = ~(a -> ~b)@.
fAnd :: FOLForm -> FOLForm -> FOLForm
fAnd a b = fNot (FImp a (fNot b))

-- | Classical disjunction @a \/ b = ~a -> b@.
fOr :: FOLForm -> FOLForm -> FOLForm
fOr a b = FImp (fNot a) b

-- | Classical biconditional @a <-> b = (a -> b) /\ (b -> a)@.
fIff :: FOLForm -> FOLForm -> FOLForm
fIff a b = fAnd (FImp a b) (FImp b a)

-- | Classical existential quantifier @exists x. a = ~ forall x. ~a@.
fEx :: FOLForm -> FOLForm
fEx a = fNot (FAll (fNot a))

--------------------------------------------------------------------------------
-- Shifting, capture-avoiding substitution, and structural equality
--------------------------------------------------------------------------------

-- | Shift free de Bruijn variables @>= c@ in an 'FOLTerm' up by 1.
shiftFTerm :: Nat -> FOLTerm -> FOLTerm
shiftFTerm c (FTVar x) = FTVar (shiftVar c x)
shiftFTerm _ FTZero = FTZero
shiftFTerm c (FTSucc t) = FTSucc (shiftFTerm c t)
shiftFTerm c (FTAdd t u) = FTAdd (shiftFTerm c t) (shiftFTerm c u)
shiftFTerm c (FTMul t u) = FTMul (shiftFTerm c t) (shiftFTerm c u)

-- | Shift free de Bruijn variables @>= c@ in an 'FOLForm' up by 1.
shiftFForm :: Nat -> FOLForm -> FOLForm
shiftFForm _ FBot = FBot
shiftFForm c (FEq t u) = FEq (shiftFTerm c t) (shiftFTerm c u)
shiftFForm c (FMem t u) = FMem (shiftFTerm c t) (shiftFTerm c u)
shiftFForm c (FImp a b) = FImp (shiftFForm c a) (shiftFForm c b)
shiftFForm c (FAll a) = FAll (shiftFForm (Succ c) a)

-- | Variable-substitution helper for 'substFTerm'.
substFTermVar :: FOLTerm -> Maybe Nat -> FOLTerm
substFTermVar u Nothing = u
substFTermVar _ (Just y) = FTVar y

-- | Substitute term @u@ for de Bruijn variable @c@ in an 'FOLTerm'.
substFTerm :: Nat -> FOLTerm -> FOLTerm -> FOLTerm
substFTerm c u (FTVar x) = substFTermVar u (thick c x)
substFTerm _ _ FTZero = FTZero
substFTerm c u (FTSucc t) = FTSucc (substFTerm c u t)
substFTerm c u (FTAdd t v) = FTAdd (substFTerm c u t) (substFTerm c u v)
substFTerm c u (FTMul t v) = FTMul (substFTerm c u t) (substFTerm c u v)

-- | Capture-avoiding substitution of term @u@ for variable @c@ in an 'FOLForm'.
substFForm :: Nat -> FOLTerm -> FOLForm -> FOLForm
substFForm _ _ FBot = FBot
substFForm c u (FEq t v) = FEq (substFTerm c u t) (substFTerm c u v)
substFForm c u (FMem t v) = FMem (substFTerm c u t) (substFTerm c u v)
substFForm c u (FImp a b) = FImp (substFForm c u a) (substFForm c u b)
substFForm c u (FAll a) = FAll (substFForm (Succ c) (shiftFTerm Zero u) a)

-- | Structural equality on 'FOLTerm'.
eqFTerm :: FOLTerm -> FOLTerm -> Bool
eqFTerm (FTVar x) (FTVar y) = eqNat x y
eqFTerm FTZero FTZero = True
eqFTerm (FTSucc t1) (FTSucc t2) = eqFTerm t1 t2
eqFTerm (FTAdd a1 b1) (FTAdd a2 b2) = andBool (eqFTerm a1 a2) (eqFTerm b1 b2)
eqFTerm (FTMul a1 b1) (FTMul a2 b2) = andBool (eqFTerm a1 a2) (eqFTerm b1 b2)
eqFTerm (FTVar _) FTZero = False
eqFTerm (FTVar _) (FTSucc _) = False
eqFTerm (FTVar _) (FTAdd _ _) = False
eqFTerm (FTVar _) (FTMul _ _) = False
eqFTerm FTZero (FTVar _) = False
eqFTerm FTZero (FTSucc _) = False
eqFTerm FTZero (FTAdd _ _) = False
eqFTerm FTZero (FTMul _ _) = False
eqFTerm (FTSucc _) (FTVar _) = False
eqFTerm (FTSucc _) FTZero = False
eqFTerm (FTSucc _) (FTAdd _ _) = False
eqFTerm (FTSucc _) (FTMul _ _) = False
eqFTerm (FTAdd _ _) (FTVar _) = False
eqFTerm (FTAdd _ _) FTZero = False
eqFTerm (FTAdd _ _) (FTSucc _) = False
eqFTerm (FTAdd _ _) (FTMul _ _) = False
eqFTerm (FTMul _ _) (FTVar _) = False
eqFTerm (FTMul _ _) FTZero = False
eqFTerm (FTMul _ _) (FTSucc _) = False
eqFTerm (FTMul _ _) (FTAdd _ _) = False

-- | Structural equality on 'FOLForm'.
eqFForm :: FOLForm -> FOLForm -> Bool
eqFForm FBot FBot = True
eqFForm (FEq a1 b1) (FEq a2 b2) = andBool (eqFTerm a1 a2) (eqFTerm b1 b2)
eqFForm (FMem a1 b1) (FMem a2 b2) = andBool (eqFTerm a1 a2) (eqFTerm b1 b2)
eqFForm (FImp a1 b1) (FImp a2 b2) = andBool (eqFForm a1 a2) (eqFForm b1 b2)
eqFForm (FAll a1) (FAll a2) = eqFForm a1 a2
eqFForm FBot (FEq _ _) = False
eqFForm FBot (FMem _ _) = False
eqFForm FBot (FImp _ _) = False
eqFForm FBot (FAll _) = False
eqFForm (FEq _ _) FBot = False
eqFForm (FEq _ _) (FMem _ _) = False
eqFForm (FEq _ _) (FImp _ _) = False
eqFForm (FEq _ _) (FAll _) = False
eqFForm (FMem _ _) FBot = False
eqFForm (FMem _ _) (FEq _ _) = False
eqFForm (FMem _ _) (FImp _ _) = False
eqFForm (FMem _ _) (FAll _) = False
eqFForm (FImp _ _) FBot = False
eqFForm (FImp _ _) (FEq _ _) = False
eqFForm (FImp _ _) (FMem _ _) = False
eqFForm (FImp _ _) (FAll _) = False
eqFForm (FAll _) FBot = False
eqFForm (FAll _) (FEq _ _) = False
eqFForm (FAll _) (FMem _ _) = False
eqFForm (FAll _) (FImp _ _) = False

--------------------------------------------------------------------------------
-- First-order theories: Inconsistent demo, Peano Arithmetic (PA), and ZF
--------------------------------------------------------------------------------

-- | Target first-order theory for the contradiction enumerator.
data TheoryTag
    = ThInconsistent
    | ThPA
    | ThZF
    deriving (Eq, Show)

-- | Contradictory 2-axiom theory @{0 = 0, (0 = 0) -> Bot}@ for live halting verification.
inconsistentAxiomList :: Nat -> List FOLForm
inconsistentAxiomList _ =
    [ FEq FTZero FTZero
    , FImp (FEq FTZero FTZero) FBot
    ]

-- | Six finite base axioms of Peano Arithmetic (@S x != 0@, injectivity of @S@, @+@ and @*@ recursions).
paAxiomList :: Nat -> List FOLForm
paAxiomList _ =
    [ FAll (fNot (FEq (FTSucc (FTVar Zero)) FTZero))
    , FAll (FAll (FImp (FEq (FTSucc (FTVar (Succ Zero))) (FTSucc (FTVar Zero))) (FEq (FTVar (Succ Zero)) (FTVar Zero))))
    , FAll (FEq (FTAdd (FTVar Zero) FTZero) (FTVar Zero))
    , FAll (FAll (FEq (FTAdd (FTVar (Succ Zero)) (FTSucc (FTVar Zero))) (FTSucc (FTAdd (FTVar (Succ Zero)) (FTVar Zero)))))
    , FAll (FEq (FTMul (FTVar Zero) FTZero) FTZero)
    , FAll (FAll (FEq (FTMul (FTVar (Succ Zero)) (FTSucc (FTVar Zero))) (FTAdd (FTMul (FTVar (Succ Zero)) (FTVar Zero)) (FTVar (Succ Zero)))))
    ]

-- | Seven finite base axioms of Zermelo-Fraenkel Set Theory (Ext, Empty, Pair, Union, Power, Infinity, Foundation).
zfAxiomList :: Nat -> List FOLForm
zfAxiomList _ =
    [ -- 0: Extensionality: forall x y. (forall z. z in x <-> z in y) -> x = y
      FAll
        ( FAll
            ( FImp
                (FAll (fIff (FMem (FTVar Zero) (FTVar (Succ (Succ Zero)))) (FMem (FTVar Zero) (FTVar (Succ Zero)))))
                (FEq (FTVar (Succ Zero)) (FTVar Zero))
            )
        )
    , -- 1: Empty Set: exists e. forall x. ~(x in e)
      fEx (FAll (fNot (FMem (FTVar Zero) (FTVar (Succ Zero)))))
    , -- 2: Pairing: forall x y. exists p. forall z. z in p <-> (z = x \/ z = y)
      FAll
        ( FAll
            ( fEx
                ( FAll
                    ( fIff
                        (FMem (FTVar Zero) (FTVar (Succ Zero)))
                        (fOr (FEq (FTVar Zero) (FTVar (Succ (Succ (Succ Zero))))) (FEq (FTVar Zero) (FTVar (Succ (Succ Zero)))))
                    )
                )
            )
        )
    , -- 3: Union: forall f. exists u. forall x. x in u <-> exists y. y in f /\ x in y
      FAll
        ( fEx
            ( FAll
                ( fIff
                    (FMem (FTVar Zero) (FTVar (Succ Zero)))
                    (fEx (fAnd (FMem (FTVar Zero) (FTVar (Succ (Succ (Succ Zero))))) (FMem (FTVar (Succ Zero)) (FTVar Zero))))
                )
            )
        )
    , -- 4: Power Set: forall x. exists p. forall y. y in p <-> (forall z. z in y -> z in x)
      FAll
        ( fEx
            ( FAll
                ( fIff
                    (FMem (FTVar Zero) (FTVar (Succ Zero)))
                    (FAll (FImp (FMem (FTVar Zero) (FTVar (Succ Zero))) (FMem (FTVar Zero) (FTVar (Succ (Succ (Succ Zero)))))))
                )
            )
        )
    , -- 5: Infinity: exists i. (exists e. e in i /\ forall z. ~(z in e)) /\ forall x. x in i -> exists y. y in i /\ forall z. z in y <-> (z in x \/ z = x)
      fEx
        ( fAnd
            (fEx (fAnd (FMem (FTVar Zero) (FTVar (Succ Zero))) (FAll (fNot (FMem (FTVar Zero) (FTVar (Succ Zero)))))))
            ( FAll
                ( FImp
                    (FMem (FTVar Zero) (FTVar (Succ Zero)))
                    ( fEx
                        ( fAnd
                            (FMem (FTVar Zero) (FTVar (Succ (Succ Zero))))
                            ( FAll
                                ( fIff
                                    (FMem (FTVar Zero) (FTVar (Succ Zero)))
                                    (fOr (FMem (FTVar Zero) (FTVar (Succ (Succ Zero)))) (FEq (FTVar Zero) (FTVar (Succ (Succ Zero)))))
                                )
                            )
                        )
                    )
                )
            )
        )
    , -- 6: Foundation: forall x. (exists y. y in x) -> exists y. y in x /\ forall z. ~(z in y /\ z in x)
      FAll
        ( FImp
            (fEx (FMem (FTVar Zero) (FTVar (Succ Zero))))
            ( fEx
                ( fAnd
                    (FMem (FTVar Zero) (FTVar (Succ Zero)))
                    (FAll (fNot (fAnd (FMem (FTVar Zero) (FTVar (Succ Zero))) (FMem (FTVar Zero) (FTVar (Succ (Succ Zero)))))))
                )
            )
        )
    ]

-- | Dispatch finite base axiom list by 'TheoryTag'.
theoryAxiomList :: TheoryTag -> List FOLForm
theoryAxiomList ThInconsistent = inconsistentAxiomList Zero
theoryAxiomList ThPA = paAxiomList Zero
theoryAxiomList ThZF = zfAxiomList Zero

-- | Index into a finite axiom list.
lookupFForm :: Nat -> List FOLForm -> Maybe FOLForm
lookupFForm _ [] = Nothing
lookupFForm Zero (f : _) = Just f
lookupFForm (Succ i) (_ : fs) = lookupFForm i fs

-- | Peano Arithmetic induction scheme instance for formula @phi@ (free variable 0 is induction variable).
paInductionSchema :: FOLForm -> FOLForm
paInductionSchema phi =
    FImp
        (substFForm Zero FTZero phi)
        (FImp (FAll (FImp phi (substFForm Zero (FTSucc (FTVar Zero)) (shiftFForm (Succ Zero) phi)))) (FAll phi))

-- | ZF Separation scheme instance for predicate @phi@ (variable 0 is element @x@, shifted past @B@ and @A@).
zfSeparationSchema :: FOLForm -> FOLForm
zfSeparationSchema phi =
    FAll
        ( fEx
            ( FAll
                ( fIff
                    (FMem (FTVar Zero) (FTVar (Succ Zero)))
                    (fAnd (FMem (FTVar Zero) (FTVar (Succ (Succ Zero)))) (shiftFForm (Succ Zero) (shiftFForm (Succ Zero) phi)))
                )
            )
        )

-- | ZF Replacement scheme instance for functional relation @phi(x=1, y=0)@.
zfReplacementSchema :: FOLForm -> FOLForm
zfReplacementSchema phi =
    FAll
        ( FImp
            ( FAll
                ( FImp
                    (FMem (FTVar Zero) (FTVar (Succ Zero)))
                    ( FAll
                        ( FAll
                            ( FImp
                                (substFForm Zero (FTVar (Succ Zero)) (shiftFForm (Succ Zero) (shiftFForm (Succ Zero) phi)))
                                ( FImp
                                    (substFForm Zero (FTVar Zero) (shiftFForm (Succ Zero) (shiftFForm (Succ Zero) phi)))
                                    (FEq (FTVar (Succ Zero)) (FTVar Zero))
                                )
                            )
                        )
                    )
                )
            )
            ( fEx
                ( FAll
                    ( fIff
                        (FMem (FTVar Zero) (FTVar (Succ Zero)))
                        ( fEx
                            ( fAnd
                                (FMem (FTVar Zero) (FTVar (Succ (Succ (Succ Zero)))))
                                (shiftFForm (Succ (Succ Zero)) (shiftFForm (Succ (Succ Zero)) phi))
                            )
                        )
                    )
                )
            )
        )

--------------------------------------------------------------------------------
-- Hilbert FOL proof trees and total proof checker
--------------------------------------------------------------------------------

-- | Finite Hilbert First-Order Logic derivation tree.
data FOLProof
    = PAxTheory Nat
    | PAxPAInd FOLForm
    | PAxZFSep FOLForm
    | PAxZFRep FOLForm
    | PAxK FOLForm FOLForm
    | PAxS FOLForm FOLForm FOLForm
    | PAxDNE FOLForm
    | PAxUI FOLForm FOLTerm
    | PAxAllImp FOLForm FOLForm
    | PAxAllVac FOLForm
    | PAxEqRefl
    | PAxEqSym
    | PAxEqTrans
    | PAxEqCong FOLForm FOLTerm FOLTerm
    | PMP FOLProof FOLProof
    | PGen FOLProof
    deriving (Eq, Show)

-- | Check Modus Ponens on resolved premise formulas.
checkFOLMPArgs :: FOLForm -> Bool -> Maybe FOLForm
checkFOLMPArgs b True = Just b
checkFOLMPArgs _ False = Nothing

-- | Modus Ponens helper for 'checkFOLProof'.
checkFOLMP :: Maybe FOLForm -> Maybe FOLForm -> Maybe FOLForm
checkFOLMP Nothing _ = Nothing
checkFOLMP (Just (FImp a b)) (Just a') = checkFOLMPArgs b (eqFForm a a')
checkFOLMP (Just (FImp _ _)) Nothing = Nothing
checkFOLMP (Just FBot) _ = Nothing
checkFOLMP (Just (FEq _ _)) _ = Nothing
checkFOLMP (Just (FMem _ _)) _ = Nothing
checkFOLMP (Just (FAll _)) _ = Nothing

-- | Generalization helper for 'checkFOLProof'.
checkFOLGen :: Maybe FOLForm -> Maybe FOLForm
checkFOLGen Nothing = Nothing
checkFOLGen (Just a) = Just (FAll a)

-- | Look up finite axiom #i in theory @th@.
checkFOLTheoryAx :: TheoryTag -> Nat -> Maybe FOLForm
checkFOLTheoryAx th i = lookupFForm i (theoryAxiomList th)

-- | Gate PA induction scheme to 'ThPA'.
checkPAInd :: TheoryTag -> FOLForm -> Maybe FOLForm
checkPAInd ThPA phi = Just (paInductionSchema phi)
checkPAInd ThInconsistent _ = Nothing
checkPAInd ThZF _ = Nothing

-- | Gate ZF separation scheme to 'ThZF'.
checkZFSep :: TheoryTag -> FOLForm -> Maybe FOLForm
checkZFSep ThZF phi = Just (zfSeparationSchema phi)
checkZFSep ThInconsistent _ = Nothing
checkZFSep ThPA _ = Nothing

-- | Gate ZF replacement scheme to 'ThZF'.
checkZFRep :: TheoryTag -> FOLForm -> Maybe FOLForm
checkZFRep ThZF phi = Just (zfReplacementSchema phi)
checkZFRep ThInconsistent _ = Nothing
checkZFRep ThPA _ = Nothing

-- | Total proof checker for Hilbert First-Order Logic in theory @th@.
checkFOLProof :: TheoryTag -> FOLProof -> Maybe FOLForm
checkFOLProof th (PAxTheory i) = checkFOLTheoryAx th i
checkFOLProof th (PAxPAInd phi) = checkPAInd th phi
checkFOLProof th (PAxZFSep phi) = checkZFSep th phi
checkFOLProof th (PAxZFRep phi) = checkZFRep th phi
checkFOLProof _ (PAxK a b) = Just (FImp a (FImp b a))
checkFOLProof _ (PAxS a b c) = Just (FImp (FImp a (FImp b c)) (FImp (FImp a b) (FImp a c)))
checkFOLProof _ (PAxDNE a) = Just (FImp (FImp (FImp a FBot) FBot) a)
checkFOLProof _ (PAxUI phi t) = Just (FImp (FAll phi) (substFForm Zero t phi))
checkFOLProof _ (PAxAllImp a b) = Just (FImp (FAll (FImp a b)) (FImp (FAll a) (FAll b)))
checkFOLProof _ (PAxAllVac a) = Just (FImp a (FAll (shiftFForm Zero a)))
checkFOLProof _ PAxEqRefl = Just (FAll (FEq (FTVar Zero) (FTVar Zero)))
checkFOLProof _ PAxEqSym = Just (FAll (FAll (FImp (FEq (FTVar (Succ Zero)) (FTVar Zero)) (FEq (FTVar Zero) (FTVar (Succ Zero))))))
checkFOLProof _ PAxEqTrans =
    Just
        ( FAll
            ( FAll
                ( FAll
                    ( FImp
                        (FEq (FTVar (Succ (Succ Zero))) (FTVar (Succ Zero)))
                        (FImp (FEq (FTVar (Succ Zero)) (FTVar Zero)) (FEq (FTVar (Succ (Succ Zero))) (FTVar Zero)))
                    )
                )
            )
        )
checkFOLProof _ (PAxEqCong phi t u) = Just (FImp (FEq t u) (FImp (substFForm Zero t phi) (substFForm Zero u phi)))
checkFOLProof th (PMP p1 p2) = checkFOLMP (checkFOLProof th p1) (checkFOLProof th p2)
checkFOLProof th (PGen p) = checkFOLGen (checkFOLProof th p)

-- | Test whether a proof checker result is @Just FBot@ (a contradiction).
isJustFBot :: Maybe FOLForm -> Bool
isJustFBot (Just FBot) = True
isJustFBot (Just (FEq _ _)) = False
isJustFBot (Just (FMem _ _)) = False
isJustFBot (Just (FImp _ _)) = False
isJustFBot (Just (FAll _)) = False
isJustFBot Nothing = False

--------------------------------------------------------------------------------
-- Cantor coding of FOLTerm, FOLForm, and FOLProof into Nat
--------------------------------------------------------------------------------

-- | Injective Cantor encoding of 'FOLTerm' into 'Nat'.
encodeFOLTerm :: FOLTerm -> Nat
encodeFOLTerm FTZero = Zero
encodeFOLTerm (FTVar x) = Succ (pair Zero x)
encodeFOLTerm (FTSucc t) = Succ (pair (Succ Zero) (encodeFOLTerm t))
encodeFOLTerm (FTAdd t u) = Succ (pair (Succ (Succ Zero)) (pair (encodeFOLTerm t) (encodeFOLTerm u)))
encodeFOLTerm (FTMul t u) = Succ (pair (Succ (Succ (Succ Zero))) (pair (encodeFOLTerm t) (encodeFOLTerm u)))

-- | Decode tagged 'FOLTerm' pair under fuel @k@.
decodeFOLTermTag :: Nat -> Tuple2 Nat Nat -> FOLTerm
decodeFOLTermTag _ (Zero, x) = FTVar x
decodeFOLTermTag k (Succ Zero, p) = FTSucc (decodeFOLTermAt k p)
decodeFOLTermTag k (Succ (Succ Zero), p) =
    FTAdd (decodeFOLTermAt k (fst2 (unpair p))) (decodeFOLTermAt k (snd2 (unpair p)))
decodeFOLTermTag k (Succ (Succ (Succ Zero)), p) =
    FTMul (decodeFOLTermAt k (fst2 (unpair p))) (decodeFOLTermAt k (snd2 (unpair p)))
decodeFOLTermTag _ (Succ (Succ (Succ (Succ _))), _) = FTZero

-- | Fuel-bounded Cantor decoder for 'FOLTerm'.
decodeFOLTermAt :: Nat -> Nat -> FOLTerm
decodeFOLTermAt Zero _ = FTZero
decodeFOLTermAt (Succ _) Zero = FTZero
decodeFOLTermAt (Succ k) (Succ n) = decodeFOLTermTag k (unpair n)

-- | Surjective Cantor decoder from 'Nat' to 'FOLTerm'.
decodeFOLTerm :: Nat -> FOLTerm
decodeFOLTerm n = decodeFOLTermAt (Succ n) n

-- | Injective Cantor encoding of 'FOLForm' into 'Nat'.
encodeFOLForm :: FOLForm -> Nat
encodeFOLForm FBot = Zero
encodeFOLForm (FEq t u) = Succ (pair Zero (pair (encodeFOLTerm t) (encodeFOLTerm u)))
encodeFOLForm (FMem t u) = Succ (pair (Succ Zero) (pair (encodeFOLTerm t) (encodeFOLTerm u)))
encodeFOLForm (FImp a b) = Succ (pair (Succ (Succ Zero)) (pair (encodeFOLForm a) (encodeFOLForm b)))
encodeFOLForm (FAll a) = Succ (pair (Succ (Succ (Succ Zero))) (encodeFOLForm a))

-- | Decode tagged 'FOLForm' pair under fuel @k@.
decodeFOLFormTag :: Nat -> Tuple2 Nat Nat -> FOLForm
decodeFOLFormTag _ (Zero, p) = FEq (decodeFOLTerm (fst2 (unpair p))) (decodeFOLTerm (snd2 (unpair p)))
decodeFOLFormTag _ (Succ Zero, p) = FMem (decodeFOLTerm (fst2 (unpair p))) (decodeFOLTerm (snd2 (unpair p)))
decodeFOLFormTag k (Succ (Succ Zero), p) =
    FImp (decodeFOLFormAt k (fst2 (unpair p))) (decodeFOLFormAt k (snd2 (unpair p)))
decodeFOLFormTag k (Succ (Succ (Succ Zero)), p) = FAll (decodeFOLFormAt k p)
decodeFOLFormTag _ (Succ (Succ (Succ (Succ _))), _) = FBot

-- | Fuel-bounded Cantor decoder for 'FOLForm'.
decodeFOLFormAt :: Nat -> Nat -> FOLForm
decodeFOLFormAt Zero _ = FBot
decodeFOLFormAt (Succ _) Zero = FBot
decodeFOLFormAt (Succ k) (Succ n) = decodeFOLFormTag k (unpair n)

-- | Surjective Cantor decoder from 'Nat' to 'FOLForm'.
decodeFOLForm :: Nat -> FOLForm
decodeFOLForm n = decodeFOLFormAt (Succ n) n

-- | Injective Cantor encoding of 'FOLProof' into 'Nat' (placing @PMP (PAxTheory 1) (PAxTheory 0)@ at index @5@).
encodeFOLProof :: FOLProof -> Nat
encodeFOLProof (PAxTheory Zero) = Zero
encodeFOLProof (PAxTheory (Succ Zero)) = Succ Zero
encodeFOLProof (PAxTheory (Succ (Succ i))) = Succ (Succ (pair (Succ (Succ Zero)) i))
encodeFOLProof (PMP p1 p2) = Succ (Succ (pair Zero (pair (encodeFOLProof p1) (encodeFOLProof p2))))
encodeFOLProof (PGen p) = Succ (Succ (pair (Succ Zero) (encodeFOLProof p)))
encodeFOLProof (PAxPAInd phi) = Succ (Succ (pair (Succ (Succ (Succ Zero))) (encodeFOLForm phi)))
encodeFOLProof (PAxZFSep phi) = Succ (Succ (pair (Succ (Succ (Succ (Succ Zero)))) (encodeFOLForm phi)))
encodeFOLProof (PAxZFRep phi) = Succ (Succ (pair (Succ (Succ (Succ (Succ (Succ Zero))))) (encodeFOLForm phi)))
encodeFOLProof (PAxK a b) =
    Succ (Succ (pair (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) (pair (encodeFOLForm a) (encodeFOLForm b))))
encodeFOLProof (PAxS a b c) =
    Succ
        ( Succ
            ( pair
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
                (pair (encodeFOLForm a) (pair (encodeFOLForm b) (encodeFOLForm c)))
            )
        )
encodeFOLProof (PAxDNE a) =
    Succ (Succ (pair (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) (encodeFOLForm a)))
encodeFOLProof (PAxUI phi t) =
    Succ
        ( Succ
            ( pair
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
                (pair (encodeFOLForm phi) (encodeFOLTerm t))
            )
        )
encodeFOLProof (PAxAllImp a b) =
    Succ
        ( Succ
            ( pair
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
                (pair (encodeFOLForm a) (encodeFOLForm b))
            )
        )
encodeFOLProof (PAxAllVac a) =
    Succ
        ( Succ
            ( pair
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))
                (encodeFOLForm a)
            )
        )
encodeFOLProof PAxEqRefl =
    Succ (Succ (pair (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) Zero))
encodeFOLProof PAxEqSym =
    Succ
        ( Succ
            ( pair
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))
                Zero
            )
        )
encodeFOLProof PAxEqTrans =
    Succ
        ( Succ
            ( pair
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))
                Zero
            )
        )
encodeFOLProof (PAxEqCong phi t u) =
    Succ
        ( Succ
            ( pair
                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))
                (pair (encodeFOLForm phi) (pair (encodeFOLTerm t) (encodeFOLTerm u)))
            )
        )

-- | Decode tagged 'FOLProof' pair under fuel @k@.
decodeFOLProofTag :: Nat -> Tuple2 Nat Nat -> FOLProof
decodeFOLProofTag k (Zero, p) =
    PMP (decodeFOLProofAt k (fst2 (unpair p))) (decodeFOLProofAt k (snd2 (unpair p)))
decodeFOLProofTag k (Succ Zero, p) = PGen (decodeFOLProofAt k p)
decodeFOLProofTag _ (Succ (Succ Zero), i) = PAxTheory (Succ (Succ i))
decodeFOLProofTag _ (Succ (Succ (Succ Zero)), p) = PAxPAInd (decodeFOLForm p)
decodeFOLProofTag _ (Succ (Succ (Succ (Succ Zero))), p) = PAxZFSep (decodeFOLForm p)
decodeFOLProofTag _ (Succ (Succ (Succ (Succ (Succ Zero)))), p) = PAxZFRep (decodeFOLForm p)
decodeFOLProofTag _ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))), p) =
    PAxK (decodeFOLForm (fst2 (unpair p))) (decodeFOLForm (snd2 (unpair p)))
decodeFOLProofTag _ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))), p) =
    PAxS
        (decodeFOLForm (fst2 (unpair p)))
        (decodeFOLForm (fst2 (unpair (snd2 (unpair p)))))
        (decodeFOLForm (snd2 (unpair (snd2 (unpair p)))))
decodeFOLProofTag _ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))), p) = PAxDNE (decodeFOLForm p)
decodeFOLProofTag _ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))), p) =
    PAxUI (decodeFOLForm (fst2 (unpair p))) (decodeFOLTerm (snd2 (unpair p)))
decodeFOLProofTag _ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))), p) =
    PAxAllImp (decodeFOLForm (fst2 (unpair p))) (decodeFOLForm (snd2 (unpair p)))
decodeFOLProofTag _ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))), p) = PAxAllVac (decodeFOLForm p)
decodeFOLProofTag _ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))), _) = PAxEqRefl
decodeFOLProofTag _ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))), _) = PAxEqSym
decodeFOLProofTag _ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))), _) = PAxEqTrans
decodeFOLProofTag _ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))), p) =
    PAxEqCong
        (decodeFOLForm (fst2 (unpair p)))
        (decodeFOLTerm (fst2 (unpair (snd2 (unpair p)))))
        (decodeFOLTerm (snd2 (unpair (snd2 (unpair p)))))
decodeFOLProofTag _ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ _))))))))))))))), _) = PAxEqRefl

-- | Fuel-bounded Cantor decoder for 'FOLProof'.
decodeFOLProofAt :: Nat -> Nat -> FOLProof
decodeFOLProofAt Zero _ = PAxEqRefl
decodeFOLProofAt (Succ _) Zero = PAxTheory Zero
decodeFOLProofAt (Succ _) (Succ Zero) = PAxTheory (Succ Zero)
decodeFOLProofAt (Succ k) (Succ (Succ n)) = decodeFOLProofTag k (unpair n)

-- | Surjective Cantor decoder from 'Nat' to 'FOLProof'.
decodeFOLProof :: Nat -> FOLProof
decodeFOLProof n = decodeFOLProofAt (Succ n) n

-- | Decidable step predicate of the dovetailing contradiction enumerator: @True@ iff proof @n@ derives @Bot@ in @th@.
haltsAt :: TheoryTag -> Nat -> Bool
haltsAt th n = isJustFBot (checkFOLProof th (decodeFOLProof n))
