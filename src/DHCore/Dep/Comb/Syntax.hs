{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Uniform combinator syntax ('CombOp', 'CombTerm'), MicroHs bracket
abstraction ('compileOpen', 'improveT', 'compileOpt'), CakeML-style
one-by-one combinator elimination passes ('elimOp', 'elimK4' .. 'elimI',
'lowerToSKIY', 'lowerToSKI', 'lowerToSK'), and complete development
('devComb').

Kept in a dedicated plain-ADT module so every function exports compiled
source tables before "DHCore.Dep.Comb.Confluence", "DHCore.Dep.Comb.Elim",
and "DHCore.Dep.Comb.Bracket" use them in types.
-}
module DHCore.Dep.Comb.Syntax (
    -- * MicroHs combinator basis and terms
    CombOp (..),
    CombTerm (..),
    opTag (..),
    tagToOp (..),
    eqNat (..),
    eqCombOp (..),
    orBool (..),
    andBool (..),
    memCombOp (..),
    chooseComb (..),
    chooseMaybe (..),
    fromMaybeComb (..),
    isComb (..),
    matchOpAppHead (..),
    matchOpApp (..),
    isOpOp (..),
    matchOpOpApp (..),
    elimOp (..),
    mapElimOp (..),
    appSpine (..),
    appSpineRev (..),
    probeListC (..),
    appProbesC (..),

    -- * Parallel substitution for open combinator terms
    lookupTailC (..),
    psubstComb (..),

    -- * Turner / MicroHs bracket abstraction
    aK (..),
    aS' (..),
    aC' (..),
    aB (..),
    aBAfterO (..),
    aBAfterY (..),
    aC (..),
    aCApp (..),
    aS (..),
    aSAfterK (..),
    aSK (..),
    aSNonK1 (..),
    aSCheckB (..),
    abstract0 (..),
    compileOpen (..),
    improveTApp (..),
    improveTOp (..),
    improveTKApp (..),
    improveTKApp2 (..),
    improveTKApp3 (..),
    improveT (..),
    compileOpt (..),

    -- * CakeML-style one-by-one combinator elimination
    defOf (..),
    elimK4 (..),
    elimK3 (..),
    elimK2 (..),
    elimO (..),
    elimJ (..),
    elimR (..),
    elimP (..),
    elimZ (..),
    elimU (..),
    elimA (..),
    elimC'B (..),
    elimC' (..),
    elimB' (..),
    elimS' (..),
    elimC (..),
    elimB (..),
    lowerToSKIBCY (..),
    lowerToSKIY (..),
    elimY (..),
    lowerToSKI (..),
    elimI (..),
    lowerToSK (..),

    -- * Complete development for Takahashi confluence
    devComb (..),
) where

import DHCore.Dep.Comb.Lambda (LTerm (..))
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

{- Note [CakeML-style one-by-one combinator elimination]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following Turner (1979), MicroHs (@MicroHs.Abstract@), and CakeML's multi-pass
compiler verification architecture (Kumar et al., POPL 2014), all 20 MicroHs
combinators share one uniform 'CombTerm' syntax and one orthogonal 20-rule
reduction relation ("DHCore.Dep.Comb.Confluence").

Lowering from the full 20-combinator MicroHs basis to pure @{S, K}@ factors
into 18 individual single-combinator elimination passes in strict topological
dependency order:

  K4 -> K3 -> K2 -> O -> J -> R -> P -> Z -> U -> A -> C'B -> C' -> B' -> S'
     -> C -> B -> (SKIY) -> Y -> (SKI) -> I -> (SK)

Each pass substitutes exactly one combinator @c@ by its defining term @defOf c@
over the remaining basis:

  K4  := Z K3                  (B K K3)
  K3  := Z K2                  (B K K2)
  K2  := Z K                   (B K K)
  O   := B (B K) P
  J   := Z U
  R   := C C
  P   := B C U
  Z   := B K
  U   := C I
  A   := K I
  C'B := C' B
  C'  := B (B C) B
  B'  := B B
  S'  := B (B S) B
  C   := S (B B S) (K K)
  B   := S (K S) K
  Y   := B (S I I) (C B (S I I))  (expanded in {S, K, I})
  I   := S K K

Using @K3 := Z K2@ and @K4 := Z K3@ aligns the canonical expansion with
MicroHs's 'improveT' rules @Z K2 -> K3@, @Z K3 -> K4@, @K (K2 x) -> K3 x@,
and @K (K3 x) -> K4 x@ using only intensional reduction (no extensionality
axioms).
-}

-- | All 20 MicroHs combinators in the unified combinator basis.
data CombOp
    = CS
    | CK
    | CI
    | CB
    | CC
    | CS'
    | CB'
    | CC'
    | CC'B
    | CA
    | CU
    | CZ
    | CP
    | CR
    | CO
    | CJ
    | CK2
    | CK3
    | CK4
    | CY
    deriving (Eq, Show)

-- | Combinator term with de Bruijn variables (for open bracket abstraction) and inert observation probes.
data CombTerm
    = CVar Nat
    | CComb CombOp
    | CProbe Nat
    | CApp CombTerm CombTerm
    deriving (Eq, Show)

-- | Inject 'CombOp' into Peano 'Nat' for linear-size decidable equality.
opTag :: CombOp -> Nat
opTag CS = Zero
opTag CK = Succ Zero
opTag CI = Succ (Succ Zero)
opTag CB = Succ (Succ (Succ Zero))
opTag CC = Succ (Succ (Succ (Succ Zero)))
opTag CS' = Succ (Succ (Succ (Succ (Succ Zero))))
opTag CB' = Succ (Succ (Succ (Succ (Succ (Succ Zero)))))
opTag CC' = Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))
opTag CC'B = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))
opTag CA = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))
opTag CU = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))
opTag CZ = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))
opTag CP = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))
opTag CR = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))
opTag CO = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))
opTag CJ = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))
opTag CK2 = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))
opTag CK3 = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))
opTag CK4 = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))
opTag CY = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))

-- | Left inverse of 'opTag' (defaulting out-of-range tags to 'CS').
tagToOp :: Nat -> CombOp
tagToOp Zero = CS
tagToOp (Succ Zero) = CK
tagToOp (Succ (Succ Zero)) = CI
tagToOp (Succ (Succ (Succ Zero))) = CB
tagToOp (Succ (Succ (Succ (Succ Zero)))) = CC
tagToOp (Succ (Succ (Succ (Succ (Succ Zero))))) = CS'
tagToOp (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) = CB'
tagToOp (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) = CC'
tagToOp (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) = CC'B
tagToOp (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))) = CA
tagToOp (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) = CU
tagToOp (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))) = CZ
tagToOp (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))) = CP
tagToOp (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))) = CR
tagToOp (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))) = CO
tagToOp (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))) = CJ
tagToOp (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))) = CK2
tagToOp (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))) = CK3
tagToOp (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))) = CK4
tagToOp (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))))))))))))))) = CY
tagToOp _ = CS

-- | Boolean equality on Peano 'Nat'.
eqNat :: Nat -> Nat -> Bool
eqNat Zero Zero = True
eqNat (Succ m) (Succ n) = eqNat m n
eqNat _ _ = False

-- | Boolean equality on 'CombOp'.
eqCombOp :: CombOp -> CombOp -> Bool
eqCombOp a b = eqNat (opTag a) (opTag b)

-- | Boolean disjunction helper for source-table equations.
orBool :: Bool -> Bool -> Bool
orBool True _ = True
orBool False b = b

-- | Boolean conjunction helper for source-table equations.
andBool :: Bool -> Bool -> Bool
andBool True b = b
andBool False _ = False

-- | Boolean membership of a combinator in a basis list.
memCombOp :: CombOp -> List CombOp -> Bool
memCombOp _ [] = False
memCombOp op (x : xs) = orBool (eqCombOp op x) (memCombOp op xs)

-- | Branch on a boolean to select between two combinator terms.
chooseComb :: Bool -> CombTerm -> CombTerm -> CombTerm
chooseComb True t _ = t
chooseComb False _ f = f

-- | Choose @Just e@ on @True@ and @Nothing@ on @False@.
chooseMaybe :: Bool -> CombTerm -> Maybe CombTerm
chooseMaybe True e = Just e
chooseMaybe False _ = Nothing

-- | Extract a matched combinator term or fall back to a default term.
fromMaybeComb :: CombTerm -> Maybe CombTerm -> CombTerm
fromMaybeComb _ (Just e) = e
fromMaybeComb d Nothing = d

-- | Test whether a combinator term is the atomic combinator @c@.
isComb :: CombOp -> CombTerm -> Bool
isComb c (CComb op) = eqCombOp op c
isComb _ (CVar _) = False
isComb _ (CProbe _) = False
isComb _ (CApp _ _) = False

-- | Match head @CComb c@ for 'matchOpApp' without nested wildcard matrices.
matchOpAppHead :: CombOp -> CombTerm -> CombTerm -> Maybe CombTerm
matchOpAppHead c (CComb op) e = chooseMaybe (eqCombOp op c) e
matchOpAppHead _ (CVar _) _ = Nothing
matchOpAppHead _ (CProbe _) _ = Nothing
matchOpAppHead _ (CApp _ _) _ = Nothing

-- | Match @CApp (CComb c) e@, returning @Just e@ when the head equals @c@.
matchOpApp :: CombOp -> CombTerm -> Maybe CombTerm
matchOpApp c (CApp f e) = matchOpAppHead c f e
matchOpApp _ (CVar _) = Nothing
matchOpApp _ (CComb _) = Nothing
matchOpApp _ (CProbe _) = Nothing

-- | Test whether a combinator term has the shape @CApp (CComb c1) (CComb c2)@.
isOpOp :: CombOp -> CombOp -> CombTerm -> Bool
isOpOp c1 c2 (CApp f a) = andBool (isComb c1 f) (isComb c2 a)
isOpOp _ _ (CVar _) = False
isOpOp _ _ (CComb _) = False
isOpOp _ _ (CProbe _) = False

-- | Match @CApp (CApp (CComb c1) (CComb c2)) e@, returning @Just e@.
matchOpOpApp :: CombOp -> CombOp -> CombTerm -> Maybe CombTerm
matchOpOpApp c1 c2 (CApp f e) = chooseMaybe (isOpOp c1 c2 f) e
matchOpOpApp _ _ (CVar _) = Nothing
matchOpOpApp _ _ (CComb _) = Nothing
matchOpOpApp _ _ (CProbe _) = Nothing

-- | Replace every occurrence of combinator @c@ by @def@ throughout a term.
elimOp :: CombOp -> CombTerm -> CombTerm -> CombTerm
elimOp _ _ (CVar x) = CVar x
elimOp c def (CComb op) = chooseComb (eqCombOp op c) def (CComb op)
elimOp _ _ (CProbe k) = CProbe k
elimOp c def (CApp f a) = CApp (elimOp c def f) (elimOp c def a)

-- | Replace every occurrence of combinator @c@ by @def@ across a list of terms.
mapElimOp :: CombOp -> CombTerm -> List CombTerm -> List CombTerm
mapElimOp _ _ [] = []
mapElimOp c def (t : ts) = elimOp c def t : mapElimOp c def ts

-- | Left-associated application of a combinator term to a list of arguments.
appSpine :: CombTerm -> List CombTerm -> CombTerm
appSpine f [] = f
appSpine f (a : as) = appSpine (CApp f a) as

-- | Reversed-spine application: the head of the argument list is the outermost argument.
appSpineRev :: CombTerm -> List CombTerm -> CombTerm
appSpineRev f [] = f
appSpineRev f (a : as) = CApp (appSpineRev f as) a

-- | Construct the probe list @[CProbe k, CProbe (k+1), ..., CProbe (k+n-1)]@.
probeListC :: Nat -> Nat -> List CombTerm
probeListC _ Zero = []
probeListC k (Succ n) = CProbe k : probeListC (Succ k) n

-- | Apply a combinator term to @n@ fresh observation probes @CProbe 0 .. CProbe (n-1)@.
appProbesC :: CombTerm -> Nat -> CombTerm
appProbesC t n = appSpine t (probeListC Zero n)

-- | Look up variable @x@ in a parallel substitution environment of combinator terms.
lookupTailC :: List CombTerm -> Nat -> CombTerm
lookupTailC [] r = CVar r
lookupTailC (c : _) Zero = c
lookupTailC (_ : cs) (Succ j) = lookupTailC cs j

-- | Parallel substitution of @cs@ into an open combinator term (binder-free).
psubstComb :: List CombTerm -> CombTerm -> CombTerm
psubstComb cs (CVar x) = lookupTailC cs x
psubstComb _ (CComb op) = CComb op
psubstComb _ (CProbe k) = CProbe k
psubstComb cs (CApp f a) = CApp (psubstComb cs f) (psubstComb cs a)

--------------------------------------------------------------------------------
-- Turner / MicroHs bracket abstraction (matching MicroHs.Abstract)
--------------------------------------------------------------------------------

-- | Constant abstraction @K t@.
aK :: CombTerm -> CombTerm
aK t = CApp (CComb CK) t

-- | Four-argument @S'@ application.
aS' :: CombTerm -> CombTerm -> CombTerm -> CombTerm
aS' e1 e2 e3 = CApp (CApp (CApp (CComb CS') e1) e2) e3

-- | Four-argument @C'@ application.
aC' :: CombTerm -> CombTerm -> CombTerm -> CombTerm
aC' e1 e2 e3 = CApp (CApp (CApp (CComb CC') e1) e2) e3

-- | Optimized @B@ smart constructor matching @MicroHs.Abstract@.
aB :: CombTerm -> CombTerm -> CombTerm
aB a1 a2 =
    chooseComb
        (andBool (isOpOp CB CK a1) (isComb CP a2))
        (CComb CO)
        (aBAfterO a1 a2)

-- | Continuation of 'aB' after the @O@ rule.
aBAfterO :: CombTerm -> CombTerm -> CombTerm
aBAfterO a1 a2 =
    chooseComb
        (isComb CY a1)
        (fromMaybeComb (CApp (CApp (CComb CB) a1) a2) (matchOpOpApp CB CK a2))
        (aBAfterY a1 a2)

-- | Continuation of 'aB' after the @Y (B K e)@ rule.
aBAfterY :: CombTerm -> CombTerm -> CombTerm
aBAfterY a1 a2 =
    chooseComb
        (andBool (isComb CC a1) (isOpOp CC CI a2))
        (CComb CP)
        (chooseComb (isComb CI a1) a2 (CApp (CApp (CComb CB) a1) a2))

-- | Optimized @C@ smart constructor matching @MicroHs.Abstract@.
aC :: CombTerm -> CombTerm -> CombTerm
aC (CApp f e2) e3 = aCApp f e2 e3 (matchOpApp CB f)
aC (CVar x) e3 = CApp (CApp (CComb CC) (CVar x)) e3
aC (CComb op) e3 = CApp (CApp (CComb CC) (CComb op)) e3
aC (CProbe k) e3 = CApp (CApp (CComb CC) (CProbe k)) e3

-- | Continuation of 'aC' on an application head.
aCApp :: CombTerm -> CombTerm -> CombTerm -> Maybe CombTerm -> CombTerm
aCApp _ e2 e3 (Just e1) = aC' e1 e2 e3
aCApp f e2 e3 Nothing =
    chooseComb
        (isOpOp CC CI f)
        (CApp (CApp (CComb CP) e2) e3)
        (CApp (CApp (CComb CC) (CApp f e2)) e3)

-- | Optimized @S@ smart constructor matching @MicroHs.Abstract@.
aS :: CombTerm -> CombTerm -> CombTerm
aS a1 a2 =
    chooseComb
        (isComb CK a1)
        (CComb CI)
        (aSAfterK a1 a2 (matchOpApp CK a1))

-- | Continuation of 'aS' after the @S K _ -> I@ rule.
aSAfterK :: CombTerm -> CombTerm -> Maybe CombTerm -> CombTerm
aSAfterK _ a2 (Just e1) = aSK e1 a2 (matchOpApp CK a2)
aSAfterK a1 a2 Nothing = aSNonK1 a1 a2 (matchOpApp CK a2)

-- | Continuation of 'aS' when the first argument is @K e1@.
aSK :: CombTerm -> CombTerm -> Maybe CombTerm -> CombTerm
aSK e1 _ (Just e2) = aK (CApp e1 e2)
aSK e1 a2 Nothing = chooseComb (isComb CI a2) e1 (aB e1 a2)

-- | Continuation of 'aS' when the first argument is neither @K@ nor @K e1@.
aSNonK1 :: CombTerm -> CombTerm -> Maybe CombTerm -> CombTerm
aSNonK1 a1 _ (Just e2) = aC a1 e2
aSNonK1 (CApp f e2) a2 Nothing = aSCheckB f e2 a2 (matchOpApp CB f)
aSNonK1 (CVar x) a2 Nothing = CApp (CApp (CComb CS) (CVar x)) a2
aSNonK1 (CComb op) a2 Nothing = CApp (CApp (CComb CS) (CComb op)) a2
aSNonK1 (CProbe k) a2 Nothing = CApp (CApp (CComb CS) (CProbe k)) a2

-- | Continuation of 'aS' checking the @S (B e1 e2) a2 -> S' e1 e2 a2@ rule.
aSCheckB :: CombTerm -> CombTerm -> CombTerm -> Maybe CombTerm -> CombTerm
aSCheckB _ e2 a2 (Just e1) = aS' e1 e2 a2
aSCheckB f e2 a2 Nothing = CApp (CApp (CComb CS) (CApp f e2)) a2

-- | Abstract de Bruijn variable @Zero@ from an open combinator term, decrementing outer variables.
abstract0 :: CombTerm -> CombTerm
abstract0 (CVar Zero) = CComb CI
abstract0 (CVar (Succ x)) = aK (CVar x)
abstract0 (CComb op) = aK (CComb op)
abstract0 (CProbe k) = aK (CProbe k)
abstract0 (CApp f a) = aS (abstract0 f) (abstract0 a)

-- | Bracket-abstract an untyped de Bruijn lambda term into an open MicroHs combinator term.
compileOpen :: LTerm -> CombTerm
compileOpen (LVar x) = CVar x
compileOpen (LLam b) = abstract0 (compileOpen b)
compileOpen (LApp f a) = CApp (compileOpen f) (compileOpen a)
compileOpen LY = CComb CY
compileOpen (LProbe k) = CProbe k

-- | Single-application peephole contraction matching @MicroHs.Abstract.improveT@.
improveTApp :: CombTerm -> CombTerm -> CombTerm
improveTApp (CComb op) a = improveTOp op a
improveTApp (CVar x) a = CApp (CVar x) a
improveTApp (CProbe k) a = CApp (CProbe k) a
improveTApp (CApp f1 f2) a = CApp (CApp f1 f2) a

-- | Peephole dispatch on an atomic combinator head for 'improveTApp'.
improveTOp :: CombOp -> CombTerm -> CombTerm
improveTOp CK a =
    chooseComb
        (isComb CI a)
        (CComb CA)
        (improveTKApp a (matchOpApp CK a))
improveTOp CB a =
    chooseComb
        (isComb CK a)
        (CComb CZ)
        (chooseComb (isComb CB a) (CComb CB') (CApp (CComb CB) a))
improveTOp CC a =
    chooseComb
        (isComb CI a)
        (CComb CU)
        (chooseComb (isComb CC a) (CComb CR) (CApp (CComb CC) a))
improveTOp CC' a =
    chooseComb (isComb CB a) (CComb CC'B) (CApp (CComb CC') a)
improveTOp CZ a =
    chooseComb
        (isComb CK a)
        (CComb CK2)
        ( chooseComb
            (isComb CU a)
            (CComb CJ)
            ( chooseComb
                (isComb CK2 a)
                (CComb CK3)
                (chooseComb (isComb CK3 a) (CComb CK4) (CApp (CComb CZ) a))
            )
        )
improveTOp CY a = fromMaybeComb (CApp (CComb CY) a) (matchOpApp CK a)
improveTOp CS a = CApp (CComb CS) a
improveTOp CI a = CApp (CComb CI) a
improveTOp CS' a = CApp (CComb CS') a
improveTOp CB' a = CApp (CComb CB') a
improveTOp CC'B a = CApp (CComb CC'B) a
improveTOp CA a = CApp (CComb CA) a
improveTOp CU a = CApp (CComb CU) a
improveTOp CP a = CApp (CComb CP) a
improveTOp CR a = CApp (CComb CR) a
improveTOp CO a = CApp (CComb CO) a
improveTOp CJ a = CApp (CComb CJ) a
improveTOp CK2 a = CApp (CComb CK2) a
improveTOp CK3 a = CApp (CComb CK3) a
improveTOp CK4 a = CApp (CComb CK4) a

-- | Check @K (K x) -> K2 x@ for 'improveTOp'.
improveTKApp :: CombTerm -> Maybe CombTerm -> CombTerm
improveTKApp _ (Just x) = CApp (CComb CK2) x
improveTKApp a Nothing = improveTKApp2 a (matchOpApp CK2 a)

-- | Check @K (K2 x) -> K3 x@ for 'improveTOp'.
improveTKApp2 :: CombTerm -> Maybe CombTerm -> CombTerm
improveTKApp2 _ (Just x) = CApp (CComb CK3) x
improveTKApp2 a Nothing = improveTKApp3 a (matchOpApp CK3 a)

-- | Check @K (K3 x) -> K4 x@ for 'improveTOp'.
improveTKApp3 :: CombTerm -> Maybe CombTerm -> CombTerm
improveTKApp3 _ (Just x) = CApp (CComb CK4) x
improveTKApp3 a Nothing = CApp (CComb CK) a

-- | Bottom-up peephole optimizer matching @MicroHs.Abstract.improveT@.
improveT :: CombTerm -> CombTerm
improveT (CApp f a) = improveTApp (improveT f) (improveT a)
improveT (CVar x) = CVar x
improveT (CComb op) = CComb op
improveT (CProbe k) = CProbe k

-- | Full MicroHs bracket abstraction and peephole optimization on 'LTerm'.
compileOpt :: LTerm -> CombTerm
compileOpt t = improveT (compileOpen t)

--------------------------------------------------------------------------------
-- CakeML-style one-by-one combinator elimination passes
--------------------------------------------------------------------------------

-- | Defining term for each eliminated combinator in the topological pass stack.
defOf :: CombOp -> CombTerm
defOf CS = CComb CS
defOf CK = CComb CK
defOf CI = CApp (CApp (CComb CS) (CComb CK)) (CComb CK)
defOf CB = CApp (CApp (CComb CS) (CApp (CComb CK) (CComb CS))) (CComb CK)
defOf CC = CApp (CApp (CComb CS) (CApp (CApp (CComb CB) (CComb CB)) (CComb CS))) (CApp (CComb CK) (CComb CK))
defOf CS' = CApp (CApp (CComb CB) (CApp (CComb CB) (CComb CS))) (CComb CB)
defOf CB' = CApp (CComb CB) (CComb CB)
defOf CC' = CApp (CApp (CComb CB) (CApp (CComb CB) (CComb CC))) (CComb CB)
defOf CC'B = CApp (CComb CC') (CComb CB)
defOf CA = CApp (CComb CK) (CComb CI)
defOf CU = CApp (CComb CC) (CComb CI)
defOf CZ = CApp (CComb CB) (CComb CK)
defOf CP = CApp (CApp (CComb CB) (CComb CC)) (CComb CU)
defOf CR = CApp (CComb CC) (CComb CC)
defOf CO = CApp (CApp (CComb CB) (CApp (CComb CB) (CComb CK))) (CComb CP)
defOf CJ = CApp (CComb CZ) (CComb CU)
defOf CK2 = CApp (CComb CZ) (CComb CK)
defOf CK3 = CApp (CComb CZ) (CComb CK2)
defOf CK4 = CApp (CComb CZ) (CComb CK3)
defOf CY =
    elimOp
        CB
        (CApp (CApp (CComb CS) (CApp (CComb CK) (CComb CS))) (CComb CK))
        ( elimOp
            CC
            (CApp (CApp (CComb CS) (CApp (CApp (CComb CB) (CComb CB)) (CComb CS))) (CApp (CComb CK) (CComb CK)))
            ( CApp
                (CApp (CComb CB) (CApp (CApp (CComb CS) (CComb CI)) (CComb CI)))
                (CApp (CApp (CComb CC) (CComb CB)) (CApp (CApp (CComb CS) (CComb CI)) (CComb CI)))
            )
        )

-- | Pass 2: eliminate @K4 := Z K3@.
elimK4 :: CombTerm -> CombTerm
elimK4 t = elimOp CK4 (defOf CK4) t

-- | Pass 3: eliminate @K3 := Z K2@.
elimK3 :: CombTerm -> CombTerm
elimK3 t = elimOp CK3 (defOf CK3) t

-- | Pass 4: eliminate @K2 := Z K@.
elimK2 :: CombTerm -> CombTerm
elimK2 t = elimOp CK2 (defOf CK2) t

-- | Pass 5: eliminate @O := B (B K) P@.
elimO :: CombTerm -> CombTerm
elimO t = elimOp CO (defOf CO) t

-- | Pass 6: eliminate @J := Z U@.
elimJ :: CombTerm -> CombTerm
elimJ t = elimOp CJ (defOf CJ) t

-- | Pass 7: eliminate @R := C C@.
elimR :: CombTerm -> CombTerm
elimR t = elimOp CR (defOf CR) t

-- | Pass 8: eliminate @P := B C U@.
elimP :: CombTerm -> CombTerm
elimP t = elimOp CP (defOf CP) t

-- | Pass 9: eliminate @Z := B K@.
elimZ :: CombTerm -> CombTerm
elimZ t = elimOp CZ (defOf CZ) t

-- | Pass 10: eliminate @U := C I@.
elimU :: CombTerm -> CombTerm
elimU t = elimOp CU (defOf CU) t

-- | Pass 11: eliminate @A := K I@.
elimA :: CombTerm -> CombTerm
elimA t = elimOp CA (defOf CA) t

-- | Pass 12: eliminate @C'B := C' B@.
elimC'B :: CombTerm -> CombTerm
elimC'B t = elimOp CC'B (defOf CC'B) t

-- | Pass 13: eliminate @C' := B (B C) B@.
elimC' :: CombTerm -> CombTerm
elimC' t = elimOp CC' (defOf CC') t

-- | Pass 14: eliminate @B' := B B@.
elimB' :: CombTerm -> CombTerm
elimB' t = elimOp CB' (defOf CB') t

-- | Pass 15: eliminate @S' := B (B S) B@.
elimS' :: CombTerm -> CombTerm
elimS' t = elimOp CS' (defOf CS') t

-- | Pass 16: eliminate @C := S (B B S) (K K)@.
elimC :: CombTerm -> CombTerm
elimC t = elimOp CC (defOf CC) t

-- | Pass 17: eliminate @B := S (K S) K@.
elimB :: CombTerm -> CombTerm
elimB t = elimOp CB (defOf CB) t

-- | Composed Passes 2..15: lower any MicroHs combinator term to the @{S, K, I, B, C, Y}@ basis.
lowerToSKIBCY :: CombTerm -> CombTerm
lowerToSKIBCY t =
    elimS'
        ( elimB'
            ( elimC'
                ( elimC'B
                    ( elimA
                        ( elimU
                            ( elimZ
                                ( elimP
                                    ( elimR
                                        ( elimJ
                                            ( elimO
                                                ( elimK2
                                                    (elimK3 (elimK4 t))
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )

-- | Composed Passes 2..17: lower any MicroHs combinator term to the @{S, K, I, Y}@ basis.
lowerToSKIY :: CombTerm -> CombTerm
lowerToSKIY t = elimB (elimC (lowerToSKIBCY t))

-- | Pass 18: eliminate @Y := B (S I I) (C B (S I I))@ (expanded in @{S, K, I}@).
elimY :: CombTerm -> CombTerm
elimY t = elimOp CY (defOf CY) t

-- | Composed Passes 2..18: lower any MicroHs combinator term to pure @{S, K, I}@.
lowerToSKI :: CombTerm -> CombTerm
lowerToSKI t = elimY (lowerToSKIY t)

-- | Pass 19: eliminate @I := S K K@.
elimI :: CombTerm -> CombTerm
elimI t = elimOp CI (defOf CI) t

-- | Composed Passes 2..19: lower any MicroHs combinator term to pure @{S, K}@.
lowerToSK :: CombTerm -> CombTerm
lowerToSK t = elimI (lowerToSKI t)

--------------------------------------------------------------------------------
-- Complete development for Takahashi confluence
--------------------------------------------------------------------------------

-- | Takahashi complete development contracting all existing combinator redexes simultaneously.
devComb :: CombTerm -> CombTerm
devComb (CApp (CComb CI) x) = devComb x
devComb (CApp (CComb CY) f) = CApp (devComb f) (CApp (CComb CY) (devComb f))
devComb (CApp (CApp (CComb CK) x) _) = devComb x
devComb (CApp (CApp (CComb CA) _) y) = devComb y
devComb (CApp (CApp (CComb CU) x) y) = CApp (devComb y) (devComb x)
devComb (CApp (CApp (CApp (CComb CS) x) y) z) = CApp (CApp (devComb x) (devComb z)) (CApp (devComb y) (devComb z))
devComb (CApp (CApp (CApp (CComb CB) x) y) z) = CApp (devComb x) (CApp (devComb y) (devComb z))
devComb (CApp (CApp (CApp (CComb CC) x) y) z) = CApp (CApp (devComb x) (devComb z)) (devComb y)
devComb (CApp (CApp (CApp (CComb CZ) x) y) _) = CApp (devComb x) (devComb y)
devComb (CApp (CApp (CApp (CComb CP) x) y) z) = CApp (CApp (devComb z) (devComb x)) (devComb y)
devComb (CApp (CApp (CApp (CComb CR) x) y) z) = CApp (CApp (devComb y) (devComb z)) (devComb x)
devComb (CApp (CApp (CApp (CComb CJ) x) _) z) = CApp (devComb z) (devComb x)
devComb (CApp (CApp (CApp (CComb CK2) x) _) _) = devComb x
devComb (CApp (CApp (CApp (CApp (CComb CS') k) f) g) x) = CApp (CApp (devComb k) (CApp (devComb f) (devComb x))) (CApp (devComb g) (devComb x))
devComb (CApp (CApp (CApp (CApp (CComb CB') k) f) g) x) = CApp (CApp (devComb k) (devComb f)) (CApp (devComb g) (devComb x))
devComb (CApp (CApp (CApp (CApp (CComb CC') k) f) g) x) = CApp (CApp (devComb k) (CApp (devComb f) (devComb x))) (devComb g)
devComb (CApp (CApp (CApp (CApp (CComb CC'B) k) f) g) x) = CApp (CApp (devComb k) (devComb g)) (CApp (devComb f) (devComb x))
devComb (CApp (CApp (CApp (CApp (CComb CO) x) y) _) w) = CApp (CApp (devComb w) (devComb x)) (devComb y)
devComb (CApp (CApp (CApp (CApp (CComb CK3) x) _) _) _) = devComb x
devComb (CApp (CApp (CApp (CApp (CApp (CComb CK4) x) _) _) _) _) = devComb x
devComb (CApp f a) = CApp (devComb f) (devComb a)
devComb (CVar x) = CVar x
devComb (CComb op) = CComb op
devComb (CProbe k) = CProbe k
