{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | CakeML-style one-by-one combinator elimination passes from the full
20-combinator MicroHs basis down to @{S, K, I, B, C, Y}@, @{S, K, I, Y}@,
@{S, K, I}@, and @{S, K}@.

Each pass eliminates a single combinator @c@ by substituting @defOf c@ over
the remaining basis and instantiating one of three generic pass theorems:

  * 'OpElimSpec' (16 passes: @K4, K3, K2, O, J, R, P, Z, U, A, C'B, C', B', S', B, I@):
    pure positive head-step simulation plus under-arity stuckness, yielding
    both forward simulation ('elimOpForward', 'elimOpHeadSteps') and
    unconditional backward reflection ('elimOpReflect', 'elimOpAdequacy').
  * 'OpForwardSpec' (1 pass: @C := S (B B S) (K K)@):
    pure forward multi-step simulation ('elimOpForwardStar',
    'elimOpForwardProbe').
  * 'OpJoinSpec' (1 pass: Curry @Y := B (S I I) (C B (S I I))@):
    joinability simulation ('elimOpStarJoin', 'elimOpJoinProbe') closed via
    'combConfluentR' and 'combStandardize'.

See Note [Generic single-combinator elimination and backward reflection].
-}
module DHCore.Dep.Comb.Elim (
    -- * Basis membership and named intermediate bases
    MemOp (..),
    InBasis (..),
    BasisMhs,
    BasisNoK4,
    BasisNoK3,
    BasisNoK2,
    BasisNoO,
    BasisNoJ,
    BasisNoR,
    BasisNoP,
    BasisNoZ,
    BasisNoU,
    BasisNoA,
    BasisNoC'B,
    BasisNoC',
    BasisNoB',
    BasisSKIBCY,
    BasisSKIBY,
    BasisSKIY,
    BasisSKI,
    BasisSK,
    inBasisAllMhs,
    inBasisAppSpine,
    inBasisAppProbes,
    combStepInBasis,
    combHeadStepInBasis,
    elimOpBasis,
    elimOpAppSpine,
    elimOpAppProbes,

    -- * Generic pass specifications and theorems
    OpRule (..),
    ArityGt1 (..),
    ArityGt2 (..),
    ArityGt3 (..),
    UnderArity (..),
    OpElimSpec (..),
    OpForwardSpec (..),
    OpJoinSpec (..),
    elimOpHeadStep,
    elimOpHeadSteps,
    elimOpStep,
    elimOpForward,
    elimOpReflect,
    elimOpAdequacy,
    elimOpStepFwd,
    elimOpForwardStar,
    elimOpForwardProbe,
    elimOpStepJoin,
    elimOpStarJoin,
    elimOpJoinProbe,

    -- * All 18 individual CakeML-style combinator elimination passes
    specK4,
    specK3,
    specK2,
    specO,
    specJ,
    specR,
    specP,
    specZ,
    specU,
    specA,
    specC'B,
    specC',
    specB',
    specS',
    specC,
    specB,
    specY,
    specI,

    -- * Composed multi-pass lowering theorems
    lowerToSKIBCYAppProbes,
    lowerToSKIYAppProbes,
    lowerToSKIAppProbes,
    lowerToSKAppProbes,
    lowerToSKIBCYBasis,
    lowerToSKIBCYHeadSteps,
    lowerToSKIBCYForward,
    lowerToSKIBCYReflect,
    lowerToSKIBCYAdequacy,
    lowerToSKIYBasis,
    lowerToSKIYForward,
    lowerToSKIYProbe,
    lowerToSKIBasis,
    lowerToSKIJoin,
    lowerToSKIProbe,
    lowerToSKBasis,
    lowerToSKJoin,
    lowerToSKProbe,
) where

import DHCore.Dep.Comb.Confluence (
    CombHeadStep (..),
    CombHeadStepsLe (..),
    CombHeadStepsPos (..),
    CombHeadStepsTo,
    CombJoin,
    CombStep (..),
    CombStepsTo,
    HeadNF,
    SomeHeadLe (..),
    chPosAppL,
    chPosAppSpine,
    chPosToStar,
    chStepAppSpine,
    chStepsAppL,
    chStepsAppSpine,
    combHeadLeToSteps,
    combHeadStepProbe,
    combHeadStepToComb,
    combHeadStepsToComb,
    combHeadStepsToLe,
    combJoinToProbe,
    combJoinTrans,
    combStandardize,
    combStepTarget,
    combStepsApp,
    combStepsAppL,
    combStepsAppR,
    detHeadNFUnique,
    detHeadPosLe,
    detHeadStepLe,
 )
import DHCore.Dep.Comb.Syntax (
    CombOp (..),
    CombTerm (..),
    appProbesC (..),
    appSpine (..),
    chooseComb (..),
    defOf (..),
    elimA (..),
    elimB (..),
    elimB' (..),
    elimC (..),
    elimC' (..),
    elimC'B (..),
    elimI (..),
    elimJ (..),
    elimK2 (..),
    elimK3 (..),
    elimK4 (..),
    elimO (..),
    elimOp (..),
    elimP (..),
    elimR (..),
    elimS' (..),
    elimU (..),
    elimY (..),
    elimZ (..),
    eqCombOp (..),
    eqNat (..),
    lowerToSK (..),
    lowerToSKI (..),
    lowerToSKIBCY (..),
    lowerToSKIY (..),
    mapElimOp (..),
    opTag (..),
    probeListC (..),
    tagToOp (..),
 )
import DHCore.Dep.Sig (Is (..))
import Data.Decision (Iff (..), Void, absurd)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (
    Join (..),
    Star (..),
    joinRefl,
    starSingle,
    starTrans,
 )
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import GHC.List (List)

{- Note [Generic single-combinator elimination and backward reflection]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Eliminating a combinator @c@ by @def = defOf c@ preserves observable probe
reduction via two directions:

  1. Forward ('elimOpForward', 'elimOpForwardStar', 'elimOpStarJoin'):
     every 'CombStep' on an untouched combinator @op /= c@ commutes directly
     with 'elimOp c def'; the single rule for @c@ is discharged by the pass
     specification ('oesHeadStep', 'ofsStep', or 'ojsJoin').
  2. Backward reflection ('elimOpReflect'): for all 16 'OpElimSpec' passes,
     if @elimOp c def t@ head-reduces to @CProbe i@ in at most @n@ steps
     ('CombHeadStepsLe n'), peeling @t@ into @appSpine h args@ either finds a
     stuck non-probe head (impossible by 'detHeadNFUnique' and
     'oesUnderStuck') or matches one source head step @t ->_h t1@ whose
     translated non-empty head trace strips at least one step via
     'detHeadPosLe', strictly decreasing @n@. Lexicographic induction on
     @(n, t)@ yields 'CombHeadStepsTo t (CProbe i)' with zero arithmetic or
     well-foundedness boilerplate.
-}

--------------------------------------------------------------------------------
-- Part 1: Decidable equality on CombOp and basis membership
--------------------------------------------------------------------------------

eqNatRefl :: foreach (n :: Nat) -> eqNat n n :~: True
eqNatRefl Zero = Refl
eqNatRefl (Succ n) = eqNatRefl n

data EqNatDec (m :: Nat) (n :: Nat) where
    EqNatYes :: m :~: n -> eqNat m n :~: True -> EqNatDec m n
    EqNatNo :: eqNat m n :~: False -> EqNatDec m n

eqNatDec :: foreach (m :: Nat) (n :: Nat) -> EqNatDec m n
eqNatDec Zero Zero = EqNatYes Refl Refl
eqNatDec Zero (Succ _) = EqNatNo Refl
eqNatDec (Succ _) Zero = EqNatNo Refl
eqNatDec (Succ m) (Succ n) = case eqNatDec m n of
    EqNatYes Refl Refl -> EqNatYes Refl Refl
    EqNatNo Refl -> EqNatNo Refl

tagRoundtrip :: foreach (op :: CombOp) -> tagToOp (opTag op) :~: op
tagRoundtrip CS = Refl
tagRoundtrip CK = Refl
tagRoundtrip CI = Refl
tagRoundtrip CB = Refl
tagRoundtrip CC = Refl
tagRoundtrip CS' = Refl
tagRoundtrip CB' = Refl
tagRoundtrip CC' = Refl
tagRoundtrip CC'B = Refl
tagRoundtrip CA = Refl
tagRoundtrip CU = Refl
tagRoundtrip CZ = Refl
tagRoundtrip CP = Refl
tagRoundtrip CR = Refl
tagRoundtrip CO = Refl
tagRoundtrip CJ = Refl
tagRoundtrip CK2 = Refl
tagRoundtrip CK3 = Refl
tagRoundtrip CK4 = Refl
tagRoundtrip CY = Refl

opTagInj :: foreach (a :: CombOp) (b :: CombOp) -> opTag a :~: opTag b -> a :~: b
opTagInj a b eq = case tagRoundtrip a of
    Refl -> case tagRoundtrip b of
        Refl -> case eq of Refl -> Refl

data EqOpDec (a :: CombOp) (b :: CombOp) where
    EqOpYes :: a :~: b -> eqCombOp a b :~: True -> EqOpDec a b
    EqOpNo :: eqCombOp a b :~: False -> EqOpDec a b

eqCombOpDec :: foreach (a :: CombOp) (b :: CombOp) -> EqOpDec a b
eqCombOpDec a b = case eqNatDec (opTag a) (opTag b) of
    EqNatYes eqT eqB -> EqOpYes (opTagInj a b eqT) eqB
    EqNatNo eqB -> EqOpNo eqB

-- | Inductive proof that combinator @op@ belongs to basis @ops@.
type MemOp :: CombOp -> List CombOp -> Type
data MemOp op ops where
    MemHere :: MemOp op (op : ops)
    MemThere :: MemOp op ops -> MemOp op (x : ops)

-- | Proof that every combinator occurring in @t@ belongs to @ops@.
type InBasis :: List CombOp -> CombTerm -> Type
data InBasis ops t where
    IBVar :: InBasis ops (CVar x)
    IBComb :: MemOp op ops -> InBasis ops (CComb op)
    IBProbe :: InBasis ops (CProbe k)
    IBApp :: InBasis ops f -> InBasis ops a -> InBasis ops (CApp f a)

-- | The 19 nested bases along the CakeML-style topological elimination stack.
type BasisMhs = [CK4, CK3, CK2, CO, CJ, CR, CP, CZ, CU, CA, CC'B, CC', CB', CS', CC, CB, CY, CI, CS, CK]

type BasisNoK4 = [CK3, CK2, CO, CJ, CR, CP, CZ, CU, CA, CC'B, CC', CB', CS', CC, CB, CY, CI, CS, CK]
type BasisNoK3 = [CK2, CO, CJ, CR, CP, CZ, CU, CA, CC'B, CC', CB', CS', CC, CB, CY, CI, CS, CK]
type BasisNoK2 = [CO, CJ, CR, CP, CZ, CU, CA, CC'B, CC', CB', CS', CC, CB, CY, CI, CS, CK]
type BasisNoO = [CJ, CR, CP, CZ, CU, CA, CC'B, CC', CB', CS', CC, CB, CY, CI, CS, CK]
type BasisNoJ = [CR, CP, CZ, CU, CA, CC'B, CC', CB', CS', CC, CB, CY, CI, CS, CK]
type BasisNoR = [CP, CZ, CU, CA, CC'B, CC', CB', CS', CC, CB, CY, CI, CS, CK]
type BasisNoP = [CZ, CU, CA, CC'B, CC', CB', CS', CC, CB, CY, CI, CS, CK]
type BasisNoZ = [CU, CA, CC'B, CC', CB', CS', CC, CB, CY, CI, CS, CK]
type BasisNoU = [CA, CC'B, CC', CB', CS', CC, CB, CY, CI, CS, CK]
type BasisNoA = [CC'B, CC', CB', CS', CC, CB, CY, CI, CS, CK]
type BasisNoC'B = [CC', CB', CS', CC, CB, CY, CI, CS, CK]
type BasisNoC' = [CB', CS', CC, CB, CY, CI, CS, CK]
type BasisNoB' = [CS', CC, CB, CY, CI, CS, CK]
type BasisSKIBCY = [CC, CB, CY, CI, CS, CK]
type BasisSKIBY = [CB, CY, CI, CS, CK]
type BasisSKIY = [CY, CI, CS, CK]
type BasisSKI = [CI, CS, CK]
type BasisSK = [CS, CK]

memAllMhs :: foreach (op :: CombOp) -> MemOp op BasisMhs
memAllMhs CK4 = MemHere
memAllMhs CK3 = MemThere MemHere
memAllMhs CK2 = MemThere (MemThere MemHere)
memAllMhs CO = MemThere (MemThere (MemThere MemHere))
memAllMhs CJ = MemThere (MemThere (MemThere (MemThere MemHere)))
memAllMhs CR = MemThere (MemThere (MemThere (MemThere (MemThere MemHere))))
memAllMhs CP = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere)))))
memAllMhs CZ = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere))))))
memAllMhs CU = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere)))))))
memAllMhs CA = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere))))))))
memAllMhs CC'B = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere)))))))))
memAllMhs CC' = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere))))))))))
memAllMhs CB' = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere)))))))))))
memAllMhs CS' = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere))))))))))))
memAllMhs CC = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere)))))))))))))
memAllMhs CB = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere))))))))))))))
memAllMhs CY = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere)))))))))))))))
memAllMhs CI = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere))))))))))))))))
memAllMhs CS = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere)))))))))))))))))
memAllMhs CK = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere))))))))))))))))))

-- | Every 'CombTerm' belongs to the full 20-combinator MicroHs basis.
inBasisAllMhs :: foreach (t :: CombTerm) -> InBasis BasisMhs t
inBasisAllMhs (CVar _) = IBVar
inBasisAllMhs (CComb op) = IBComb (memAllMhs op)
inBasisAllMhs (CProbe _) = IBProbe
inBasisAllMhs (CApp f a) = IBApp (inBasisAllMhs f) (inBasisAllMhs a)

-- | Applying a spine of observation probes preserves basis membership.
inBasisAppSpine ::
    forall ops f.
    foreach (k :: Nat) (n :: Nat) ->
    InBasis ops f ->
    InBasis ops (appSpine f (probeListC k n))
inBasisAppSpine _ Zero ib = ib
inBasisAppSpine k (Succ n) ib = inBasisAppSpine (Succ k) n (IBApp ib (IBProbe :: InBasis ops (CProbe k)))

-- | Applying 'appProbesC' preserves basis membership.
inBasisAppProbes :: foreach (n :: Nat) -> InBasis ops f -> InBasis ops (appProbesC f n)
inBasisAppProbes n ib = inBasisAppSpine Zero n ib

-- | Full combinator reduction never introduces a combinator outside the active basis.
combStepInBasis :: InBasis ops a -> CombStep a b -> InBasis ops b
combStepInBasis ib st = case st of
    CStepI -> case ib of IBApp _ ix -> ix
    CStepY -> case ib of IBApp iy if' -> IBApp if' (IBApp iy if')
    CStepK -> case ib of IBApp (IBApp _ ix) _ -> ix
    CStepA -> case ib of IBApp _ iy -> iy
    CStepU -> case ib of IBApp (IBApp _ ix) iy -> IBApp iy ix
    CStepS -> case ib of IBApp (IBApp (IBApp _ ix) iy) iz -> IBApp (IBApp ix iz) (IBApp iy iz)
    CStepB -> case ib of IBApp (IBApp (IBApp _ ix) iy) iz -> IBApp ix (IBApp iy iz)
    CStepC -> case ib of IBApp (IBApp (IBApp _ ix) iy) iz -> IBApp (IBApp ix iz) iy
    CStepZ -> case ib of IBApp (IBApp (IBApp _ ix) iy) _ -> IBApp ix iy
    CStepP -> case ib of IBApp (IBApp (IBApp _ ix) iy) iz -> IBApp (IBApp iz ix) iy
    CStepR -> case ib of IBApp (IBApp (IBApp _ ix) iy) iz -> IBApp (IBApp iy iz) ix
    CStepJ -> case ib of IBApp (IBApp (IBApp _ ix) _) iz -> IBApp iz ix
    CStepK2 -> case ib of IBApp (IBApp (IBApp _ ix) _) _ -> ix
    CStepS' -> case ib of IBApp (IBApp (IBApp (IBApp _ ik) if') ig) ix -> IBApp (IBApp ik (IBApp if' ix)) (IBApp ig ix)
    CStepB' -> case ib of IBApp (IBApp (IBApp (IBApp _ ik) if') ig) ix -> IBApp (IBApp ik if') (IBApp ig ix)
    CStepC' -> case ib of IBApp (IBApp (IBApp (IBApp _ ik) if') ig) ix -> IBApp (IBApp ik (IBApp if' ix)) ig
    CStepC'B -> case ib of IBApp (IBApp (IBApp (IBApp _ ik) if') ig) ix -> IBApp (IBApp ik ig) (IBApp if' ix)
    CStepO -> case ib of IBApp (IBApp (IBApp (IBApp _ ix) iy) _) iw -> IBApp (IBApp iw ix) iy
    CStepK3 -> case ib of IBApp (IBApp (IBApp (IBApp _ ix) _) _) _ -> ix
    CStepK4 -> case ib of IBApp (IBApp (IBApp (IBApp (IBApp _ ix) _) _) _) _ -> ix
    CAppL sf -> case ib of IBApp if' ia -> IBApp (combStepInBasis if' sf) ia
    CAppR sa -> case ib of IBApp if' ia -> IBApp if' (combStepInBasis ia sa)

-- | Deterministic head reduction preserves basis membership.
combHeadStepInBasis :: InBasis ops a -> CombHeadStep a b -> InBasis ops b
combHeadStepInBasis ib h = combStepInBasis ib (combHeadStepToComb h)

-- | Eliminating @c@ by a term @def@ in @rest@ shrinks basis @c : rest@ to @rest@.
elimOpBasis ::
    foreach (c :: CombOp) (def :: CombTerm) (t :: CombTerm) ->
    InBasis rest def ->
    InBasis (c : rest) t ->
    InBasis rest (elimOp c def t)
elimOpBasis _ _ (CVar _) _ IBVar = IBVar
elimOpBasis _ _ (CProbe _) _ IBProbe = IBProbe
elimOpBasis c def (CApp f a) ibDef (IBApp ibf iba) =
    IBApp (elimOpBasis c def f ibDef ibf) (elimOpBasis c def a ibDef iba)
elimOpBasis c def (CComb op) ibDef (IBComb m) = case eqCombOpDec op c of
    EqOpYes Refl eqB -> case eqB of Refl -> ibDef
    EqOpNo eqB -> case eqB of
        Refl -> case m of
            MemHere -> case eqNatRefl (opTag op) of {}
            MemThere mRest -> IBComb mRest

-- | 'elimOp' distributes over left-associated application spines.
elimOpAppSpine ::
    foreach (c :: CombOp) (def :: CombTerm) (f :: CombTerm) (as :: List CombTerm) ->
    elimOp c def (appSpine f as) :~: appSpine (elimOp c def f) (mapElimOp c def as)
elimOpAppSpine _ _ _ [] = Refl
elimOpAppSpine c def f (a : as) = elimOpAppSpine c def (CApp f a) as

mapElimOpProbes ::
    foreach (c :: CombOp) (def :: CombTerm) (k :: Nat) (n :: Nat) ->
    mapElimOp c def (probeListC k n) :~: probeListC k n
mapElimOpProbes _ _ _ Zero = Refl
mapElimOpProbes c def k (Succ n) = case mapElimOpProbes c def (Succ k) n of Refl -> Refl

-- | 'elimOp' commutes with 'appProbesC'.
elimOpAppProbes ::
    foreach (c :: CombOp) (def :: CombTerm) (t :: CombTerm) (n :: Nat) ->
    elimOp c def (appProbesC t n) :~: appProbesC (elimOp c def t) n
elimOpAppProbes c def t n = case elimOpAppSpine c def t (probeListC Zero n) of
    Refl -> case mapElimOpProbes c def Zero n of Refl -> Refl

--------------------------------------------------------------------------------
-- Part 2: Generic single-combinator pass specs, forward sim, and reflection
--------------------------------------------------------------------------------

-- | Single root reduction rule indexed by its head combinator @c@.
type OpRule :: CombOp -> CombTerm -> CombTerm -> Type
data OpRule c a b where
    ORI :: OpRule CI (CApp (CComb CI) x) x
    ORY :: OpRule CY (CApp (CComb CY) f) (CApp f (CApp (CComb CY) f))
    ORK :: OpRule CK (CApp (CApp (CComb CK) x) y) x
    ORA :: OpRule CA (CApp (CApp (CComb CA) x) y) y
    ORU :: OpRule CU (CApp (CApp (CComb CU) x) y) (CApp y x)
    ORS :: OpRule CS (CApp (CApp (CApp (CComb CS) x) y) z) (CApp (CApp x z) (CApp y z))
    ORB :: OpRule CB (CApp (CApp (CApp (CComb CB) x) y) z) (CApp x (CApp y z))
    ORC :: OpRule CC (CApp (CApp (CApp (CComb CC) x) y) z) (CApp (CApp x z) y)
    ORZ :: OpRule CZ (CApp (CApp (CApp (CComb CZ) x) y) z) (CApp x y)
    ORP :: OpRule CP (CApp (CApp (CApp (CComb CP) x) y) z) (CApp (CApp z x) y)
    ORR :: OpRule CR (CApp (CApp (CApp (CComb CR) x) y) z) (CApp (CApp y z) x)
    ORJ :: OpRule CJ (CApp (CApp (CApp (CComb CJ) x) y) z) (CApp z x)
    ORK2 :: OpRule CK2 (CApp (CApp (CApp (CComb CK2) x) y) z) x
    ORS' :: OpRule CS' (CApp (CApp (CApp (CApp (CComb CS') k) f) g) x) (CApp (CApp k (CApp f x)) (CApp g x))
    ORB' :: OpRule CB' (CApp (CApp (CApp (CApp (CComb CB') k) f) g) x) (CApp (CApp k f) (CApp g x))
    ORC' :: OpRule CC' (CApp (CApp (CApp (CApp (CComb CC') k) f) g) x) (CApp (CApp k (CApp f x)) g)
    ORC'B :: OpRule CC'B (CApp (CApp (CApp (CApp (CComb CC'B) k) f) g) x) (CApp (CApp k g) (CApp f x))
    ORO :: OpRule CO (CApp (CApp (CApp (CApp (CComb CO) x) y) z) w) (CApp (CApp w x) y)
    ORK3 :: OpRule CK3 (CApp (CApp (CApp (CApp (CComb CK3) x) y) z) w) x
    ORK4 :: OpRule CK4 (CApp (CApp (CApp (CApp (CApp (CComb CK4) x) y) z) w) v) x

-- | Witness that a combinator has arity at least 2.
type ArityGt1 :: CombOp -> Type
data ArityGt1 op where
    Gt1K :: ArityGt1 CK
    Gt1A :: ArityGt1 CA
    Gt1U :: ArityGt1 CU
    Gt1S :: ArityGt1 CS
    Gt1B :: ArityGt1 CB
    Gt1C :: ArityGt1 CC
    Gt1Z :: ArityGt1 CZ
    Gt1P :: ArityGt1 CP
    Gt1R :: ArityGt1 CR
    Gt1J :: ArityGt1 CJ
    Gt1K2 :: ArityGt1 CK2
    Gt1S' :: ArityGt1 CS'
    Gt1B' :: ArityGt1 CB'
    Gt1C' :: ArityGt1 CC'
    Gt1C'B :: ArityGt1 CC'B
    Gt1O :: ArityGt1 CO
    Gt1K3 :: ArityGt1 CK3
    Gt1K4 :: ArityGt1 CK4

-- | Witness that a combinator has arity at least 3.
type ArityGt2 :: CombOp -> Type
data ArityGt2 op where
    Gt2S :: ArityGt2 CS
    Gt2B :: ArityGt2 CB
    Gt2C :: ArityGt2 CC
    Gt2Z :: ArityGt2 CZ
    Gt2P :: ArityGt2 CP
    Gt2R :: ArityGt2 CR
    Gt2J :: ArityGt2 CJ
    Gt2K2 :: ArityGt2 CK2
    Gt2S' :: ArityGt2 CS'
    Gt2B' :: ArityGt2 CB'
    Gt2C' :: ArityGt2 CC'
    Gt2C'B :: ArityGt2 CC'B
    Gt2O :: ArityGt2 CO
    Gt2K3 :: ArityGt2 CK3
    Gt2K4 :: ArityGt2 CK4

-- | Witness that a combinator has arity at least 4.
type ArityGt3 :: CombOp -> Type
data ArityGt3 op where
    Gt3S' :: ArityGt3 CS'
    Gt3B' :: ArityGt3 CB'
    Gt3C' :: ArityGt3 CC'
    Gt3C'B :: ArityGt3 CC'B
    Gt3O :: ArityGt3 CO
    Gt3K3 :: ArityGt3 CK3
    Gt3K4 :: ArityGt3 CK4

-- | Witness that argument list @args@ is strictly shorter than the arity of @op@.
type UnderArity :: CombOp -> List CombTerm -> Type
data UnderArity op args where
    UA0 :: UnderArity op []
    UA1 :: ArityGt1 op -> UnderArity op [x]
    UA2 :: ArityGt2 op -> UnderArity op [x, y]
    UA3 :: ArityGt3 op -> UnderArity op [x, y, z]
    UA4 :: UnderArity CK4 [x, y, z, w]

-- | Specification of a head-reducing, backward-reflecting single-combinator elimination pass.
type OpElimSpec :: CombOp -> CombTerm -> List CombOp -> Type
data OpElimSpec c def rest where
    MkOpElimSpec ::
        { oesBasis :: InBasis rest def
        , oesHeadStep :: forall a b. OpRule c a b -> CombHeadStepsPos (elimOp c def a) (elimOp c def b)
        , oesUnderStuck :: forall args i. UnderArity c args -> CombHeadStepsTo (appSpine def args) (CProbe i) -> Void
        } ->
        OpElimSpec c def rest

-- | Specification of a forward multi-step single-combinator elimination pass (used for @C@).
type OpForwardSpec :: CombOp -> CombTerm -> List CombOp -> Type
data OpForwardSpec c def rest where
    MkOpForwardSpec ::
        { ofsBasis :: InBasis rest def
        , ofsStep :: forall a b. OpRule c a b -> CombStepsTo (elimOp c def a) (elimOp c def b)
        } ->
        OpForwardSpec c def rest

-- | Specification of a joinability-preserving single-combinator elimination pass (used for Curry @Y@).
type OpJoinSpec :: CombOp -> CombTerm -> List CombOp -> Type
data OpJoinSpec c def rest where
    MkOpJoinSpec ::
        { ojsBasis :: InBasis rest def
        , ojsJoin :: forall a b. OpRule c a b -> CombJoin (elimOp c def a) (elimOp c def b)
        } ->
        OpJoinSpec c def rest

-- | Helper: a term that head-reduces to a non-probe head normal form cannot reach a probe.
stuckToAbsurd ::
    CombHeadStepsTo a nf ->
    HeadNF nf ->
    (forall i. nf :~: CProbe i -> Void) ->
    CombHeadStepsTo a (CProbe j) ->
    Void
stuckToAbsurd toNf nfNf notProbe toProbe =
    notProbe (detHeadNFUnique toNf toProbe nfNf combHeadStepProbe)

nfHead0 :: HeadNF (CComb op)
nfHead0 h = case h of {}

nfHead1 :: ArityGt1 op -> HeadNF (CApp (CComb op) x)
nfHead1 gt1 h = case gt1 of
    Gt1K -> case h of CHAppL hf -> case hf of {}
    Gt1A -> case h of CHAppL hf -> case hf of {}
    Gt1U -> case h of CHAppL hf -> case hf of {}
    Gt1S -> case h of CHAppL hf -> case hf of {}
    Gt1B -> case h of CHAppL hf -> case hf of {}
    Gt1C -> case h of CHAppL hf -> case hf of {}
    Gt1Z -> case h of CHAppL hf -> case hf of {}
    Gt1P -> case h of CHAppL hf -> case hf of {}
    Gt1R -> case h of CHAppL hf -> case hf of {}
    Gt1J -> case h of CHAppL hf -> case hf of {}
    Gt1K2 -> case h of CHAppL hf -> case hf of {}
    Gt1S' -> case h of CHAppL hf -> case hf of {}
    Gt1B' -> case h of CHAppL hf -> case hf of {}
    Gt1C' -> case h of CHAppL hf -> case hf of {}
    Gt1C'B -> case h of CHAppL hf -> case hf of {}
    Gt1O -> case h of CHAppL hf -> case hf of {}
    Gt1K3 -> case h of CHAppL hf -> case hf of {}
    Gt1K4 -> case h of CHAppL hf -> case hf of {}

nfHead2 :: ArityGt2 op -> HeadNF (CApp (CApp (CComb op) x) y)
nfHead2 gt2 h = case gt2 of
    Gt2S -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of {}
    Gt2B -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of {}
    Gt2C -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of {}
    Gt2Z -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of {}
    Gt2P -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of {}
    Gt2R -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of {}
    Gt2J -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of {}
    Gt2K2 -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of {}
    Gt2S' -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of {}
    Gt2B' -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of {}
    Gt2C' -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of {}
    Gt2C'B -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of {}
    Gt2O -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of {}
    Gt2K3 -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of {}
    Gt2K4 -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of {}

nfHead3 :: ArityGt3 op -> HeadNF (CApp (CApp (CApp (CComb op) x) y) z)
nfHead3 gt3 h = case gt3 of
    Gt3S' -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> case hf3 of {}
    Gt3B' -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> case hf3 of {}
    Gt3C' -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> case hf3 of {}
    Gt3C'B -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> case hf3 of {}
    Gt3O -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> case hf3 of {}
    Gt3K3 -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> case hf3 of {}
    Gt3K4 -> case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> case hf3 of {}

nfHead4K4 :: HeadNF (CApp (CApp (CApp (CApp (CComb CK4) x) y) z) w)
nfHead4K4 h = case h of CHAppL hf -> case hf of CHAppL hf2 -> case hf2 of CHAppL hf3 -> case hf3 of CHAppL hf4 -> case hf4 of {}

nfUnder :: UnderArity op args -> HeadNF (appSpine (CComb op) args)
nfUnder UA0 = nfHead0
nfUnder (UA1 gt1) = nfHead1 gt1
nfUnder (UA2 gt2) = nfHead2 gt2
nfUnder (UA3 gt3) = nfHead3 gt3
nfUnder UA4 = nfHead4K4

notProbeUnder :: UnderArity op args -> appSpine (CComb op) args :~: CProbe i -> Void
notProbeUnder UA0 eq = case eq of {}
notProbeUnder (UA1 _) eq = case eq of {}
notProbeUnder (UA2 _) eq = case eq of {}
notProbeUnder (UA3 _) eq = case eq of {}
notProbeUnder UA4 eq = case eq of {}

data NonCombHead (t :: CombTerm) where
    NCHVar :: NonCombHead (CVar x)
    NCHProbe :: NonCombHead (CProbe k)
    NCHApp :: NonCombHead f -> NonCombHead (CApp f a)

nchAppSpine :: forall f. foreach (as :: List CombTerm) -> NonCombHead f -> NonCombHead (appSpine f as)
nchAppSpine [] n = n
nchAppSpine (a : rs) n = nchAppSpine @(CApp f a) rs (NCHApp n)

nfNonCombHead :: NonCombHead t -> HeadNF t
nfNonCombHead NCHVar h = case h of {}
nfNonCombHead NCHProbe h = case h of {}
nfNonCombHead (NCHApp nch) h = case h of
    CHAppL hf -> nfNonCombHead nch hf
    CHI -> case nch of {}
    CHY -> case nch of {}
    CHK -> case nch of NCHApp n1 -> case n1 of {}
    CHA -> case nch of NCHApp n1 -> case n1 of {}
    CHU -> case nch of NCHApp n1 -> case n1 of {}
    CHS -> case nch of NCHApp n1 -> case n1 of NCHApp n2 -> case n2 of {}
    CHB -> case nch of NCHApp n1 -> case n1 of NCHApp n2 -> case n2 of {}
    CHC -> case nch of NCHApp n1 -> case n1 of NCHApp n2 -> case n2 of {}
    CHZ -> case nch of NCHApp n1 -> case n1 of NCHApp n2 -> case n2 of {}
    CHP -> case nch of NCHApp n1 -> case n1 of NCHApp n2 -> case n2 of {}
    CHR -> case nch of NCHApp n1 -> case n1 of NCHApp n2 -> case n2 of {}
    CHJ -> case nch of NCHApp n1 -> case n1 of NCHApp n2 -> case n2 of {}
    CHK2 -> case nch of NCHApp n1 -> case n1 of NCHApp n2 -> case n2 of {}
    CHS' -> case nch of NCHApp n1 -> case n1 of NCHApp n2 -> case n2 of NCHApp n3 -> case n3 of {}
    CHB' -> case nch of NCHApp n1 -> case n1 of NCHApp n2 -> case n2 of NCHApp n3 -> case n3 of {}
    CHC' -> case nch of NCHApp n1 -> case n1 of NCHApp n2 -> case n2 of NCHApp n3 -> case n3 of {}
    CHC'B -> case nch of NCHApp n1 -> case n1 of NCHApp n2 -> case n2 of NCHApp n3 -> case n3 of {}
    CHO -> case nch of NCHApp n1 -> case n1 of NCHApp n2 -> case n2 of NCHApp n3 -> case n3 of {}
    CHK3 -> case nch of NCHApp n1 -> case n1 of NCHApp n2 -> case n2 of NCHApp n3 -> case n3 of {}
    CHK4 -> case nch of NCHApp n1 -> case n1 of NCHApp n2 -> case n2 of NCHApp n3 -> case n3 of NCHApp n4 -> case n4 of {}

nfVarSpine :: foreach (x :: Nat) (as :: List CombTerm) -> HeadNF (appSpine (CVar x) as)
nfVarSpine x as = nfNonCombHead (nchAppSpine @(CVar x) as NCHVar)

notProbeVarSpine :: foreach (x :: Nat) (as :: List CombTerm) -> appSpine (CVar x) as :~: CProbe i -> Void
notProbeVarSpine _ [] eq = case eq of {}
notProbeVarSpine x (a : as) eq = notProbeAppSpine @(CVar x) @a as eq

nfProbeAppSpine :: foreach (k :: Nat) (a :: CombTerm) (as :: List CombTerm) -> HeadNF (appSpine (CApp (CProbe k) a) as)
nfProbeAppSpine k a as = nfNonCombHead (nchAppSpine @(CApp (CProbe k) a) as (NCHApp NCHProbe))

notProbeAppSpine :: forall f a i. foreach (as :: List CombTerm) -> appSpine (CApp f a) as :~: CProbe i -> Void
notProbeAppSpine [] eq = case eq of {}
notProbeAppSpine (x : rs) eq = notProbeAppSpine @(CApp f a) @x rs eq

-- | Generic forward head-step simulation for any 'OpElimSpec'.
elimOpHeadStep ::
    forall rest a b.
    foreach (c :: CombOp) (def :: CombTerm) ->
    OpElimSpec c def rest ->
    CombHeadStep a b ->
    CombHeadStepsPos (elimOp c def a) (elimOp c def b)
elimOpHeadStep c def spec h = case h of
    CHAppL hf -> chPosAppL (elimOpHeadStep c def spec hf)
    CHI -> dispatchHead @a @b c def spec CI ORI (\Refl -> CHI)
    CHY -> dispatchHead @a @b c def spec CY ORY (\Refl -> CHY)
    CHK -> dispatchHead @a @b c def spec CK ORK (\Refl -> CHK)
    CHA -> dispatchHead @a @b c def spec CA ORA (\Refl -> CHA)
    CHU -> dispatchHead @a @b c def spec CU ORU (\Refl -> CHU)
    CHS -> dispatchHead @a @b c def spec CS ORS (\Refl -> CHS)
    CHB -> dispatchHead @a @b c def spec CB ORB (\Refl -> CHB)
    CHC -> dispatchHead @a @b c def spec CC ORC (\Refl -> CHC)
    CHZ -> dispatchHead @a @b c def spec CZ ORZ (\Refl -> CHZ)
    CHP -> dispatchHead @a @b c def spec CP ORP (\Refl -> CHP)
    CHR -> dispatchHead @a @b c def spec CR ORR (\Refl -> CHR)
    CHJ -> dispatchHead @a @b c def spec CJ ORJ (\Refl -> CHJ)
    CHK2 -> dispatchHead @a @b c def spec CK2 ORK2 (\Refl -> CHK2)
    CHS' -> dispatchHead @a @b c def spec CS' ORS' (\Refl -> CHS')
    CHB' -> dispatchHead @a @b c def spec CB' ORB' (\Refl -> CHB')
    CHC' -> dispatchHead @a @b c def spec CC' ORC' (\Refl -> CHC')
    CHC'B -> dispatchHead @a @b c def spec CC'B ORC'B (\Refl -> CHC'B)
    CHO -> dispatchHead @a @b c def spec CO ORO (\Refl -> CHO)
    CHK3 -> dispatchHead @a @b c def spec CK3 ORK3 (\Refl -> CHK3)
    CHK4 -> dispatchHead @a @b c def spec CK4 ORK4 (\Refl -> CHK4)
  where
    dispatchHead ::
        forall a0 b0 rest0.
        foreach (c0 :: CombOp) (def0 :: CombTerm) ->
        OpElimSpec c0 def0 rest0 ->
        foreach (op :: CombOp) ->
        OpRule op a0 b0 ->
        (eqCombOp op c0 :~: False -> CombHeadStep (elimOp c0 def0 a0) (elimOp c0 def0 b0)) ->
        CombHeadStepsPos (elimOp c0 def0 a0) (elimOp c0 def0 b0)
    dispatchHead c0 _ (MkOpElimSpec _ stepC _) op rule mkOther = case eqCombOpDec op c0 of
        EqOpYes Refl _ -> stepC rule
        EqOpNo eqF -> PosHead (mkOther eqF) StarRefl

-- | Generic multi-step forward head simulation for any 'OpElimSpec'.
elimOpHeadSteps ::
    foreach (c :: CombOp) (def :: CombTerm) ->
    OpElimSpec c def rest ->
    CombHeadStepsTo a b ->
    CombHeadStepsTo (elimOp c def a) (elimOp c def b)
elimOpHeadSteps _ _ _ StarRefl = StarRefl
elimOpHeadSteps c def spec (StarStep h rest) =
    starTrans (chPosToStar (elimOpHeadStep c def spec h)) (elimOpHeadSteps c def spec rest)

-- | Generic single full-step simulation for any 'OpElimSpec'.
elimOpStep ::
    forall rest a b.
    foreach (c :: CombOp) (def :: CombTerm) ->
    OpElimSpec c def rest ->
    CombStep a b ->
    CombStepsTo (elimOp c def a) (elimOp c def b)
elimOpStep c def spec st = case st of
    CAppL sf -> combStepsAppL (elimOpStep c def spec sf)
    CAppR sa -> combStepsAppR (elimOpStep c def spec sa)
    CStepI -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHI))
    CStepY -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHY))
    CStepK -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHK))
    CStepA -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHA))
    CStepU -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHU))
    CStepS -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHS))
    CStepB -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHB))
    CStepC -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHC))
    CStepZ -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHZ))
    CStepP -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHP))
    CStepR -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHR))
    CStepJ -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHJ))
    CStepK2 -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHK2))
    CStepS' -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHS'))
    CStepB' -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHB'))
    CStepC' -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHC'))
    CStepC'B -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHC'B))
    CStepO -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHO))
    CStepK3 -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHK3))
    CStepK4 -> combHeadStepsToComb (chPosToStar (elimOpHeadStep @rest @a @b c def spec CHK4))

-- | Generic multi-step full forward simulation for any 'OpElimSpec'.
elimOpForward ::
    foreach (c :: CombOp) (def :: CombTerm) ->
    OpElimSpec c def rest ->
    CombStepsTo a b ->
    CombStepsTo (elimOp c def a) (elimOp c def b)
elimOpForward _ _ _ StarRefl = StarRefl
elimOpForward c def spec (StarStep st rest) =
    starTrans (elimOpStep c def spec st) (elimOpForward c def spec rest)

-- | Result of decomposing an application of @op@ to @args@ into either under-arity or one head step.
type OpSplit :: CombOp -> List CombTerm -> Type
data OpSplit op args where
    OpUnder :: UnderArity op args -> OpSplit op args
    OpSat ::
        Is rhs ->
        Is rest ->
        OpRule op lhs rhs ->
        appSpine (CComb op) args :~: appSpine lhs rest ->
        OpSplit op args

splitOpSpine :: foreach (op :: CombOp) (args :: List CombTerm) -> OpSplit op args
splitOpSpine op args = case args of
    [] -> OpUnder UA0
    x : rs1 -> case op of
        CI -> OpSat (Is x) (Is rs1) ORI Refl
        CY -> OpSat (Is (CApp x (CApp (CComb CY) x))) (Is rs1) ORY Refl
        CK -> case rs1 of
            [] -> OpUnder (UA1 Gt1K)
            y : rs2 -> OpSat (Is x) (Is rs2) (ORK :: OpRule CK (CApp (CApp (CComb CK) x) y) x) Refl
        CA -> case rs1 of
            [] -> OpUnder (UA1 Gt1A)
            y : rs2 -> OpSat (Is y) (Is rs2) (ORA :: OpRule CA (CApp (CApp (CComb CA) x) y) y) Refl
        CU -> case rs1 of
            [] -> OpUnder (UA1 Gt1U)
            y : rs2 -> OpSat (Is (CApp y x)) (Is rs2) ORU Refl
        CS -> case rs1 of
            [] -> OpUnder (UA1 Gt1S)
            y : rs2 -> case rs2 of
                [] -> OpUnder (UA2 Gt2S)
                z : rs3 -> OpSat (Is (CApp (CApp x z) (CApp y z))) (Is rs3) ORS Refl
        CB -> case rs1 of
            [] -> OpUnder (UA1 Gt1B)
            y : rs2 -> case rs2 of
                [] -> OpUnder (UA2 Gt2B)
                z : rs3 -> OpSat (Is (CApp x (CApp y z))) (Is rs3) ORB Refl
        CC -> case rs1 of
            [] -> OpUnder (UA1 Gt1C)
            y : rs2 -> case rs2 of
                [] -> OpUnder (UA2 Gt2C)
                z : rs3 -> OpSat (Is (CApp (CApp x z) y)) (Is rs3) ORC Refl
        CZ -> case rs1 of
            [] -> OpUnder (UA1 Gt1Z)
            y : rs2 -> case rs2 of
                [] -> OpUnder (UA2 Gt2Z)
                z : rs3 -> OpSat (Is (CApp x y)) (Is rs3) (ORZ :: OpRule CZ (CApp (CApp (CApp (CComb CZ) x) y) z) (CApp x y)) Refl
        CP -> case rs1 of
            [] -> OpUnder (UA1 Gt1P)
            y : rs2 -> case rs2 of
                [] -> OpUnder (UA2 Gt2P)
                z : rs3 -> OpSat (Is (CApp (CApp z x) y)) (Is rs3) ORP Refl
        CR -> case rs1 of
            [] -> OpUnder (UA1 Gt1R)
            y : rs2 -> case rs2 of
                [] -> OpUnder (UA2 Gt2R)
                z : rs3 -> OpSat (Is (CApp (CApp y z) x)) (Is rs3) ORR Refl
        CJ -> case rs1 of
            [] -> OpUnder (UA1 Gt1J)
            y : rs2 -> case rs2 of
                [] -> OpUnder (UA2 Gt2J)
                z : rs3 -> OpSat (Is (CApp z x)) (Is rs3) (ORJ :: OpRule CJ (CApp (CApp (CApp (CComb CJ) x) y) z) (CApp z x)) Refl
        CK2 -> case rs1 of
            [] -> OpUnder (UA1 Gt1K2)
            y : rs2 -> case rs2 of
                [] -> OpUnder (UA2 Gt2K2)
                z : rs3 -> OpSat (Is x) (Is rs3) (ORK2 :: OpRule CK2 (CApp (CApp (CApp (CComb CK2) x) y) z) x) Refl
        CS' -> case rs1 of
            [] -> OpUnder (UA1 Gt1S')
            f : rs2 -> case rs2 of
                [] -> OpUnder (UA2 Gt2S')
                g : rs3 -> case rs3 of
                    [] -> OpUnder (UA3 Gt3S')
                    arg : rs4 -> OpSat (Is (CApp (CApp x (CApp f arg)) (CApp g arg))) (Is rs4) ORS' Refl
        CB' -> case rs1 of
            [] -> OpUnder (UA1 Gt1B')
            f : rs2 -> case rs2 of
                [] -> OpUnder (UA2 Gt2B')
                g : rs3 -> case rs3 of
                    [] -> OpUnder (UA3 Gt3B')
                    arg : rs4 -> OpSat (Is (CApp (CApp x f) (CApp g arg))) (Is rs4) ORB' Refl
        CC' -> case rs1 of
            [] -> OpUnder (UA1 Gt1C')
            f : rs2 -> case rs2 of
                [] -> OpUnder (UA2 Gt2C')
                g : rs3 -> case rs3 of
                    [] -> OpUnder (UA3 Gt3C')
                    arg : rs4 -> OpSat (Is (CApp (CApp x (CApp f arg)) g)) (Is rs4) ORC' Refl
        CC'B -> case rs1 of
            [] -> OpUnder (UA1 Gt1C'B)
            f : rs2 -> case rs2 of
                [] -> OpUnder (UA2 Gt2C'B)
                g : rs3 -> case rs3 of
                    [] -> OpUnder (UA3 Gt3C'B)
                    arg : rs4 -> OpSat (Is (CApp (CApp x g) (CApp f arg))) (Is rs4) ORC'B Refl
        CO -> case rs1 of
            [] -> OpUnder (UA1 Gt1O)
            y : rs2 -> case rs2 of
                [] -> OpUnder (UA2 Gt2O)
                z : rs3 -> case rs3 of
                    [] -> OpUnder (UA3 Gt3O)
                    w : rs4 -> OpSat (Is (CApp (CApp w x) y)) (Is rs4) (ORO :: OpRule CO (CApp (CApp (CApp (CApp (CComb CO) x) y) z) w) (CApp (CApp w x) y)) Refl
        CK3 -> case rs1 of
            [] -> OpUnder (UA1 Gt1K3)
            y : rs2 -> case rs2 of
                [] -> OpUnder (UA2 Gt2K3)
                z : rs3 -> case rs3 of
                    [] -> OpUnder (UA3 Gt3K3)
                    w : rs4 -> OpSat (Is x) (Is rs4) (ORK3 :: OpRule CK3 (CApp (CApp (CApp (CApp (CComb CK3) x) y) z) w) x) Refl
        CK4 -> case rs1 of
            [] -> OpUnder (UA1 Gt1K4)
            y : rs2 -> case rs2 of
                [] -> OpUnder (UA2 Gt2K4)
                z : rs3 -> case rs3 of
                    [] -> OpUnder (UA3 Gt3K4)
                    w : rs4 -> case rs4 of
                        [] -> OpUnder UA4
                        v : rs5 -> OpSat (Is x) (Is rs5) (ORK4 :: OpRule CK4 (CApp (CApp (CApp (CApp (CApp (CComb CK4) x) y) z) w) v) x) Refl

opRuleHead :: OpRule op a b -> CombHeadStep a b
opRuleHead ORI = CHI
opRuleHead ORY = CHY
opRuleHead ORK = CHK
opRuleHead ORA = CHA
opRuleHead ORU = CHU
opRuleHead ORS = CHS
opRuleHead ORB = CHB
opRuleHead ORC = CHC
opRuleHead ORZ = CHZ
opRuleHead ORP = CHP
opRuleHead ORR = CHR
opRuleHead ORJ = CHJ
opRuleHead ORK2 = CHK2
opRuleHead ORS' = CHS'
opRuleHead ORB' = CHB'
opRuleHead ORC' = CHC'
opRuleHead ORC'B = CHC'B
opRuleHead ORO = CHO
opRuleHead ORK3 = CHK3
opRuleHead ORK4 = CHK4

underMapElimOp :: forall c def op args. UnderArity op args -> UnderArity op (mapElimOp c def args)
underMapElimOp UA0 = UA0
underMapElimOp (UA1 gt1) = UA1 gt1
underMapElimOp (UA2 gt2) = UA2 gt2
underMapElimOp (UA3 gt3) = UA3 gt3
underMapElimOp UA4 = UA4

-- | Bounded backward reflection on an accumulated spine (lexicographic on @(n, t)@).
elimOpReflectAcc ::
    forall rest i.
    foreach (n :: Nat) (c :: CombOp) (def :: CombTerm) ->
    OpElimSpec c def rest ->
    foreach (t :: CombTerm) (args :: List CombTerm) ->
    CombHeadStepsLe n (elimOp c def (appSpine t args)) (CProbe i) ->
    CombHeadStepsTo (appSpine t args) (CProbe i)
elimOpReflectAcc n c def spec (CApp f a) args le =
    elimOpReflectAcc n c def spec f (a : args) le
elimOpReflectAcc _ c def _ (CVar x) args le =
    case elimOpAppSpine c def (CVar x) args of
        Refl ->
            absurd
                ( stuckToAbsurd
                    StarRefl
                    (nfVarSpine x (mapElimOp c def args))
                    (notProbeVarSpine x (mapElimOp c def args))
                    (combHeadLeToSteps le)
                )
elimOpReflectAcc _ c def _ (CProbe k) args le = case args of
    [] ->
        case detHeadNFUnique StarRefl (combHeadLeToSteps le) combHeadStepProbe combHeadStepProbe of
            Refl -> StarRefl
    a : as ->
        case elimOpAppSpine c def (CApp (CProbe k) a) as of
            Refl ->
                absurd
                    ( stuckToAbsurd
                        StarRefl
                        (nfProbeAppSpine k (elimOp c def a) (mapElimOp c def as))
                        (notProbeAppSpine @(CProbe k) @(elimOp c def a) (mapElimOp c def as))
                        (combHeadLeToSteps le)
                    )
elimOpReflectAcc n c def spec (CComb op) args le =
    case splitOpSpine op args of
        OpUnder ua -> case elimOpAppSpine c def (CComb op) args of
            Refl -> case eqCombOpDec op c of
                EqOpYes Refl eqT -> case eqT of
                    Refl -> case spec of
                        MkOpElimSpec _ _ underStuck -> absurd (underStuck (underMapElimOp @c @def ua) (combHeadLeToSteps le))
                EqOpNo eqF -> case eqF of
                    Refl ->
                        let ua' = underMapElimOp @c @def ua
                         in absurd (stuckToAbsurd StarRefl (nfUnder ua') (notProbeUnder ua') (combHeadLeToSteps le))
        OpSat (Is rhs) (Is rest) rule eqSpine -> case eqSpine of
            Refl ->
                let hSrc = chStepAppSpine rest (opRuleHead rule)
                    posFull = elimOpHeadStep c def spec hSrc
                 in case n of
                        Zero -> case le of
                            HLRefl -> case posFull of
                                PosHead hFirst _ -> combHeadStepProbe hFirst
                        Succ n' ->
                            StarStep hSrc (elimOpReflectAcc n' c def spec rhs rest (detHeadPosLe posFull le))

-- | Generic backward reflection: any probe head reduction after eliminating @c@ reflects back before elimination.
elimOpReflect ::
    forall rest i.
    foreach (c :: CombOp) (def :: CombTerm) ->
    OpElimSpec c def rest ->
    foreach (t :: CombTerm) ->
    CombHeadStepsTo (elimOp c def t) (CProbe i) ->
    CombHeadStepsTo t (CProbe i)
elimOpReflect c def spec t steps = case combHeadStepsToLe steps of
    MkSomeHeadLe n le -> elimOpReflectAcc n c def spec t [] le

-- | Generic two-way probe adequacy for any 'OpElimSpec' pass.
elimOpAdequacy ::
    forall rest i.
    foreach (c :: CombOp) (def :: CombTerm) ->
    OpElimSpec c def rest ->
    foreach (t :: CombTerm) ->
    Iff (CombHeadStepsTo t (CProbe i)) (CombHeadStepsTo (elimOp c def t) (CProbe i))
elimOpAdequacy c def spec t = Iff (elimOpHeadSteps c def spec) (elimOpReflect c def spec t)

-- | Generic single-step forward simulation for 'OpForwardSpec'.
elimOpStepFwd ::
    forall rest a b.
    foreach (c :: CombOp) (def :: CombTerm) ->
    OpForwardSpec c def rest ->
    CombStep a b ->
    CombStepsTo (elimOp c def a) (elimOp c def b)
elimOpStepFwd c def spec st = case st of
    CAppL sf -> combStepsAppL (elimOpStepFwd c def spec sf)
    CAppR sa -> combStepsAppR (elimOpStepFwd c def spec sa)
    CStepI -> dispatchFwd @a @b c def spec CI ORI (\Refl -> CStepI)
    CStepY -> dispatchFwd @a @b c def spec CY ORY (\Refl -> CStepY)
    CStepK -> dispatchFwd @a @b c def spec CK ORK (\Refl -> CStepK)
    CStepA -> dispatchFwd @a @b c def spec CA ORA (\Refl -> CStepA)
    CStepU -> dispatchFwd @a @b c def spec CU ORU (\Refl -> CStepU)
    CStepS -> dispatchFwd @a @b c def spec CS ORS (\Refl -> CStepS)
    CStepB -> dispatchFwd @a @b c def spec CB ORB (\Refl -> CStepB)
    CStepC -> dispatchFwd @a @b c def spec CC ORC (\Refl -> CStepC)
    CStepZ -> dispatchFwd @a @b c def spec CZ ORZ (\Refl -> CStepZ)
    CStepP -> dispatchFwd @a @b c def spec CP ORP (\Refl -> CStepP)
    CStepR -> dispatchFwd @a @b c def spec CR ORR (\Refl -> CStepR)
    CStepJ -> dispatchFwd @a @b c def spec CJ ORJ (\Refl -> CStepJ)
    CStepK2 -> dispatchFwd @a @b c def spec CK2 ORK2 (\Refl -> CStepK2)
    CStepS' -> dispatchFwd @a @b c def spec CS' ORS' (\Refl -> CStepS')
    CStepB' -> dispatchFwd @a @b c def spec CB' ORB' (\Refl -> CStepB')
    CStepC' -> dispatchFwd @a @b c def spec CC' ORC' (\Refl -> CStepC')
    CStepC'B -> dispatchFwd @a @b c def spec CC'B ORC'B (\Refl -> CStepC'B)
    CStepO -> dispatchFwd @a @b c def spec CO ORO (\Refl -> CStepO)
    CStepK3 -> dispatchFwd @a @b c def spec CK3 ORK3 (\Refl -> CStepK3)
    CStepK4 -> dispatchFwd @a @b c def spec CK4 ORK4 (\Refl -> CStepK4)
  where
    dispatchFwd ::
        forall a0 b0 rest0.
        foreach (c0 :: CombOp) (def0 :: CombTerm) ->
        OpForwardSpec c0 def0 rest0 ->
        foreach (op :: CombOp) ->
        OpRule op a0 b0 ->
        (eqCombOp op c0 :~: False -> CombStep (elimOp c0 def0 a0) (elimOp c0 def0 b0)) ->
        CombStepsTo (elimOp c0 def0 a0) (elimOp c0 def0 b0)
    dispatchFwd c0 _ (MkOpForwardSpec _ stepC) op rule mkOther = case eqCombOpDec op c0 of
        EqOpYes Refl _ -> stepC rule
        EqOpNo eqF -> starSingle (mkOther eqF)

-- | Generic multi-step forward simulation for 'OpForwardSpec'.
elimOpForwardStar ::
    foreach (c :: CombOp) (def :: CombTerm) ->
    OpForwardSpec c def rest ->
    CombStepsTo a b ->
    CombStepsTo (elimOp c def a) (elimOp c def b)
elimOpForwardStar _ _ _ StarRefl = StarRefl
elimOpForwardStar c def spec (StarStep st rest) =
    starTrans (elimOpStepFwd c def spec st) (elimOpForwardStar c def spec rest)

-- | Probe preservation through an 'OpForwardSpec' pass via standardization.
elimOpForwardProbe ::
    foreach (c :: CombOp) (def :: CombTerm) ->
    OpForwardSpec c def rest ->
    CombHeadStepsTo a (CProbe i) ->
    CombHeadStepsTo (elimOp c def a) (CProbe i)
elimOpForwardProbe c def spec hs =
    combStandardize (elimOpForwardStar c def spec (combHeadStepsToComb hs))

-- | Generic single-step joinability simulation for 'OpJoinSpec'.
elimOpStepJoin ::
    forall rest a b.
    foreach (c :: CombOp) (def :: CombTerm) ->
    OpJoinSpec c def rest ->
    CombStep a b ->
    CombJoin (elimOp c def a) (elimOp c def b)
elimOpStepJoin c def spec st = case st of
    CAppL sf -> case elimOpStepJoin c def spec sf of
        MkJoin fw bw -> MkJoin (combStepsAppL fw) (combStepsAppL bw)
    CAppR sa -> case elimOpStepJoin c def spec sa of
        MkJoin fw bw -> MkJoin (combStepsAppR fw) (combStepsAppR bw)
    CStepI -> dispatchJoin @a @b c def spec CI ORI (\Refl -> CStepI)
    CStepY -> dispatchJoin @a @b c def spec CY ORY (\Refl -> CStepY)
    CStepK -> dispatchJoin @a @b c def spec CK ORK (\Refl -> CStepK)
    CStepA -> dispatchJoin @a @b c def spec CA ORA (\Refl -> CStepA)
    CStepU -> dispatchJoin @a @b c def spec CU ORU (\Refl -> CStepU)
    CStepS -> dispatchJoin @a @b c def spec CS ORS (\Refl -> CStepS)
    CStepB -> dispatchJoin @a @b c def spec CB ORB (\Refl -> CStepB)
    CStepC -> dispatchJoin @a @b c def spec CC ORC (\Refl -> CStepC)
    CStepZ -> dispatchJoin @a @b c def spec CZ ORZ (\Refl -> CStepZ)
    CStepP -> dispatchJoin @a @b c def spec CP ORP (\Refl -> CStepP)
    CStepR -> dispatchJoin @a @b c def spec CR ORR (\Refl -> CStepR)
    CStepJ -> dispatchJoin @a @b c def spec CJ ORJ (\Refl -> CStepJ)
    CStepK2 -> dispatchJoin @a @b c def spec CK2 ORK2 (\Refl -> CStepK2)
    CStepS' -> dispatchJoin @a @b c def spec CS' ORS' (\Refl -> CStepS')
    CStepB' -> dispatchJoin @a @b c def spec CB' ORB' (\Refl -> CStepB')
    CStepC' -> dispatchJoin @a @b c def spec CC' ORC' (\Refl -> CStepC')
    CStepC'B -> dispatchJoin @a @b c def spec CC'B ORC'B (\Refl -> CStepC'B)
    CStepO -> dispatchJoin @a @b c def spec CO ORO (\Refl -> CStepO)
    CStepK3 -> dispatchJoin @a @b c def spec CK3 ORK3 (\Refl -> CStepK3)
    CStepK4 -> dispatchJoin @a @b c def spec CK4 ORK4 (\Refl -> CStepK4)
  where
    dispatchJoin ::
        forall a0 b0 rest0.
        foreach (c0 :: CombOp) (def0 :: CombTerm) ->
        OpJoinSpec c0 def0 rest0 ->
        foreach (op :: CombOp) ->
        OpRule op a0 b0 ->
        (eqCombOp op c0 :~: False -> CombStep (elimOp c0 def0 a0) (elimOp c0 def0 b0)) ->
        CombJoin (elimOp c0 def0 a0) (elimOp c0 def0 b0)
    dispatchJoin c0 _ (MkOpJoinSpec _ joinC) op rule mkOther = case eqCombOpDec op c0 of
        EqOpYes Refl _ -> joinC rule
        EqOpNo eqF -> MkJoin (starSingle (mkOther eqF)) StarRefl

-- | Generic multi-step joinability simulation for 'OpJoinSpec' via 'combConfluentR'.
elimOpStarJoin ::
    foreach (c :: CombOp) (def :: CombTerm) ->
    OpJoinSpec c def rest ->
    foreach (a :: CombTerm) ->
    CombStepsTo a b ->
    CombJoin (elimOp c def a) (elimOp c def b)
elimOpStarJoin _ _ _ _ StarRefl = joinRefl
elimOpStarJoin c def spec a (StarStep st rest) = case combStepTarget a st of
    Reveal mid Refl ->
        combJoinTrans
            (elimOp c def mid)
            (elimOpStepJoin c def spec st)
            (elimOpStarJoin c def spec mid rest)

-- | Probe preservation through an 'OpJoinSpec' pass via confluence and standardization.
elimOpJoinProbe ::
    foreach (c :: CombOp) (def :: CombTerm) ->
    OpJoinSpec c def rest ->
    foreach (a :: CombTerm) ->
    CombHeadStepsTo a (CProbe i) ->
    CombHeadStepsTo (elimOp c def a) (CProbe i)
elimOpJoinProbe c def spec a hs =
    combStandardize (combJoinToProbe (elimOpStarJoin c def spec a (combHeadStepsToComb hs)))

--------------------------------------------------------------------------------
-- Part 3: All 18 individual CakeML-style combinator elimination passes
--------------------------------------------------------------------------------

-- | Pass 2: eliminate @K4 := Z K3@.
specK4 :: OpElimSpec CK4 (defOf CK4) BasisNoK4
specK4 =
    MkOpElimSpec
        (IBApp (IBComb (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere))))))) (IBComb MemHere))
        (\rule -> case rule of ORK4 -> PosHead (CHAppL (CHAppL (CHAppL CHZ))) (starSingle CHK3))
        ( \ua hs -> case ua of
            UA0 -> stuckToAbsurd StarRefl (nfHead1 Gt1Z) (\eq -> case eq of {}) hs
            UA1 _ -> stuckToAbsurd StarRefl (nfHead2 Gt2Z) (\eq -> case eq of {}) hs
            UA2 _ -> stuckToAbsurd (starSingle CHZ) (nfHead1 Gt1K3) (\eq -> case eq of {}) hs
            UA3 _ -> stuckToAbsurd (starSingle (CHAppL CHZ)) (nfHead2 Gt2K3) (\eq -> case eq of {}) hs
            UA4 -> stuckToAbsurd (starSingle (CHAppL (CHAppL CHZ))) (nfHead3 Gt3K3) (\eq -> case eq of {}) hs
        )

-- | Pass 3: eliminate @K3 := Z K2@.
specK3 :: OpElimSpec CK3 (defOf CK3) BasisNoK3
specK3 =
    MkOpElimSpec
        (IBApp (IBComb (MemThere (MemThere (MemThere (MemThere (MemThere MemHere)))))) (IBComb MemHere))
        (\rule -> case rule of ORK3 -> PosHead (CHAppL (CHAppL CHZ)) (starSingle CHK2))
        ( \ua hs -> case ua of
            UA0 -> stuckToAbsurd StarRefl (nfHead1 Gt1Z) (\eq -> case eq of {}) hs
            UA1 _ -> stuckToAbsurd StarRefl (nfHead2 Gt2Z) (\eq -> case eq of {}) hs
            UA2 _ -> stuckToAbsurd (starSingle CHZ) (nfHead1 Gt1K2) (\eq -> case eq of {}) hs
            UA3 _ -> stuckToAbsurd (starSingle (CHAppL CHZ)) (nfHead2 Gt2K2) (\eq -> case eq of {}) hs
        )

-- | Pass 4: eliminate @K2 := Z K@.
specK2 :: OpElimSpec CK2 (defOf CK2) BasisNoK2
specK2 =
    MkOpElimSpec
        ( IBApp
            (IBComb (MemThere (MemThere (MemThere (MemThere MemHere)))))
            (IBComb (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere)))))))))))))))))
        )
        (\rule -> case rule of ORK2 -> PosHead (CHAppL CHZ) (starSingle CHK))
        ( \ua hs -> case ua of
            UA0 -> stuckToAbsurd StarRefl (nfHead1 Gt1Z) (\eq -> case eq of {}) hs
            UA1 _ -> stuckToAbsurd StarRefl (nfHead2 Gt2Z) (\eq -> case eq of {}) hs
            UA2 _ -> stuckToAbsurd (starSingle CHZ) (nfHead1 Gt1K) (\eq -> case eq of {}) hs
            UA3 g -> case g of {}
        )

-- | Pass 5: eliminate @O := B (B K) P@.
specO :: OpElimSpec CO (defOf CO) BasisNoO
specO =
    MkOpElimSpec
        ib
        ( \rule -> case rule of
            ORO ->
                PosHead
                    (CHAppL (CHAppL (CHAppL CHB)))
                    (StarStep (CHAppL (CHAppL CHB)) (StarStep (CHAppL CHK) (starSingle CHP)))
        )
        ( \ua hs -> case ua of
            UA0 -> stuckToAbsurd StarRefl (nfHead2 Gt2B) (\eq -> case eq of {}) hs
            UA1 _ -> stuckToAbsurd (starSingle CHB) (nfHead2 Gt2B) (\eq -> case eq of {}) hs
            UA2 _ -> stuckToAbsurd (StarStep (CHAppL CHB) (starSingle CHB)) (nfHead1 Gt1K) (\eq -> case eq of {}) hs
            UA3 _ -> stuckToAbsurd (StarStep (CHAppL (CHAppL CHB)) (StarStep (CHAppL CHB) (starSingle CHK))) (nfHead2 Gt2P) (\eq -> case eq of {}) hs
        )
  where
    memB = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere))))))))))
    memK = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere))))))))))))))
    memP = MemThere (MemThere MemHere)
    ib = IBApp (IBApp (IBComb memB) (IBApp (IBComb memB) (IBComb memK))) (IBComb memP)

-- | Pass 6: eliminate @J := Z U@.
specJ :: OpElimSpec CJ (defOf CJ) BasisNoJ
specJ =
    MkOpElimSpec
        (IBApp (IBComb (MemThere (MemThere MemHere))) (IBComb (MemThere (MemThere (MemThere MemHere)))))
        (\rule -> case rule of ORJ -> PosHead (CHAppL CHZ) (starSingle CHU))
        ( \ua hs -> case ua of
            UA0 -> stuckToAbsurd StarRefl (nfHead1 Gt1Z) (\eq -> case eq of {}) hs
            UA1 _ -> stuckToAbsurd StarRefl (nfHead2 Gt2Z) (\eq -> case eq of {}) hs
            UA2 _ -> stuckToAbsurd (starSingle CHZ) (nfHead1 Gt1U) (\eq -> case eq of {}) hs
            UA3 g -> case g of {}
        )

-- | Pass 7: eliminate @R := C C@.
specR :: OpElimSpec CR (defOf CR) BasisNoR
specR =
    MkOpElimSpec
        ib
        (\rule -> case rule of ORR -> PosHead (CHAppL CHC) (starSingle CHC))
        ( \ua hs -> case ua of
            UA0 -> stuckToAbsurd StarRefl (nfHead1 Gt1C) (\eq -> case eq of {}) hs
            UA1 _ -> stuckToAbsurd StarRefl (nfHead2 Gt2C) (\eq -> case eq of {}) hs
            UA2 _ -> stuckToAbsurd (starSingle CHC) (nfHead2 Gt2C) (\eq -> case eq of {}) hs
            UA3 g -> case g of {}
        )
  where
    memC = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere)))))))
    ib = IBApp (IBComb memC) (IBComb memC)

-- | Pass 8: eliminate @P := B C U@.
specP :: OpElimSpec CP (defOf CP) BasisNoP
specP =
    MkOpElimSpec
        ib
        (\rule -> case rule of ORP -> PosHead (CHAppL (CHAppL CHB)) (StarStep CHC (starSingle (CHAppL CHU))))
        ( \ua hs -> case ua of
            UA0 -> stuckToAbsurd StarRefl (nfHead2 Gt2B) (\eq -> case eq of {}) hs
            UA1 _ -> stuckToAbsurd (starSingle CHB) (nfHead1 Gt1C) (\eq -> case eq of {}) hs
            UA2 _ -> stuckToAbsurd (starSingle (CHAppL CHB)) (nfHead2 Gt2C) (\eq -> case eq of {}) hs
            UA3 g -> case g of {}
        )
  where
    memU = MemThere MemHere
    memC = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere))))))
    memB = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere)))))))
    ib = IBApp (IBApp (IBComb memB) (IBComb memC)) (IBComb memU)

-- | Pass 9: eliminate @Z := B K@.
specZ :: OpElimSpec CZ (defOf CZ) BasisNoZ
specZ =
    MkOpElimSpec
        ib
        (\rule -> case rule of ORZ -> PosHead (CHAppL CHB) (starSingle CHK))
        ( \ua hs -> case ua of
            UA0 -> stuckToAbsurd StarRefl (nfHead1 Gt1B) (\eq -> case eq of {}) hs
            UA1 _ -> stuckToAbsurd StarRefl (nfHead2 Gt2B) (\eq -> case eq of {}) hs
            UA2 _ -> stuckToAbsurd (starSingle CHB) (nfHead1 Gt1K) (\eq -> case eq of {}) hs
            UA3 g -> case g of {}
        )
  where
    memB = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere))))))
    memK = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere))))))))))
    ib = IBApp (IBComb memB) (IBComb memK)

-- | Pass 10: eliminate @U := C I@.
specU :: OpElimSpec CU (defOf CU) BasisNoU
specU =
    MkOpElimSpec
        ib
        (\rule -> case rule of ORU -> PosHead CHC (starSingle (CHAppL CHI)))
        ( \ua hs -> case ua of
            UA0 -> stuckToAbsurd StarRefl (nfHead1 Gt1C) (\eq -> case eq of {}) hs
            UA1 _ -> stuckToAbsurd StarRefl (nfHead2 Gt2C) (\eq -> case eq of {}) hs
            UA2 g -> case g of {}
            UA3 g -> case g of {}
        )
  where
    memC = MemThere (MemThere (MemThere (MemThere (MemThere MemHere))))
    memI = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere)))))))
    ib = IBApp (IBComb memC) (IBComb memI)

-- | Pass 11: eliminate @A := K I@.
specA :: OpElimSpec CA (defOf CA) BasisNoA
specA =
    MkOpElimSpec
        ib
        (\rule -> case rule of ORA -> PosHead (CHAppL CHK) (starSingle CHI))
        ( \ua hs -> case ua of
            UA0 -> stuckToAbsurd StarRefl (nfHead1 Gt1K) (\eq -> case eq of {}) hs
            UA1 _ -> stuckToAbsurd (starSingle CHK) nfHead0 (\eq -> case eq of {}) hs
            UA2 g -> case g of {}
            UA3 g -> case g of {}
        )
  where
    memI = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere))))))
    memK = MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere (MemThere MemHere))))))))
    ib = IBApp (IBComb memK) (IBComb memI)

-- | Pass 12: eliminate @C'B := C' B@.
specC'B :: OpElimSpec CC'B (defOf CC'B) BasisNoC'B
specC'B =
    MkOpElimSpec
        ib
        (\rule -> case rule of ORC'B -> PosHead (CHAppL CHC') (starSingle CHB))
        ( \ua hs -> case ua of
            UA0 -> stuckToAbsurd StarRefl (nfHead1 Gt1C') (\eq -> case eq of {}) hs
            UA1 _ -> stuckToAbsurd StarRefl (nfHead2 Gt2C') (\eq -> case eq of {}) hs
            UA2 _ -> stuckToAbsurd StarRefl (nfHead3 Gt3C') (\eq -> case eq of {}) hs
            UA3 _ -> stuckToAbsurd (starSingle CHC') (nfHead2 Gt2B) (\eq -> case eq of {}) hs
        )
  where
    memB = MemThere (MemThere (MemThere (MemThere MemHere)))
    ib = IBApp (IBComb MemHere) (IBComb memB)

-- | Pass 13: eliminate @C' := B (B C) B@.
specC' :: OpElimSpec CC' (defOf CC') BasisNoC'
specC' =
    MkOpElimSpec
        ib
        ( \rule -> case rule of
            ORC' ->
                PosHead
                    (CHAppL (CHAppL (CHAppL CHB)))
                    (StarStep (CHAppL (CHAppL CHB)) (StarStep CHC (starSingle (CHAppL CHB))))
        )
        ( \ua hs -> case ua of
            UA0 -> stuckToAbsurd StarRefl (nfHead2 Gt2B) (\eq -> case eq of {}) hs
            UA1 _ -> stuckToAbsurd (starSingle CHB) (nfHead2 Gt2B) (\eq -> case eq of {}) hs
            UA2 _ -> stuckToAbsurd (StarStep (CHAppL CHB) (starSingle CHB)) (nfHead1 Gt1C) (\eq -> case eq of {}) hs
            UA3 _ -> stuckToAbsurd (StarStep (CHAppL (CHAppL CHB)) (starSingle (CHAppL CHB))) (nfHead2 Gt2C) (\eq -> case eq of {}) hs
        )
  where
    memC = MemThere (MemThere MemHere)
    memB = MemThere (MemThere (MemThere MemHere))
    ib = IBApp (IBApp (IBComb memB) (IBApp (IBComb memB) (IBComb memC))) (IBComb memB)

-- | Pass 14: eliminate @B' := B B@.
specB' :: OpElimSpec CB' (defOf CB') BasisNoB'
specB' =
    MkOpElimSpec
        ib
        (\rule -> case rule of ORB' -> PosHead (CHAppL (CHAppL CHB)) (starSingle CHB))
        ( \ua hs -> case ua of
            UA0 -> stuckToAbsurd StarRefl (nfHead1 Gt1B) (\eq -> case eq of {}) hs
            UA1 _ -> stuckToAbsurd StarRefl (nfHead2 Gt2B) (\eq -> case eq of {}) hs
            UA2 _ -> stuckToAbsurd (starSingle CHB) (nfHead1 Gt1B) (\eq -> case eq of {}) hs
            UA3 _ -> stuckToAbsurd (starSingle (CHAppL CHB)) (nfHead2 Gt2B) (\eq -> case eq of {}) hs
        )
  where
    memB = MemThere (MemThere MemHere)
    ib = IBApp (IBComb memB) (IBComb memB)

-- | Pass 15: eliminate @S' := B (B S) B@.
specS' :: OpElimSpec CS' (defOf CS') BasisSKIBCY
specS' =
    MkOpElimSpec
        ib
        ( \rule -> case rule of
            ORS' ->
                PosHead
                    (CHAppL (CHAppL (CHAppL CHB)))
                    (StarStep (CHAppL (CHAppL CHB)) (StarStep CHS (starSingle (CHAppL CHB))))
        )
        ( \ua hs -> case ua of
            UA0 -> stuckToAbsurd StarRefl (nfHead2 Gt2B) (\eq -> case eq of {}) hs
            UA1 _ -> stuckToAbsurd (starSingle CHB) (nfHead2 Gt2B) (\eq -> case eq of {}) hs
            UA2 _ -> stuckToAbsurd (StarStep (CHAppL CHB) (starSingle CHB)) (nfHead1 Gt1S) (\eq -> case eq of {}) hs
            UA3 _ -> stuckToAbsurd (StarStep (CHAppL (CHAppL CHB)) (starSingle (CHAppL CHB))) (nfHead2 Gt2S) (\eq -> case eq of {}) hs
        )
  where
    memB = MemThere MemHere
    memS = MemThere (MemThere (MemThere (MemThere MemHere)))
    ib = IBApp (IBApp (IBComb memB) (IBApp (IBComb memB) (IBComb memS))) (IBComb memB)

-- | Pass 16: eliminate @C := S (B B S) (K K)@ (pure forward simulation into @SKIBY@).
specC :: OpForwardSpec CC (defOf CC) BasisSKIBY
specC =
    MkOpForwardSpec
        ib
        ( \rule -> case rule of
            ORC ->
                StarStep
                    (CAppL (CAppL CStepS))
                    ( StarStep
                        (CAppL (CAppL (CAppL CStepB)))
                        ( StarStep
                            (CAppL CStepB)
                            ( StarStep
                                CStepS
                                (StarStep (CAppR (CAppL (CAppL CStepK))) (starSingle (CAppR CStepK)))
                            )
                        )
                    )
        )
  where
    memB = MemHere
    memS = MemThere (MemThere (MemThere MemHere))
    memK = MemThere (MemThere (MemThere (MemThere MemHere)))
    ib =
        IBApp
            (IBApp (IBComb memS) (IBApp (IBApp (IBComb memB) (IBComb memB)) (IBComb memS)))
            (IBApp (IBComb memK) (IBComb memK))

-- | Pass 17: eliminate @B := S (K S) K@.
specB :: OpElimSpec CB (defOf CB) BasisSKIY
specB =
    MkOpElimSpec
        ib
        ( \rule -> case rule of
            ORB ->
                PosHead
                    (CHAppL (CHAppL CHS))
                    (StarStep (CHAppL (CHAppL (CHAppL CHK))) (StarStep CHS (starSingle (CHAppL CHK))))
        )
        ( \ua hs -> case ua of
            UA0 -> stuckToAbsurd StarRefl (nfHead2 Gt2S) (\eq -> case eq of {}) hs
            UA1 _ -> stuckToAbsurd (StarStep CHS (starSingle (CHAppL CHK))) (nfHead1 Gt1S) (\eq -> case eq of {}) hs
            UA2 _ -> stuckToAbsurd (StarStep (CHAppL CHS) (starSingle (CHAppL (CHAppL CHK)))) (nfHead2 Gt2S) (\eq -> case eq of {}) hs
            UA3 g -> case g of {}
        )
  where
    memS = MemThere (MemThere MemHere)
    memK = MemThere (MemThere (MemThere MemHere))
    ib = IBApp (IBApp (IBComb memS) (IBApp (IBComb memK) (IBComb memS))) (IBComb memK)

-- | Helper: @defOf CB@ reduces @B x y z ->* x (y z)@ in four steps.
defBSteps :: CombStepsTo (CApp (CApp (CApp (defOf CB) x) y) z) (CApp x (CApp y z))
defBSteps =
    StarStep
        (CAppL (CAppL CStepS))
        (StarStep (CAppL (CAppL (CAppL CStepK))) (StarStep CStepS (starSingle (CAppL CStepK))))

-- | Helper: @elimB (defOf CC)@ reduces @C x y z ->* (x z) y@.
defCSKISteps :: CombStepsTo (CApp (CApp (CApp (elimB (defOf CC)) x) y) z) (CApp (CApp x z) y)
defCSKISteps =
    starTrans
        (combStepsAppL (combStepsAppL (starSingle CStepS)))
        ( starTrans
            (combStepsAppL (combStepsAppL (combStepsAppL defBSteps)))
            ( starTrans
                (combStepsAppL defBSteps)
                ( StarStep
                    CStepS
                    (StarStep (CAppR (CAppL (CAppL CStepK))) (starSingle (CAppR CStepK)))
                )
            )
        )

-- | Pass 18: eliminate Curry @Y := B (S I I) (C B (S I I))@ (expanded in @{S, K, I}@).
specY :: OpJoinSpec CY (defOf CY) BasisSKI
specY =
    MkOpJoinSpec
        ib
        ( \rule -> case rule of
            ORY ->
                let lhs =
                        starTrans
                            defBSteps
                            ( StarStep
                                CStepS
                                ( StarStep
                                    (CAppL CStepI)
                                    ( StarStep
                                        (CAppR CStepI)
                                        (starTrans (combStepsAppL defCSKISteps) defBSteps)
                                    )
                                )
                            )
                    rhs = combStepsAppR defBSteps
                 in MkJoin lhs rhs
        )
  where
    memI = MemHere
    memS = MemThere MemHere
    memK = MemThere (MemThere MemHere)
    ibB = IBApp (IBApp (IBComb memS) (IBApp (IBComb memK) (IBComb memS))) (IBComb memK)
    ibC = IBApp (IBApp (IBComb memS) (IBApp (IBApp ibB ibB) (IBComb memS))) (IBApp (IBComb memK) (IBComb memK))
    ibII = IBApp (IBApp (IBComb memS) (IBComb memI)) (IBComb memI)
    ib = IBApp (IBApp ibB ibII) (IBApp (IBApp ibC ibB) ibII)

-- | Pass 19: eliminate @I := S K K@.
specI :: OpElimSpec CI (defOf CI) BasisSK
specI =
    MkOpElimSpec
        ib
        (\rule -> case rule of ORI -> PosHead CHS (starSingle CHK))
        ( \ua hs -> case ua of
            UA0 -> stuckToAbsurd StarRefl (nfHead2 Gt2S) (\eq -> case eq of {}) hs
            UA1 g -> case g of {}
            UA2 g -> case g of {}
            UA3 g -> case g of {}
        )
  where
    memS = MemHere
    memK = MemThere MemHere
    ib = IBApp (IBApp (IBComb memS) (IBComb memK)) (IBComb memK)

--------------------------------------------------------------------------------
-- Part 4: Composed multi-pass lowering theorems across the CakeML stack
--------------------------------------------------------------------------------

-- | 'lowerToSKIBCY' commutes with 'appProbesC'.
lowerToSKIBCYAppProbes ::
    foreach (t :: CombTerm) (n :: Nat) ->
    lowerToSKIBCY (appProbesC t n) :~: appProbesC (lowerToSKIBCY t) n
lowerToSKIBCYAppProbes t n =
    case elimOpAppProbes CK4 (defOf CK4) t n of
        Refl -> case elimOpAppProbes CK3 (defOf CK3) (elimK4 t) n of
            Refl -> case elimOpAppProbes CK2 (defOf CK2) (elimK3 (elimK4 t)) n of
                Refl -> case elimOpAppProbes CO (defOf CO) (elimK2 (elimK3 (elimK4 t))) n of
                    Refl -> case elimOpAppProbes CJ (defOf CJ) (elimO (elimK2 (elimK3 (elimK4 t)))) n of
                        Refl -> case elimOpAppProbes CR (defOf CR) (elimJ (elimO (elimK2 (elimK3 (elimK4 t))))) n of
                            Refl -> case elimOpAppProbes CP (defOf CP) (elimR (elimJ (elimO (elimK2 (elimK3 (elimK4 t)))))) n of
                                Refl -> case elimOpAppProbes CZ (defOf CZ) (elimP (elimR (elimJ (elimO (elimK2 (elimK3 (elimK4 t))))))) n of
                                    Refl -> case elimOpAppProbes CU (defOf CU) (elimZ (elimP (elimR (elimJ (elimO (elimK2 (elimK3 (elimK4 t)))))))) n of
                                        Refl -> case elimOpAppProbes CA (defOf CA) (elimU (elimZ (elimP (elimR (elimJ (elimO (elimK2 (elimK3 (elimK4 t))))))))) n of
                                            Refl -> case elimOpAppProbes CC'B (defOf CC'B) (elimA (elimU (elimZ (elimP (elimR (elimJ (elimO (elimK2 (elimK3 (elimK4 t)))))))))) n of
                                                Refl -> case elimOpAppProbes CC' (defOf CC') (elimC'B (elimA (elimU (elimZ (elimP (elimR (elimJ (elimO (elimK2 (elimK3 (elimK4 t))))))))))) n of
                                                    Refl -> case elimOpAppProbes CB' (defOf CB') (elimC' (elimC'B (elimA (elimU (elimZ (elimP (elimR (elimJ (elimO (elimK2 (elimK3 (elimK4 t)))))))))))) n of
                                                        Refl -> elimOpAppProbes CS' (defOf CS') (elimB' (elimC' (elimC'B (elimA (elimU (elimZ (elimP (elimR (elimJ (elimO (elimK2 (elimK3 (elimK4 t))))))))))))) n

-- | 'lowerToSKIY' commutes with 'appProbesC'.
lowerToSKIYAppProbes ::
    foreach (t :: CombTerm) (n :: Nat) ->
    lowerToSKIY (appProbesC t n) :~: appProbesC (lowerToSKIY t) n
lowerToSKIYAppProbes t n =
    case lowerToSKIBCYAppProbes t n of
        Refl -> case elimOpAppProbes CC (defOf CC) (lowerToSKIBCY t) n of
            Refl -> elimOpAppProbes CB (defOf CB) (elimC (lowerToSKIBCY t)) n

-- | 'lowerToSKI' commutes with 'appProbesC'.
lowerToSKIAppProbes ::
    foreach (t :: CombTerm) (n :: Nat) ->
    lowerToSKI (appProbesC t n) :~: appProbesC (lowerToSKI t) n
lowerToSKIAppProbes t n =
    case lowerToSKIYAppProbes t n of
        Refl -> elimOpAppProbes CY (defOf CY) (lowerToSKIY t) n

-- | 'lowerToSK' commutes with 'appProbesC'.
lowerToSKAppProbes ::
    foreach (t :: CombTerm) (n :: Nat) ->
    lowerToSK (appProbesC t n) :~: appProbesC (lowerToSK t) n
lowerToSKAppProbes t n =
    case lowerToSKIAppProbes t n of
        Refl -> elimOpAppProbes CI (defOf CI) (lowerToSKI t) n

-- | Composed Passes 2..15 land strictly inside @{S, K, I, B, C, Y}@.
lowerToSKIBCYBasis :: foreach (t :: CombTerm) -> InBasis BasisSKIBCY (lowerToSKIBCY t)
lowerToSKIBCYBasis t =
    elimOpBasis
        CS'
        (defOf CS')
        t13
        (oesBasis specS')
        ( elimOpBasis
            CB'
            (defOf CB')
            t12
            (oesBasis specB')
            ( elimOpBasis
                CC'
                (defOf CC')
                t11
                (oesBasis specC')
                ( elimOpBasis
                    CC'B
                    (defOf CC'B)
                    t10
                    (oesBasis specC'B)
                    ( elimOpBasis
                        CA
                        (defOf CA)
                        t9
                        (oesBasis specA)
                        ( elimOpBasis
                            CU
                            (defOf CU)
                            t8
                            (oesBasis specU)
                            ( elimOpBasis
                                CZ
                                (defOf CZ)
                                t7
                                (oesBasis specZ)
                                ( elimOpBasis
                                    CP
                                    (defOf CP)
                                    t6
                                    (oesBasis specP)
                                    ( elimOpBasis
                                        CR
                                        (defOf CR)
                                        t5
                                        (oesBasis specR)
                                        ( elimOpBasis
                                            CJ
                                            (defOf CJ)
                                            t4
                                            (oesBasis specJ)
                                            ( elimOpBasis
                                                CO
                                                (defOf CO)
                                                t3
                                                (oesBasis specO)
                                                ( elimOpBasis
                                                    CK2
                                                    (defOf CK2)
                                                    t2
                                                    (oesBasis specK2)
                                                    ( elimOpBasis
                                                        CK3
                                                        (defOf CK3)
                                                        t1
                                                        (oesBasis specK3)
                                                        (elimOpBasis CK4 (defOf CK4) t (oesBasis specK4) (inBasisAllMhs t))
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
        )
  where
    t1 = elimK4 t
    t2 = elimK3 t1
    t3 = elimK2 t2
    t4 = elimO t3
    t5 = elimJ t4
    t6 = elimR t5
    t7 = elimP t6
    t8 = elimZ t7
    t9 = elimU t8
    t10 = elimA t9
    t11 = elimC'B t10
    t12 = elimC' t11
    t13 = elimB' t12

-- | Composed Passes 2..15 preserve deterministic head reduction forward.
lowerToSKIBCYHeadSteps :: CombHeadStepsTo a b -> CombHeadStepsTo (lowerToSKIBCY a) (lowerToSKIBCY b)
lowerToSKIBCYHeadSteps hs =
    elimOpHeadSteps
        CS'
        (defOf CS')
        specS'
        ( elimOpHeadSteps
            CB'
            (defOf CB')
            specB'
            ( elimOpHeadSteps
                CC'
                (defOf CC')
                specC'
                ( elimOpHeadSteps
                    CC'B
                    (defOf CC'B)
                    specC'B
                    ( elimOpHeadSteps
                        CA
                        (defOf CA)
                        specA
                        ( elimOpHeadSteps
                            CU
                            (defOf CU)
                            specU
                            ( elimOpHeadSteps
                                CZ
                                (defOf CZ)
                                specZ
                                ( elimOpHeadSteps
                                    CP
                                    (defOf CP)
                                    specP
                                    ( elimOpHeadSteps
                                        CR
                                        (defOf CR)
                                        specR
                                        ( elimOpHeadSteps
                                            CJ
                                            (defOf CJ)
                                            specJ
                                            ( elimOpHeadSteps
                                                CO
                                                (defOf CO)
                                                specO
                                                ( elimOpHeadSteps
                                                    CK2
                                                    (defOf CK2)
                                                    specK2
                                                    ( elimOpHeadSteps
                                                        CK3
                                                        (defOf CK3)
                                                        specK3
                                                        (elimOpHeadSteps CK4 (defOf CK4) specK4 hs)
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
        )

-- | Composed Passes 2..15 preserve full reduction forward.
lowerToSKIBCYForward :: CombStepsTo a b -> CombStepsTo (lowerToSKIBCY a) (lowerToSKIBCY b)
lowerToSKIBCYForward st =
    elimOpForward
        CS'
        (defOf CS')
        specS'
        ( elimOpForward
            CB'
            (defOf CB')
            specB'
            ( elimOpForward
                CC'
                (defOf CC')
                specC'
                ( elimOpForward
                    CC'B
                    (defOf CC'B)
                    specC'B
                    ( elimOpForward
                        CA
                        (defOf CA)
                        specA
                        ( elimOpForward
                            CU
                            (defOf CU)
                            specU
                            ( elimOpForward
                                CZ
                                (defOf CZ)
                                specZ
                                ( elimOpForward
                                    CP
                                    (defOf CP)
                                    specP
                                    ( elimOpForward
                                        CR
                                        (defOf CR)
                                        specR
                                        ( elimOpForward
                                            CJ
                                            (defOf CJ)
                                            specJ
                                            ( elimOpForward
                                                CO
                                                (defOf CO)
                                                specO
                                                ( elimOpForward
                                                    CK2
                                                    (defOf CK2)
                                                    specK2
                                                    ( elimOpForward
                                                        CK3
                                                        (defOf CK3)
                                                        specK3
                                                        (elimOpForward CK4 (defOf CK4) specK4 st)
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
        )

-- | Composed backward reflection across all 14 passes from @{S, K, I, B, C, Y}@ back to full MicroHs combinators.
lowerToSKIBCYReflect ::
    foreach (t :: CombTerm) ->
    CombHeadStepsTo (lowerToSKIBCY t) (CProbe i) ->
    CombHeadStepsTo t (CProbe i)
lowerToSKIBCYReflect t hs =
    elimOpReflect
        CK4
        (defOf CK4)
        specK4
        t
        ( elimOpReflect
            CK3
            (defOf CK3)
            specK3
            t1
            ( elimOpReflect
                CK2
                (defOf CK2)
                specK2
                t2
                ( elimOpReflect
                    CO
                    (defOf CO)
                    specO
                    t3
                    ( elimOpReflect
                        CJ
                        (defOf CJ)
                        specJ
                        t4
                        ( elimOpReflect
                            CR
                            (defOf CR)
                            specR
                            t5
                            ( elimOpReflect
                                CP
                                (defOf CP)
                                specP
                                t6
                                ( elimOpReflect
                                    CZ
                                    (defOf CZ)
                                    specZ
                                    t7
                                    ( elimOpReflect
                                        CU
                                        (defOf CU)
                                        specU
                                        t8
                                        ( elimOpReflect
                                            CA
                                            (defOf CA)
                                            specA
                                            t9
                                            ( elimOpReflect
                                                CC'B
                                                (defOf CC'B)
                                                specC'B
                                                t10
                                                ( elimOpReflect
                                                    CC'
                                                    (defOf CC')
                                                    specC'
                                                    t11
                                                    ( elimOpReflect
                                                        CB'
                                                        (defOf CB')
                                                        specB'
                                                        t12
                                                        (elimOpReflect CS' (defOf CS') specS' t13 hs)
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
        )
  where
    t1 = elimK4 t
    t2 = elimK3 t1
    t3 = elimK2 t2
    t4 = elimO t3
    t5 = elimJ t4
    t6 = elimR t5
    t7 = elimP t6
    t8 = elimZ t7
    t9 = elimU t8
    t10 = elimA t9
    t11 = elimC'B t10
    t12 = elimC' t11
    t13 = elimB' t12

-- | Full two-way observable adequacy between MicroHs combinators and @{S, K, I, B, C, Y}@.
lowerToSKIBCYAdequacy ::
    foreach (t :: CombTerm) ->
    Iff (CombHeadStepsTo t (CProbe i)) (CombHeadStepsTo (lowerToSKIBCY t) (CProbe i))
lowerToSKIBCYAdequacy t = Iff lowerToSKIBCYHeadSteps (lowerToSKIBCYReflect t)

-- | Composed Passes 2..17 land strictly inside @{S, K, I, Y}@.
lowerToSKIYBasis :: foreach (t :: CombTerm) -> InBasis BasisSKIY (lowerToSKIY t)
lowerToSKIYBasis t =
    elimOpBasis
        CB
        (defOf CB)
        (elimC (lowerToSKIBCY t))
        (oesBasis specB)
        (elimOpBasis CC (defOf CC) (lowerToSKIBCY t) (ofsBasis specC) (lowerToSKIBCYBasis t))

-- | Composed Passes 2..17 preserve full reduction forward into @{S, K, I, Y}@.
lowerToSKIYForward :: CombStepsTo a b -> CombStepsTo (lowerToSKIY a) (lowerToSKIY b)
lowerToSKIYForward st =
    elimOpForward CB (defOf CB) specB (elimOpForwardStar CC (defOf CC) specC (lowerToSKIBCYForward st))

-- | Composed Passes 2..17 preserve probe head reduction into @{S, K, I, Y}@.
lowerToSKIYProbe :: CombHeadStepsTo a (CProbe i) -> CombHeadStepsTo (lowerToSKIY a) (CProbe i)
lowerToSKIYProbe hs =
    elimOpHeadSteps CB (defOf CB) specB (elimOpForwardProbe CC (defOf CC) specC (lowerToSKIBCYHeadSteps hs))

-- | Composed Passes 2..18 land strictly inside @{S, K, I}@.
lowerToSKIBasis :: foreach (t :: CombTerm) -> InBasis BasisSKI (lowerToSKI t)
lowerToSKIBasis t = elimOpBasis CY (defOf CY) (lowerToSKIY t) (ojsBasis specY) (lowerToSKIYBasis t)

-- | Composed Passes 2..18 preserve multi-step reduction as joinability in @{S, K, I}@.
lowerToSKIJoin :: foreach (a :: CombTerm) -> CombStepsTo a b -> CombJoin (lowerToSKI a) (lowerToSKI b)
lowerToSKIJoin a st = elimOpStarJoin CY (defOf CY) specY (lowerToSKIY a) (lowerToSKIYForward st)

-- | Composed Passes 2..18 preserve probe head reduction into @{S, K, I}@.
lowerToSKIProbe :: foreach (a :: CombTerm) -> CombHeadStepsTo a (CProbe i) -> CombHeadStepsTo (lowerToSKI a) (CProbe i)
lowerToSKIProbe a hs = elimOpJoinProbe CY (defOf CY) specY (lowerToSKIY a) (lowerToSKIYProbe hs)

-- | Composed Passes 2..19 land strictly inside pure @{S, K}@.
lowerToSKBasis :: foreach (t :: CombTerm) -> InBasis BasisSK (lowerToSK t)
lowerToSKBasis t = elimOpBasis CI (defOf CI) (lowerToSKI t) (oesBasis specI) (lowerToSKIBasis t)

-- | Composed Passes 2..19 preserve multi-step reduction as joinability in pure @{S, K}@.
lowerToSKJoin :: foreach (a :: CombTerm) -> CombStepsTo a b -> CombJoin (lowerToSK a) (lowerToSK b)
lowerToSKJoin a st = case lowerToSKIJoin a st of
    MkJoin fw bw -> MkJoin (elimOpForward CI (defOf CI) specI fw) (elimOpForward CI (defOf CI) specI bw)

-- | Composed Passes 2..19 preserve probe head reduction into pure @{S, K}@.
lowerToSKProbe :: foreach (a :: CombTerm) -> CombHeadStepsTo a (CProbe i) -> CombHeadStepsTo (lowerToSK a) (CProbe i)
lowerToSKProbe a hs = elimOpHeadSteps CI (defOf CI) specI (lowerToSKIProbe a hs)
