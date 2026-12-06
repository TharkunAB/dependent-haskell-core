{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Chris Barker's Iota calculus syntax ('IotaTerm'), lowering from pure
@{S, K, I}@ and @{S, K}@ combinators ('skiToIota', 'skToIota'), observation
probes ('probeListI', 'appProbesI'), and complete development ('devIota').

Kept in a dedicated plain-ADT module so every translation and complete
development function exports compiled source tables before
"DHCore.Dep.Comb.Iota" and "DHCore.Dep.Comb" use them in types.
-}
module DHCore.Dep.Comb.IotaSyntax (
    IotaTerm (..),
    iotaOp (..),
    skiToIota (..),
    skToIota (..),
    appSpineI (..),
    probeListI (..),
    appProbesI (..),
    devIota (..),
    iotaSIIOf (..),
    iotaOmega,
    wrapIotaHalt (..),
    wrapIotaTotal (..),
    substProbeNat (..),
    substProbeNatSucc (..),
    substProbes2I (..),
    iotaToLam (..),
    devBetaApp (..),
    devBeta (..),
    compileMhs (..),
    compileSKIY (..),
    compileSKI (..),
    compileSK (..),
    compileIota (..),
    compileIotaViaSK (..),
    compileIotaHalt (..),
    compileIotaTotal (..),
) where

import DHCore.Dep.Comb.Lambda (LTerm (..), rtermToLam (..), substL (..))
import DHCore.Dep.Comb.Syntax (
    CombOp (..),
    CombTerm (..),
    compileOpt (..),
    lowerToSK (..),
    lowerToSKI (..),
    lowerToSKIY (..),
 )
import DHCore.Dep.EraseThm.Runtime (RTerm)
import DHCore.Dep.EraseThm.Step (eraseTerm (..))
import DHCore.Dep.Prim (Binary, PrimLit, Signed)
import DHCore.Dep.Sig (Con, Decl, Sig)
import DHCore.Dep.Syntax (Expr, MatchFlag, SlotTag)
import Data.Nat.Dependent (Nat (..))
import GHC.List (List)

{- Note [Barker Iota syntax and one-rule operational semantics]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Following Chris Barker ("Iota and Jot", 2001) and Fokker (1992, FAC 4(6):776-780),
'skiToIota' compiles pure @{S, K, I}@ combinators into binary trees built from
the single combinator leaf 'IIota' (@ι = \f. f S K@):

  * @I := ι ι@
  * @K := ι (ι (ι ι))@
  * @S := ι (ι (ι (ι ι)))@

'IS', 'IK', and 'II' never appear in the compiled output ('PureIota' in
"DHCore.Dep.Comb.Iota"); they arise only transiently when firing the single
rule @ι x -> x S K@.
-}

-- | Barker Iota expression with single primitive 'IIota', transient 'IS'/'IK'/'II', and observation probes.
data IotaTerm
    = IIota
    | IS
    | IK
    | II
    | IProbe Nat
    | IApp IotaTerm IotaTerm
    deriving (Eq, Show)

-- | Barker Iota encoding of atomic @S@, @K@, and @I@ combinators (defaulting others to @ι ι@).
iotaOp :: CombOp -> IotaTerm
iotaOp CI = IApp IIota IIota
iotaOp CK = IApp IIota (IApp IIota (IApp IIota IIota))
iotaOp CS = IApp IIota (IApp IIota (IApp IIota (IApp IIota IIota)))
iotaOp _ = IApp IIota IIota

-- | Lower a @{S, K, I}@ combinator term directly into a pure Barker Iota binary tree.
skiToIota :: CombTerm -> IotaTerm
skiToIota (CComb op) = iotaOp op
skiToIota (CProbe k) = IProbe k
skiToIota (CApp f a) = IApp (skiToIota f) (skiToIota a)
skiToIota (CVar _) = IApp IIota IIota

-- | Lower a @{S, K}@ combinator term into a pure Barker Iota binary tree (identical on @{S, K}@).
skToIota :: CombTerm -> IotaTerm
skToIota t = skiToIota t

-- | Left-associated application of an 'IotaTerm' to a list of arguments.
appSpineI :: IotaTerm -> List IotaTerm -> IotaTerm
appSpineI f [] = f
appSpineI f (a : as) = appSpineI (IApp f a) as

-- | Construct the Iota probe list @[IProbe k, ..., IProbe (k+n-1)]@.
probeListI :: Nat -> Nat -> List IotaTerm
probeListI _ Zero = []
probeListI k (Succ n) = IProbe k : probeListI (Succ k) n

-- | Apply an Iota term to @n@ fresh observation probes @IProbe 0 .. IProbe (n-1)@.
appProbesI :: IotaTerm -> Nat -> IotaTerm
appProbesI t n = appSpineI t (probeListI Zero n)

-- | Takahashi complete development for the 4-rule orthogonal Iota calculus.
devIota :: IotaTerm -> IotaTerm
devIota (IApp IIota x) = IApp (IApp (devIota x) IS) IK
devIota (IApp II x) = devIota x
devIota (IApp (IApp IK x) _) = devIota x
devIota (IApp (IApp (IApp IS x) y) z) = IApp (IApp (devIota x) (devIota z)) (IApp (devIota y) (devIota z))
devIota (IApp f a) = IApp (devIota f) (devIota a)
devIota IIota = IIota
devIota IS = IS
devIota IK = IK
devIota II = II
devIota (IProbe k) = IProbe k

-- | Compile a Dependent Core expression to the full 20-combinator MicroHs basis.
compileMhs :: Sig -> Expr -> CombTerm
compileMhs sig e = compileOpt (rtermToLam sig (eraseTerm e))

-- | Compile a Dependent Core expression to the @{S, K, I, Y}@ basis (Passes 2..17).
compileSKIY :: Sig -> Expr -> CombTerm
compileSKIY sig e = lowerToSKIY (compileMhs sig e)

-- | Compile a Dependent Core expression to pure @{S, K, I}@ (Passes 2..18, matching @DHCoreHost.Iota@).
compileSKI :: Sig -> Expr -> CombTerm
compileSKI sig e = lowerToSKI (compileMhs sig e)

-- | Compile a Dependent Core expression to pure @{S, K}@ (Passes 2..19).
compileSK :: Sig -> Expr -> CombTerm
compileSK sig e = lowerToSK (compileMhs sig e)

-- | Compile a Dependent Core expression to a pure Barker Iota tree via @{S, K, I}@.
compileIota :: Sig -> Expr -> IotaTerm
compileIota sig e = skiToIota (compileSKI sig e)

-- | Compile a Dependent Core expression to a pure Barker Iota tree via pure @{S, K}@.
compileIotaViaSK :: Sig -> Expr -> IotaTerm
compileIotaViaSK sig e = skToIota (compileSK sig e)

-- | Self-application combinator @S I I@ in pure Barker Iota (9 @ι@ leaves).
iotaSIIOf :: CombOp -> IotaTerm
iotaSIIOf op = IApp (IApp (iotaOp op) (iotaOp CI)) (iotaOp CI)

-- | Non-terminating combinator @Ω = (S I I)(S I I)@ in pure Barker Iota (18 @ι@ leaves).
iotaOmega :: IotaTerm
iotaOmega = IApp (iotaSIIOf CS) (iotaSIIOf CS)

-- | Single-@ι@ halt wrapper @(b Ω) ι@: reduces to @ι@ iff @b@ is Scott @True@, diverges on Scott @False@.
wrapIotaHalt :: IotaTerm -> IotaTerm
wrapIotaHalt b = IApp (IApp b (IApp (iotaSIIOf CS) (iotaSIIOf CS))) IIota

-- | Total two-normal-form wrapper @(b K) ι@: reduces to @ι@ iff @b@ is Scott @True@, and to @K@ iff @False@.
wrapIotaTotal :: IotaTerm -> IotaTerm
wrapIotaTotal b = IApp (IApp b (iotaOp CK)) IIota

-- | Compile a Dependent Core expression to a single-@ι@ halt-wrapped Barker Iota tree.
compileIotaHalt :: Sig -> Expr -> IotaTerm
compileIotaHalt sig e = wrapIotaHalt (compileIota sig e)

-- | Compile a Dependent Core expression to a total two-normal-form Barker Iota tree.
compileIotaTotal :: Sig -> Expr -> IotaTerm
compileIotaTotal sig e = wrapIotaTotal (compileIota sig e)

-- | Probe-index helper for 'substProbes2I' at @Succ k@.
substProbeNatSucc :: IotaTerm -> Nat -> IotaTerm
substProbeNatSucc p1 Zero = p1
substProbeNatSucc _ (Succ k) = IProbe (Succ (Succ k))

-- | Probe-index helper for 'substProbes2I'.
substProbeNat :: IotaTerm -> IotaTerm -> Nat -> IotaTerm
substProbeNat p0 _ Zero = p0
substProbeNat _ p1 (Succ k) = substProbeNatSucc p1 k

-- | Substitute @p0@ for @IProbe Zero@ and @p1@ for @IProbe (Succ Zero)@ throughout an 'IotaTerm'.
substProbes2I :: IotaTerm -> IotaTerm -> IotaTerm -> IotaTerm
substProbes2I _ _ IIota = IIota
substProbes2I _ _ IS = IS
substProbes2I _ _ IK = IK
substProbes2I _ _ II = II
substProbes2I p0 p1 (IProbe k) = substProbeNat p0 p1 k
substProbes2I p0 p1 (IApp f a) = IApp (substProbes2I p0 p1 f) (substProbes2I p0 p1 a)

-- | Interpret a Barker Iota term in the untyped lambda calculus for divergence proofs.
iotaToLam :: IotaTerm -> LTerm
iotaToLam IIota =
    LLam
        ( LApp
            ( LApp
                (LVar Zero)
                (LLam (LLam (LLam (LApp (LApp (LVar (Succ (Succ Zero))) (LVar Zero)) (LApp (LVar (Succ Zero)) (LVar Zero))))))
            )
            (LLam (LLam (LVar (Succ Zero))))
        )
iotaToLam IS =
    LLam (LLam (LLam (LApp (LApp (LVar (Succ (Succ Zero))) (LVar Zero)) (LApp (LVar (Succ Zero)) (LVar Zero)))))
iotaToLam IK = LLam (LLam (LVar (Succ Zero)))
iotaToLam II = LLam (LVar Zero)
iotaToLam (IProbe k) = LProbe k
iotaToLam (IApp f a) = LApp (iotaToLam f) (iotaToLam a)

-- | Application helper for 'devBeta' (structurally decreasing on its first argument).
devBetaApp :: LTerm -> LTerm -> LTerm
devBetaApp (LLam b) a = substL Zero (devBeta a) (devBeta b)
devBetaApp (LVar x) a = LApp (LVar x) (devBeta a)
devBetaApp (LApp f1 f2) a = LApp (devBetaApp f1 f2) (devBeta a)
devBetaApp LY a = LApp LY (devBeta a)
devBetaApp (LProbe k) a = LApp (LProbe k) (devBeta a)

-- | Takahashi complete development for full beta reduction on 'LTerm'.
devBeta :: LTerm -> LTerm
devBeta (LVar x) = LVar x
devBeta (LLam b) = LLam (devBeta b)
devBeta (LApp f a) = devBetaApp f a
devBeta LY = LY
devBeta (LProbe k) = LProbe k
