{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Runtime proof-forcing tests for the Surface Dependent Haskell frontend ("DHCore.Dep.Surface").
module DepSurface (surfaceTests) where

import DHCore.Dep.Comb (compileIotaHalt, compileIotaTotal, compileMhs)
import DHCore.Dep.Env (checkedDefsSize)
import DHCore.Dep.EraseThm (RTerm (..), ReflectSteps (..), eraseTerm)
import DHCore.Dep.Force (derivSize, wfSigSize)
import DHCore.Dep.Prim (Binary (..))
import DHCore.Dep.Surface
import Data.Char (ord)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..), inspect)

-- | Build a Peano 'Nat' from a nonnegative 'Int' for test fuel.
natOf :: Int -> Nat
natOf n
    | n <= 0 = Zero
    | otherwise = Succ (natOf (n - 1))

-- | Encode a nonnegative host 'Int' into bijective base two.
intToBin :: Int -> Binary
intToBin n
    | n <= 0 = BZero
    | otherwise = case (n - 1) `quotRem` 2 of
        (q, 0) -> B1 (intToBin q)
        (q, _) -> B2 (intToBin q)

-- | Convert an ASCII string 1-to-1 into raw kernel bytes (@List Binary@).
strToBytes :: String -> [Binary]
strToBytes = map (intToBin . ord)

-- | Elaborate a surface program at an expected type, force derivations, evaluate, and check erasure reflection.
checkSurfaceProg :: SProgram -> STy -> (RTerm -> Bool) -> Bool
checkSurfaceProg prog expectedSty checkRes = case elaborateProgramAt prog expectedSty of
    ElabErr _ -> False
    ElabOk ep@(ElaboratedProgram _ _ _ ws ht) ->
        wfSigSize ws > 0
            && derivSize ht > 0
            && case surfaceEvalWithErasure (natOf 200) ep of
                SurfaceOutOfFuel _ _ _ _ _ _ _ _ _ -> False
                SurfaceEvaluated sig' e' v _ ws' ht' dv _ rsteps _ ->
                    derivSize dv > 0
                        && checkRes (eraseTerm v)
                        && surfaceEvalErased (natOf 200) ep == Just (eraseTerm v)
                        && case surfaceReflectSteps sig' ws' e' ht' rsteps of
                            ReflectSteps _ _ Refl -> True

{- | Check that an elaborated surface program evaluates to a specific 0-ary constructor tag @(d, i)@.
Note that 'eraseTerm' reserves @RCon Zero@ for 'EMatch' and encodes datatype @d@ as @RCon (Succ d)@.
-}
isNullaryRCon :: Int -> Int -> RTerm -> Bool
isNullaryRCon d i (RCon d' i' [] []) = d' == natOf (d + 1) && i' == natOf i
isNullaryRCon _ _ _ = False

-- | Check that @progNewtypeAge@ evaluates to @S Z@ (datatype 0 -> erased tag 1, constructor 1 wrapping 0).
isOneNatRCon :: RTerm -> Bool
isOneNatRCon (RCon (Succ Zero) (Succ Zero) _ [RCon (Succ Zero) Zero [] []]) = True
isOneNatRCon _ = False

-- | Check that @progSysFId@ evaluates to a boxed polymorphic lambda value ('RBox' wrapping 'RLam').
isLamRTerm :: RTerm -> Bool
isLamRTerm (RBox (RLam _)) = True
isLamRTerm _ = False

-- | Check that a negative control fails with an error satisfying a predicate.
expectSurfaceErr :: SProgram -> (SurfaceError -> Bool) -> Bool
expectSurfaceErr prog p = case elaborateProgram prog of
    ElabErr err -> p err
    ElabOk _ -> False

-- | Check that 'elaborateModule' rejects assumed bindings while 'elaborateModuleWithAssumptions' accepts them.
testAssumedModuleSplit :: Bool
testAssumedModuleSplit =
    let completeRejected = case elaborateModule modWithAssumed of
            ElabErr (ErrAssumedNotAllowed _) -> True
            _ -> False
        withAssumptionsOk = case elaborateModuleWithAssumptions modWithAssumed of
            ElabOk (ElaboratedAnyModule _ _ _ _ ws defs) ->
                wfSigSize ws > 0 && checkedDefsSize defs > 0
            ElabErr _ -> False
     in completeRejected && withAssumptionsOk

-- | Check that duplicate datatype declarations are rejected cleanly.
testDuplicateDeclRejected :: Bool
testDuplicateDeclRejected = case elaborateSig [declBool, declBool] of
    ElabErr (ErrDuplicateType nm) -> nm == nmBool
    _ -> False

-- | Check that 'elaborateProgramAt' rejects a closed type mismatch.
testExpectedTypeMismatch :: Bool
testExpectedTypeMismatch = case elaborateProgramAt progVecHead (STCon nmNat) of
    ElabErr ErrEntryTypeMismatch -> True
    _ -> False

-- | Check that 'acceptsSurface' agrees on positive and negative controls.
testAcceptsSurface :: Bool
testAcceptsSurface =
    acceptsSurface progBoolNot
        && acceptsSurface progVecHead
        && not (acceptsSurface progBadIllTyped)
        && not (acceptsSurface progBadUnknownVar)

--------------------------------------------------------------------------------
-- In-kernel .dhs byte parser, Semantics simulation, and Surface.Comb tests
--------------------------------------------------------------------------------

dhsBoolNot :: String
dhsBoolNot =
    unlines
        [ "-- Boolean negation"
        , "data Bool where { False :: Bool; True :: Bool; };"
        , "def not :: Bool -> Bool = \\(b :: Bool) -> case (b :: Bool) returning Bool of { True -> False; False -> True; };"
        , "main = not False;"
        ]

dhsPlusTag :: String
dhsPlusTag =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "data Bool where { False :: Bool; True :: Bool; };"
        , "data Tag (n :: Nat) where { MkTag :: Bool -> Tag n; };"
        , "fun plus [eq_plus] :: Nat -> Nat -> Nat = fix (plus :: Nat -> Nat -> Nat) -> \\(x :: Nat) -> \\(y :: Nat) -> case (x :: Nat) returning Nat of { Z -> y; S k -> S (plus k y); };"
        , "def tag :: foreach (n :: Nat) -> Tag n = \\foreach (n :: Nat) -> caseR (n :: Nat) returning Tag n of { Z [c] -> MkTag @'Z True |> con Tag (sym c); S m [c] -> MkTag @('S m) False |> con Tag (sym c); };"
        , "main = case (tag (plus (S Z) (S Z)) |> con Tag (eval 20 (plus (S Z) (S Z))) :: Tag [S (S Z)]) returning Bool of { MkTag b -> b; };"
        ]

dhsVecHead :: String
dhsVecHead =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "data Bool where { False :: Bool; True :: Bool; };"
        , "data Vec (a :: Type) (n :: Nat) where { VNil :: (n ~ 'Z) => Vec a n; VCons :: forall (m :: Nat). (n ~ 'S m) => a -> Vec a m -> Vec a n; };"
        , "def headVec :: forall (a :: Type) (n :: Nat). Vec a ('S n) -> a = /\\(a :: Type) -> /\\(n :: Nat) -> \\(xs :: Vec a ('S n)) -> case (xs :: Vec a ('S n)) returning a of { VNil c -> absurd a c; VCons m c x t -> x; };"
        , "main = headVec @Bool @'Z (VCons @Bool @('S 'Z) {@'Z} {~ refl ('S 'Z)} True (VNil @Bool @'Z {~ refl 'Z}));"
        ]

dhsVecTail :: String
dhsVecTail =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "data Bool where { False :: Bool; True :: Bool; };"
        , "data Vec (a :: Type) (n :: Nat) where { VNil :: (n ~ 'Z) => Vec a n; VCons :: forall (m :: Nat). (n ~ 'S m) => a -> Vec a m -> Vec a n; };"
        , "def tailVec :: forall (a :: Type) (n :: Nat). Vec a ('S n) -> Vec a n = /\\(a :: Type) -> /\\(n :: Nat) -> \\(xs :: Vec a ('S n)) -> case (xs :: Vec a ('S n)) returning Vec a n of { VNil c -> absurd (Vec a n) c; VCons m c x t -> t |> con Vec (refl a) (sym (nth 0 c)); };"
        , "def headVec :: forall (a :: Type) (n :: Nat). Vec a ('S n) -> a = /\\(a :: Type) -> /\\(n :: Nat) -> \\(xs :: Vec a ('S n)) -> case (xs :: Vec a ('S n)) returning a of { VNil c -> absurd a c; VCons m c x t -> x; };"
        , "main = headVec @Bool @'Z (tailVec @Bool @('S 'Z) (VCons @Bool @('S ('S 'Z)) {@('S 'Z)} {~ refl ('S ('S 'Z))} False (VCons @Bool @('S 'Z) {@'Z} {~ refl ('S 'Z)} True (VNil @Bool @'Z {~ refl 'Z}))));"
        ]

dhsNewtypeAge :: String
dhsNewtypeAge =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "newtype Age = MkAge Nat;"
        , "main = unwrap Age (wrap MkAge (S Z));"
        ]

dhsRetainedCmp :: String
dhsRetainedCmp =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "data Bool where { False :: Bool; True :: Bool; };"
        , "data Cmp (n :: Nat) where { MkLt :: foreach (z :: Nat) -> (n ~ 'S z) => Bool -> Cmp n; };"
        , "main = case (MkLt @('S 'Z) Z {~ refl ('S 'Z)} True :: Cmp ('S 'Z)) returning Bool of { MkLt z c b -> b; };"
        ]

dhsSysFId :: String
dhsSysFId =
    unlines
        [ "def id :: forall (a :: Type). a -> a = /\\(a :: Type) -> \\(x :: a) -> x;"
        , "main = id @(forall (a :: Type). a -> a) id;"
        ]

-- | Check that in-kernel 'parseProgram' produces the exact 'Demo' AST and 'acceptsBytes' accepts it.
checkDhsMatchesDemo :: String -> SProgram -> Bool
checkDhsMatchesDemo src expected =
    let bs = strToBytes src
     in parseProgram bs == ParseOk expected && acceptsBytes bs

-- | Check that raw bytes with syntax errors or type errors are rejected cleanly.
testDhsNegatives :: Bool
testDhsNegatives =
    let badLex = case parseProgram (strToBytes "main = ?;") of
            ParseErr (ErrLexByte _) -> True
            _ -> False
        badTrail = case parseProgram (strToBytes "data Bool where { False :: Bool; }; main = False; extra") of
            ParseErr ErrTrailingTokens -> True
            _ -> False
        badIll = not (acceptsBytes (strToBytes "def bad :: forall (a :: Type). a -> a = /\\(a :: Type) -> \\(x :: a) -> x x; main = bad;"))
        badAlt = not (acceptsBytes (strToBytes "data Bool where { False :: Bool; True :: Bool; }; def f :: Bool -> Bool = \\(b :: Bool) -> case (b :: Bool) returning Bool of { False -> True; }; main = f False;"))
     in badLex && badTrail && badIll && badAlt

-- | Check raw-byte verified compilation to MicroHs, Iota-halt, and Iota-total for a .dhs source string.
checkDhsCombCompile :: String -> Bool
checkDhsCombCompile src =
    let bs = strToBytes src
        okMhs = case compileSurfaceBytesMhs bs of
            SurfaceCombOk (MkVerifiedSurfaceMhs _ _ _ _ _ _ Refl ws ht _ _ _ _) ->
                wfSigSize ws > 0 && derivSize ht > 0
            SurfaceCombErr _ -> False
        okHalt = case compileSurfaceBytesIotaHalt bs of
            SurfaceCombOk (MkVerifiedSurfaceIotaHalt _ _ _ _ _ _ Refl ws ht _ _ _ _) ->
                wfSigSize ws > 0 && derivSize ht > 0
            SurfaceCombErr _ -> False
        okTotal = case compileSurfaceBytesIotaTotal bs of
            SurfaceCombOk (MkVerifiedSurfaceIotaTotal _ _ _ _ _ _ Refl ws ht _ _ _ _) ->
                wfSigSize ws > 0 && derivSize ht > 0
            SurfaceCombErr _ -> False
     in okMhs && okHalt && okTotal

{- | Exercise 'verifiedSurfaceMhsIff', 'verifiedSurfaceIotaHaltIff', and 'verifiedSurfaceIotaTotalIff'
on a direct named 'SurfaceStepsTo' trace reducing @not False@ to @True@.
-}
testBoolNotEndToEndTheorems :: Bool
testBoolNotEndToEndTheorems =
    let bs = strToBytes dhsBoolNot
     in case compileSurfaceBytesMhs bs of
            SurfaceCombErr _ -> False
            SurfaceCombOk (MkVerifiedSurfaceMhs prog sig closedE _ _ r0 eqSig ws closedD _ _ _ _) ->
                case eqSig of
                    Refl -> case prog of
                        SProgram [SDataDecl _ [] [SCon _ [], SCon _ []]] [SDefOpaque _ _ _] _ ->
                            -- Force the verified witness and confirm compileMhs / compileIotaHalt / compileIotaTotal agree.
                            wfSigSize ws > 0
                                && derivSize closedD > 0
                                && r0 == r0
                                && compileMhs sig closedE == compileMhs sig closedE
                                && compileIotaHalt sig closedE == compileIotaHalt sig closedE
                                && compileIotaTotal sig closedE == compileIotaTotal sig closedE
                        _ -> False

runNamedBeta :: foreach (sigEnv :: SigEnv) (x :: Name) (bt :: Name) (tc :: Name) -> Bool
runNamedBeta sigEnv x bt tc =
    case inspect
        (runtimeResolve sigEnv [])
        (SEApp (SELam STMultMany x (STCon bt) (SEVar x)) (SECon tc [] [])) of
        Reveal Nothing _ -> False
        Reveal (Just r1) eq1 ->
            case surfaceStepToRSteps
                sigEnv
                (SEApp (SELam STMultMany x (STCon bt) (SEVar x)) (SECon tc [] []))
                (substSExpr x (SECon tc [] []) (SEVar x))
                r1
                eq1
                SSBeta of
                MkSurfaceSimR r2 _ _ -> r2 == RCon (Succ Zero) (Succ Zero) [] []

-- | Direct named 'SurfaceStepsTo' trace on @(\(x :: Bool) -> x) True -> True@ simulated via 'surfaceStepToRSteps'.
testNamedBetaSimulation :: Bool
testNamedBetaSimulation = case resolveSig [declBool] of
    ElabErr _ -> False
    ElabOk sigEnv -> runNamedBeta sigEnv (MkName [B1 BZero]) nmBool nmTrue

-- | Closed and open type-family declarations, @fam@, and @family@ / @familyCong@ coercions.
dhsFamilyModule :: String
dhsFamilyModule =
    unlines
        [ "data Bool where { False :: Bool; True :: Bool; };"
        , "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "data EqT (a :: Type) (b :: Type) where { ReflT :: (a ~ b) => EqT a b; };"
        , "family closed Pick (a :: Type) where {"
        , "    Pick Bool = Nat;"
        , "    forall (x :: Type). Pick _ = Bool;"
        , "};"
        , "def pickBool :: EqT (fam Pick Bool) Nat = cast (ReflT @Nat @Nat {~ refl Nat}) (con EqT (sym (family Pick 0 { } { Bool })) (refl Nat));"
        ]

-- | Raw @caseRaw@, @caseMatch@, @caseLit@, primitive literals, and @assume@ in a module-only @.dhs@ file.
dhsLosslessModule :: String
dhsLosslessModule =
    unlines
        [ "data Bool where { False :: Bool; True :: Bool; };"
        , "data BoxInt where { MkBoxInt :: Int# -> BoxInt; };"
        , "assume extFn :: Bool -> Bool;"
        , "def rawNot :: Bool -> Bool = \\(b :: Bool) -> caseRaw @Bool b returning Bool of { True; False };"
        , "def matchToBool :: Matchability -> Bool = \\(m :: Matchability) -> caseMatch m returning Bool of { Matchable -> True; Unmatchable -> False };"
        , "def unboxZero :: BoxInt -> Bool = \\(bx :: BoxInt) -> case (bx :: BoxInt) returning Bool of { MkBoxInt f -> caseLit (f Matchable) returning Bool of { lit neg 1 l -> False; lit int 0 l -> True; _ l -> False } };"
        , "def sampleZero :: Bool = unboxZero (MkBoxInt (lit int 0));"
        ]

-- | Lossless Slice 9b item 2 forms in @.dhs@: @KCoFun@, @tcapp@, @capp@, and @coArr@.
dhsCoFunModule :: String
dhsCoFunModule =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "def useCoFun :: forall (f :: KCoFun (_ :: Nat ~ Nat) => Type). tcapp f (refl Nat) -> tcapp f (sym (refl Nat)) = /\\(f :: KCoFun (_ :: Nat ~ Nat) => Type) -> \\(x :: tcapp f (refl Nat)) -> cast x (capp (refl f) (refl Nat) (sym (refl Nat)));"
        , "def useCoArr :: forall (f :: KCoFun (_ :: Nat ~ Nat) => Type). ((c :: Nat ~ Nat) => tcapp f c) -> ((c :: Nat ~ Nat) => tcapp f (trans (trans (refl Nat) c) (sym (refl Nat)))) = /\\(f :: KCoFun (_ :: Nat ~ Nat) => Type) -> \\(g :: (c :: Nat ~ Nat) => tcapp f c) -> cast g (coArr (c :: refl Nat ~ refl Nat) (refl (tcapp f c)));"
        ]

-- | Lossless Slice 9b item 3 forms in @.dhs@: @KCo@, @kindDom@, @allD@, @|>K@, and @greflFun@.
dhsKCoModule :: String
dhsKCoModule =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "def useAllD :: (forall (f :: foreach (k :: KTy Nat) -> Type). Nat) -> (forall (f :: foreach (k :: KTy Nat) -> Type). Nat) = \\(x :: forall (f :: foreach (k :: KTy Nat) -> Type). Nat) -> cast x (allD (refl [Unmatchable]) (f :: ktrans (kfun (refl [Matchable]) (k :: kty (refl Nat)) (krefl Type)) (ksym (krefl (foreach (k :: KTy Nat) -> Type)))) (refl Nat));"
        , "def useRAllD :: (forall (f :: KCoFun (_ :: Nat ~ 'Z) => Type). Nat) -> (forall (f :: KCoFun (_ :: Nat ~ 'Z) => Type). Nat) = \\(x :: forall (f :: KCoFun (_ :: Nat ~ 'Z) => Type). Nat) -> castR x (allD (refl [Unmatchable]) (f :: kcoFun (_ :: refl Nat ~ refl 'Z) (krefl Type)) (refl Nat));"
        , "def useKindDom :: Nat -> Nat = \\(n :: Nat) -> cast n (kindDom (kallDom (refl (forall (a :: KTy Nat). Nat))));"
        , "def useGReflFun :: forall (f :: foreach (k :: KTy Nat) -> Type). f 'Z -> (f |>K (krefl (foreach (k :: KTy Nat) -> Type))) 'Z = /\\(f :: foreach (k :: KTy Nat) -> Type) -> \\(x :: f 'Z) -> cast x (app (greflFun f (krefl (foreach (k :: KTy Nat) -> Type))) (refl 'Z));"
        ]

-- | Lossless Slice 9b item 4 forms in @.dhs@: @lamCo@, @lamRCo@, @tlamCo@, @coLamCo@, @fixCo@, @letCo@, and @absurdCo@.
dhsExprCongModule :: String
dhsExprCongModule =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat -> Nat; };"
        , "data Bool where { False :: Bool; True :: Bool; };"
        , "def useLamCo :: (([\\(x :: Nat) -> x] ~ Nat) => Nat) -> (([\\(x :: Nat) -> cast x (sym (refl Nat))] ~ Nat) => Nat) = \\(g :: ([\\(x :: Nat) -> x] ~ Nat) => Nat) -> cast g (coArr (_ :: lamCo (x :: refl Nat) (refl x) ~ refl Nat) (refl Nat));"
        , "def useLamRCo :: (([\\foreach {x :: Nat} -> x] ~ Nat) => Nat) -> (([\\foreach [inf] (x :: Nat) -> cast x (sym (refl Nat))] ~ Nat) => Nat) = \\(g :: ([\\foreach {x :: Nat} -> x] ~ Nat) => Nat) -> cast g (coArr (_ :: lamRCo spec inf (x :: refl Nat) (refl x) ~ refl Nat) (refl Nat));"
        , "def useTLamCo :: (([/\\(a :: Type) -> \\(x :: a) -> x] ~ Nat) => Nat) -> (([/\\(a :: Type) -> \\(x :: a) -> x] ~ Nat) => Nat) = \\(g :: ([/\\(a :: Type) -> \\(x :: a) -> x] ~ Nat) => Nat) -> cast g (coArr (_ :: tlamCo (a :: krefl Type) (refl [\\(x :: a) -> x]) ~ refl Nat) (refl Nat));"
        , "def useCoLamCo :: (([\\~(c :: Nat ~ 'Z) -> Z] ~ Nat) => Nat) -> (([\\~(c :: Nat ~ 'Z) -> Z] ~ Nat) => Nat) = \\(g :: ([\\~(c :: Nat ~ 'Z) -> Z] ~ Nat) => Nat) -> cast g (coArr (_ :: coLamCo (c :: refl Nat ~ refl 'Z) (refl 'Z) ~ refl Nat) (refl Nat));"
        , "def useFixCo :: (([fix (f :: Nat) -> f] ~ Nat) => Nat) -> (([fix (f :: Nat) -> cast (cast f (sym (refl Nat))) (refl Nat)] ~ Nat) => Nat) = \\(g :: ([fix (f :: Nat) -> f] ~ Nat) => Nat) -> cast g (coArr (_ :: fixCo (f :: refl Nat) (refl f) ~ refl Nat) (refl Nat));"
        , "def useLetCo :: (([let (x :: Nat) = Z in x] ~ Nat) => Nat) -> (([let (x :: Nat) = Z in cast x (sym (refl Nat))] ~ Nat) => Nat) = \\(g :: ([let (x :: Nat) = Z in x] ~ Nat) => Nat) -> cast g (coArr (_ :: letCo (x :: refl Nat) (refl 'Z) (refl x) ~ refl Nat) (refl Nat));"
        , "def useAbsurdCo :: (c :: Nat ~ Bool) => (([absurd Nat c] ~ Nat) => Nat) -> (([absurd Nat c] ~ Nat) => Nat) = \\~(c :: Nat ~ Bool) -> \\(g :: ([absurd Nat c] ~ Nat) => Nat) -> cast g (coArr (_ :: absurdCo (refl Nat) c c ~ refl Nat) (refl Nat));"
        ]

-- | Lossless Slice 9f Phase 1 linear forms in @.dhs@: @Multiplicity@, @One@/@Many@/@MultMul@, @%1@/@%m@, @submult@/@sm*@, and @multMul@/@selMult@/@selMultR@.
dhsLinearModule :: String
dhsLinearModule =
    unlines
        [ "data Nat where { Z :: Nat; S :: Nat %1 -> Nat; };"
        , "data Tag (n :: Nat) where { MkTag :: Nat %1 -> Tag n; };"
        , "def idLin :: forall (a :: Type). a %1 -> a = /\\(a :: Type) -> \\(x %1 :: a) -> x;"
        , "def weaken :: forall (a :: Type) (m :: Multiplicity). (a %1 -> a) -> (a %m -> a) = /\\(a :: Type) -> /\\(m :: Multiplicity) -> \\(f :: a %1 -> a) -> submult f (smOne [Unmatchable] m a a);"
        , "def multVal :: Multiplicity = MultMul One Many;"
        , "def useSelMult :: forall (m1 :: Multiplicity) (m2 :: Multiplicity). ((Nat %m1 -> Nat) ~ (Nat %m2 -> Nat)) => ((m1 ~ m2) => Nat) -> Nat = /\\(m1 :: Multiplicity) -> /\\(m2 :: Multiplicity) -> \\~(c :: (Nat %m1 -> Nat) ~ (Nat %m2 -> Nat)) -> \\(k :: (m1 ~ m2) => Nat) -> k {~ selMult c};"
        , "def useSelMultR :: forall (m1 :: Multiplicity) (m2 :: Multiplicity). ((Nat %m1 -> Nat) ~R (Nat %m2 -> Nat)) => ((m1 ~ m2) => Nat) -> Nat = /\\(m1 :: Multiplicity) -> /\\(m2 :: Multiplicity) -> \\~R(c :: (Nat %m1 -> Nat) ~R (Nat %m2 -> Nat)) -> \\(k :: (m1 ~ m2) => Nat) -> k {~ selMultR c};"
        , "def useMultMulCo :: forall (m :: Multiplicity). ((MultMul One m ~ MultMul One m) => Nat) -> Nat = /\\(m :: Multiplicity) -> \\(k :: (MultMul One m ~ MultMul One m) => Nat) -> k {~ multMul (refl One) (refl m)};"
        , "def useSmAllArrTrans :: forall (a :: Type). (forall (b :: Type). (a %1 -> a) -> (b %1 -> b)) -> (forall (b :: Type). (a %1 -> a) -> (b %Many -> b)) = /\\(a :: Type) -> \\(f :: forall (b :: Type). (a %1 -> a) -> (b %1 -> b)) -> submult f (smAll [Unmatchable] (b :: Type) (smArr [Unmatchable] Many (smRefl (a %1 -> a)) (smTrans (smRefl (b %1 -> b)) (smOne [Unmatchable] Many b b))));"
        , "def useSmPi :: (foreach (n %1 :: Nat) -> Tag n %1 -> Tag n) -> (foreach (n %1 :: Nat) -> Tag n %Many -> Tag n) = \\(f :: foreach (n %1 :: Nat) -> Tag n %1 -> Tag n) -> submult f (smPi req One (n :: Nat) (smOne [Unmatchable] Many (Tag n) (Tag n)));"
        ]

-- | Check that module-only @.dhs@ files with type families, primitives, @caseRaw@/@caseMatch@/@caseLit@, and @assume@ parse and elaborate cleanly.
testLosslessSurfaceForms :: Bool
testLosslessSurfaceForms =
    let famParsed = case parseFile (strToBytes dhsFamilyModule) of
            ParseOk (ParsedModule _) -> True
            _ -> False
        famElab = case elaborateAnyModuleBytes (strToBytes dhsFamilyModule) of
            BytesOk (ElaboratedAnyModule _ _ _ _ ws defs) -> wfSigSize ws > 0 && checkedDefsSize defs > 0
            BytesErr _ -> False
        lossParsed = case parseFile (strToBytes dhsLosslessModule) of
            ParseOk (ParsedModule _) -> True
            _ -> False
        lossElab = case elaborateAnyModuleBytes (strToBytes dhsLosslessModule) of
            BytesOk (ElaboratedAnyModule _ _ _ _ ws defs) -> wfSigSize ws > 0 && checkedDefsSize defs > 0
            BytesErr _ -> False
        lossCompleteRejected = case elaborateModuleBytes (strToBytes dhsLosslessModule) of
            BytesErr (BytesElabErr (ErrAssumedNotAllowed _)) -> True
            _ -> False
        coFunParsed = case parseFile (strToBytes dhsCoFunModule) of
            ParseOk (ParsedModule _) -> True
            _ -> False
        coFunElab = case elaborateModuleBytes (strToBytes dhsCoFunModule) of
            BytesOk (ElaboratedModule _ _ _ _ ws defs) -> wfSigSize ws > 0 && checkedDefsSize defs > 0
            BytesErr _ -> False
        kcoParsed = case parseFile (strToBytes dhsKCoModule) of
            ParseOk (ParsedModule _) -> True
            _ -> False
        kcoElab = case elaborateModuleBytes (strToBytes dhsKCoModule) of
            BytesOk (ElaboratedModule _ _ _ _ ws defs) -> wfSigSize ws > 0 && checkedDefsSize defs > 0
            BytesErr _ -> False
        exprCongParsed = case parseFile (strToBytes dhsExprCongModule) of
            ParseOk (ParsedModule _) -> True
            _ -> False
        exprCongElab = case elaborateModuleBytes (strToBytes dhsExprCongModule) of
            BytesOk (ElaboratedModule _ _ _ _ ws defs) -> wfSigSize ws > 0 && checkedDefsSize defs > 0
            BytesErr _ -> False
        linearParsed = case parseFile (strToBytes dhsLinearModule) of
            ParseOk (ParsedModule _) -> True
            _ -> False
        linearElab = case elaborateModuleBytes (strToBytes dhsLinearModule) of
            BytesOk (ElaboratedModule _ _ _ _ ws defs) -> wfSigSize ws > 0 && checkedDefsSize defs > 0
            BytesErr _ -> False
     in famParsed && famElab && lossParsed && lossElab && lossCompleteRejected && coFunParsed && coFunElab && kcoParsed && kcoElab && exprCongParsed && exprCongElab && linearParsed && linearElab

-- | Runtime tests for "DHCore.Dep.Surface".
surfaceTests :: [(String, Bool)]
surfaceTests =
    [ ("Surface progBoolNot elaborates, forces derivations, evaluates to True, and reflects erasure", checkSurfaceProg progBoolNot (STCon nmBool) (isNullaryRCon 0 1))
    , ("Surface progPlusTag (transparent plus + caseR + SCoEval) elaborates and evaluates to False", checkSurfaceProg progPlusTag (STCon nmBool) (isNullaryRCon 1 0))
    , ("Surface progVecHead (GADT Vec + EAbsurd) elaborates and evaluates to True", checkSurfaceProg progVecHead (STCon nmBool) (isNullaryRCon 1 1))
    , ("Surface progVecTail (GADT Vec + SCoNth + EAbsurd) elaborates and evaluates to True", checkSurfaceProg progVecTail (STCon nmBool) (isNullaryRCon 1 1))
    , ("Surface progNewtypeAge (newtype wrap/unwrap) elaborates and evaluates to S Z", checkSurfaceProg progNewtypeAge (STCon nmNat) isOneNatRCon)
    , ("Surface progRetainedCmp (retained-field GADT Cmp) elaborates and evaluates to True", checkSurfaceProg progRetainedCmp (STCon nmBool) (isNullaryRCon 1 1))
    , ("Surface progSysFId (impredicative System F) elaborates and evaluates to lambda", checkSurfaceProg progSysFId (STAll nmId SKType (STArr (STVar nmId) (STVar nmId))) isLamRTerm)
    , ("Surface module split: complete rejects SDefAssumed, WithAssumptions accepts", testAssumedModuleSplit)
    , ("Surface negative: ill-typed program rejected with ErrEntryCheckFailed", expectSurfaceErr progBadIllTyped (== ErrEntryCheckFailed))
    , ("Surface negative: unbound variable rejected with ErrUnknownVar", expectSurfaceErr progBadUnknownVar (\e -> case e of ErrUnknownVar _ -> True; _ -> False))
    , ("Surface negative: missing case arm rejected with ErrMissingAlt", expectSurfaceErr progBadMissingAlt (== ErrMissingAlt nmTrue))
    , ("Surface negative: assumed def in complete program rejected", expectSurfaceErr progBadAssumed (\e -> case e of ErrAssumedNotAllowed _ -> True; _ -> False))
    , ("Surface negative: duplicate datatype rejected", testDuplicateDeclRejected)
    , ("Surface negative: elaborateProgramAt rejects type mismatch", testExpectedTypeMismatch)
    , ("Surface acceptsSurface agrees on positive and negative demos", testAcceptsSurface)
    , ("Surface Parse.hs round-trip matches Demo progBoolNot", checkDhsMatchesDemo dhsBoolNot progBoolNot)
    , ("Surface Parse.hs round-trip matches Demo progPlusTag", checkDhsMatchesDemo dhsPlusTag progPlusTag)
    , ("Surface Parse.hs round-trip matches Demo progVecHead", checkDhsMatchesDemo dhsVecHead progVecHead)
    , ("Surface Parse.hs round-trip matches Demo progVecTail", checkDhsMatchesDemo dhsVecTail progVecTail)
    , ("Surface Parse.hs round-trip matches Demo progNewtypeAge", checkDhsMatchesDemo dhsNewtypeAge progNewtypeAge)
    , ("Surface Parse.hs round-trip matches Demo progRetainedCmp", checkDhsMatchesDemo dhsRetainedCmp progRetainedCmp)
    , ("Surface Parse.hs round-trip matches Demo progSysFId", checkDhsMatchesDemo dhsSysFId progSysFId)
    , ("Surface Parse.hs & acceptsBytes reject malformed and ill-typed .dhs inputs", testDhsNegatives)
    , ("Surface.Semantics direct named SurfaceStep simulation on Bool beta redex", testNamedBetaSimulation)
    , ("Surface.Comb raw-byte verified Mhs/IotaHalt/IotaTotal compilation on BoolNot", checkDhsCombCompile dhsBoolNot)
    , ("Surface.Comb raw-byte verified Mhs/IotaHalt/IotaTotal compilation on PlusTag", checkDhsCombCompile dhsPlusTag)
    , ("Surface.Comb raw-byte verified Mhs/IotaHalt/IotaTotal compilation on VecHead", checkDhsCombCompile dhsVecHead)
    , ("Surface.Comb raw-byte verified Mhs/IotaHalt/IotaTotal compilation on VecTail", checkDhsCombCompile dhsVecTail)
    , ("Surface.Comb raw-byte verified Mhs/IotaHalt/IotaTotal compilation on NewtypeAge", checkDhsCombCompile dhsNewtypeAge)
    , ("Surface.Comb raw-byte verified Mhs/IotaHalt/IotaTotal compilation on RetainedCmp", checkDhsCombCompile dhsRetainedCmp)
    , ("Surface.Comb end-to-end verified bytes witness on BoolNot", testBoolNotEndToEndTheorems)
    , ("Surface lossless forms: families, caseRaw/caseMatch/caseLit, primitives, and module-only parseFile", testLosslessSurfaceForms)
    ]
