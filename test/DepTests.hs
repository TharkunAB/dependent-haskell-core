{- | Runtime tests for the second kernel. The examples follow the @-O0@ Core
of the fork for a datatype with an index parameter (@Tag n@), a retained
argument, retained matches with refinement coercions, casts, and dependent
applications to variables, to constructor trees and to computed
expressions (@tag (double n)@, slice 1b).
-}
module DepTests (depTests) where

import DHCore.Dep.Check (Checked (..), RCoChecked (..), check, checkClosed, checkKind, checkRCoClosed, checkRolesOf, wfSig)
import DHCore.Dep.Complete (completeR)
import DHCore.Dep.Context (NoCoer (..))
import DHCore.Dep.EraseThm (ReflectSteps (..), eraseSteps, eraseTerm, evalRTerm, reflectSteps)
import DHCore.Dep.Family.Equation (FamilyRule (..))
import DHCore.Dep.Family.Pattern (FamilyMode (..), FamilyPat (..))
import DHCore.Dep.Force (derivSize, kindSize, rcoSize, rolesOkSize, wfSigSize)
import DHCore.Dep.Preserve.Package (PackageView (..), transportScoped)
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles (..), inferLeastRoles)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Con (..), Decl (..), Eqn (..), Is (..), Role (..), RoleTable, Sig, Slot (..))
import DHCoreHost.Prim (charLit, doubleBits, floatBits, intLit, wordLit)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..))
import Data.Type.Equality ((:~:) (Refl))
import DepAppendixC (appendixCTests)
import DepCallByNeed (callByNeedTests)
import DepComb (combTests)
import DepCombMorphism (combMorphismTests)
import DepDeclarationEndpoints (declarationEndpointTests)
import DepDeclarationPositions (positionFormationChecks)
import DepElevated (elevatedTests)
import DepEndpointKinds (endpointTests)
import DepEnv (envTests)
import DepFacades ()
import DepFirstDemand (firstDemandTests)
import DepFixedUnitResult (fixedUnitResultTests)
import DepFunFlag (funFlagTests)
import DepHilbert (hilbertTests)
import DepIndexedOperations (indexedOperations)
import DepKripke (kripkeTests)
import DepLexicalFocus (lexicalFocusTests)
import DepLinear (linearTests)
import DepLinearTier (linearTierTests)
import DepLogical (logicalTests)
import DepMixedTier (mixedTierTests)
import DepModeOkFix ()
import DepNewPackage (newPackageTest)
import DepPrivate (privateTests)
import DepRealizability (realizabilityTests)
import DepRepBinderTests (repBinderTests)
import DepScope (scopeTests)
import DepScopedSelector (selectorTests)
import DepSized (sizedTests)
import DepSliceRel (sliceRelTests)
import DepSmallTheorems (smallTheoremTests)
import DepSoloResult (soloResultTests)
import DepStrictFields (strictFieldTests)
import DepSuperopt (superoptTests)
import DepSurface (surfaceTests)
import DepSystemDE (systemDETests)
import DepSystemTCompile (systemTCompileTests)
import DepUnitConsumer (unitConsumerTests)
import DepWkCommute (wkCommuteTests)

-- | The natural numbers @0@ through @11@, for indices and positions.
n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11 :: Nat
n0 = Zero
n1 = Succ n0
n2 = Succ n1
n3 = Succ n2
n4 = Succ n3
n5 = Succ n4
n6 = Succ n5
n7 = Succ n6
n8 = Succ n7
n9 = Succ n8
n10 = Succ n9
n11 = Succ n10

{- | The signature: @data Nat = Z | S Nat@ (0), @data Bool = True | False@
(1), @data Tag (n :: Nat) = MkTag Bool@ (2), the GADT (3)
@data Vec (a :: Type) (n :: Nat) where VNil :: Vec a Z; VCons :: a -> Vec a m -> Vec a (S m)@,
(4) @data Box (n :: Nat) where MkBox :: Nat -> (n ~ S m) => Bool -> Box n@,
whose equation sits after its first field, (5) @data Ix where
MkIx :: Nat -> forall (m :: Nat). Tag m -> Ix@, whose existential binder
sits after its first field, (6) @data Cmp (n :: Nat) where
MkLt :: foreach (z :: Nat) -> (n ~ S z) => Bool -> Cmp n@, whose equation
mentions the retained field before it, (7) @newtype Age = MkAge Nat@,
(8) @newtype Endo a = MkEndo (a -> a)@,
(9) @newtype TagW (n :: Nat) = MkTagW (Tag n)@,
(10) @newtype Rec = MkRec (Rec -> Bool)@, and
(11) @data AgeBox = MkAgeBox Age@.
All declaration telescopes use standard de Bruijn order (most recent binder at index 0):
in @MkLt@, @z@ is @TVar 0@ and @n@ is @TVar 1@; in @VCons@, after the equality slot, the coercion is @CoVar 0@, @m@ is @TVar 1@, @n@ is @TVar 2@, and @a@ is @TVar 3@.
-}
sigTag :: Sig
sigTag =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
    , MkDecl [] [MkCon [], MkCon []]
    , MkDecl [natK] [MkCon [SField TMultMany (TCon n1)]]
    , MkDecl
        [KType, natK]
        [ MkCon [SEq (MkEqn (TVar n0) proZ)]
        , MkCon [SEx natK, SEq (MkEqn (TVar n1) (proS (TVar n0))), SField TMultMany (TVar n3), SField TMultMany (vecTy (TVar n4) (TVar n2))]
        ]
    , MkDecl [natK] [MkCon [SEx natK, SField TMultMany (TCon n0), SEq (MkEqn (TVar n2) (proS (TVar n1))), SField TMultMany (TCon n1)]]
    , MkDecl [] [MkCon [SField TMultMany (TCon n0), SEx natK, SField TMultMany (tagTy (TVar n0))]]
    , MkDecl [natK] [MkCon [SField TMultMany (TCon n0), SEq (MkEqn (TVar n1) (proS (TVar n0))), SField TMultMany (TCon n1)]]
    , MkNewDecl [] natTy
    , MkNewDecl [KType] (TArr ModeP unmatchableTy TMultMany (TVar n0) (TVar n0))
    , MkNewDecl [natK] (tagTy (TVar n0))
    , MkNewDecl [] (TArr ModeP unmatchableTy TMultMany (TCon n10) boolTy)
    , MkDecl [] [MkCon [SField TMultMany (TCon n7)]]
    ]

natK :: Kind
natK = KTy natTy

natTy, boolTy, ageTy, recTy, ageBoxTy :: Ty
natTy = TCon n0
boolTy = TCon n1
ageTy = TCon n7
recTy = TCon n10
ageBoxTy = TCon n11

-- | @Endo a@.
endoTy :: Ty -> Ty
endoTy a = tConApp n8 [a]

-- | @TagW i@.
tagWTy :: Ty -> Ty
tagWTy i = tConApp n9 [i]

-- | @Tag i@.
tagTy :: Ty -> Ty
tagTy i = tConApp n2 [i]

-- | The promoted constructors @'Z@ and @'S i@.
proZ :: Ty
proZ = TPro n0 n0 [] []

proS :: Ty -> Ty
proS i = TPro n0 n1 [] [i]

zeroE, trueE, falseE :: Expr
zeroE = ECon n0 n0 [] [] [] [] []
trueE = ECon n1 n0 [] [] [] [] []
falseE = ECon n1 n1 [] [] [] [] []

succE :: Expr -> Expr
succE n = ECon n0 n1 [] [TagTm] [] [] [n]

-- | @MkTag \@i b@.
mkTag :: Ty -> Expr -> Expr
mkTag i b = ECon n2 n0 [i] [TagTm] [] [] [b]

{- | @tag :: foreach (n :: Nat) -> Tag n@, with @tag Z = MkTag True@ and
@tag (S _) = MkTag False@. Each alternative binds the coercion
@n ~ C fields@ and casts the result with it, as in the Core of the fork.
-}
tagE :: Expr
tagE = ELamR ModeP Required TMultMany natTy (ECaseR TMultMany (TVar n0) (EVar n0) (CoRefl (TVar n0)) (tagTy (TVar n0)) [altZ, altS])
  where
    altZ =
        ECoLam
            (TVar n0)
            proZ
            (ECast (mkTag proZ trueE) (CoCon n2 [CoSym (CoVar n0)]))
    altS =
        ELamR
            ModeP
            Required
            TMultMany
            natTy
            ( ECoLam
                (TVar n1)
                (proS (TVar n0))
                (ECast (mkTag (proS (TVar n1)) falseE) (CoCon n2 [CoSym (CoVar n0)]))
            )

-- | @tagSucc :: foreach (n :: Nat) -> Tag (S n)@, @tagSucc n = tag (S n)@.
tagSuccE :: Expr
tagSuccE = ELamR ModeP Required TMultMany natTy (EApp tagE (succE (EVar n0)))

{- | @keep :: foreach (n :: Nat) -> Tag n -> Tag n@, a retained match
whose alternatives return the argument at the refined type.
-}
keepE :: Expr
keepE = ELamR ModeP Required TMultMany natTy (ELam ModeP TMultMany (tagTy (TVar n0)) (ECaseR TMultMany (TVar n1) (EVar n1) (CoRefl (TVar n1)) (tagTy (TVar n1)) [kZ, kS]))
  where
    kZ = ECoLam (TVar n1) proZ (EVar n1)
    kS = ELamR ModeP Required TMultMany natTy (ECoLam (TVar n2) (proS (TVar n0)) (EVar n2))

-- | @twice :: foreach (n :: Nat) -> Tag n@, @twice n = keep n (tag n)@.
twiceE :: Expr
twiceE = ELamR ModeP Required TMultMany natTy (EApp (EApp keepE (EVar n0)) (EApp tagE (EVar n0)))

{- | @double :: Nat -> Nat@, @double Z = Z@ and @double (S m) = S (S (double m))@.
In the alternative, variable 0 is @m@, 1 is the argument and 2 is @double@.
-}
doubleE :: Expr
doubleE =
    EFix
        (TArr ModeP unmatchableTy TMultMany natTy natTy)
        (ELam ModeP TMultMany natTy (ECase TMultMany (EVar n0) natTy [zeroE, ELam ModeP TMultMany natTy (succE (succE (EApp (EVar n2) (EVar n0))))]))

{- | @tagDouble :: foreach (n :: Nat) -> Tag (double n)@, @tagDouble n = tag
(double n)@: the type of the application substitutes the expression @double
n@ (slice 1b).
-}
tagDoubleE :: Expr
tagDoubleE = ELamR ModeP Required TMultMany natTy (EApp tagE (EApp doubleE (EVar n0)))

-- | @id :: Nat -> Nat@.
idE :: Expr
idE = ELam ModeP TMultMany natTy (EVar n0)

-- | @Nat -> Nat@.
funTy :: Ty
funTy = TArr ModeP unmatchableTy TMultMany natTy natTy

{- | @useF :: foreach (f :: Nat -> Nat) -> Tag (f Z)@, @useF f = tag (f Z)@.
The binder has a function type. The call @f Z@ is the index.
-}
useFE :: Expr
useFE = ELamR ModeP Required TMultMany funTy (EApp tagE (EApp (EVar n0) zeroE))

-- | The field of a @Tag@: @case t of MkTag b -> b@.
fieldE :: Expr -> Expr
fieldE t = ECase TMultMany t boolTy [ELam ModeP TMultMany boolTy (EVar n0)]

-- | @Vec a n@.
vecTy :: Ty -> Ty -> Ty
vecTy a n = tConApp n3 [a, n]

-- | @VNil \@a@: the equation @Z ~ Z@ holds by reflexivity.
vnilE :: Ty -> Expr
vnilE a = ECon n3 n0 [a, proZ] [TagCo] [] [RANom (CoRefl proZ)] []

-- | @VCons \@a \@(S m) \@m x xs@: the equation @S m ~ S m@ holds by reflexivity.
vconsE :: Ty -> Ty -> Expr -> Expr -> Expr
vconsE a m x xs = ECon n3 n1 [a, proS m] [TagTyK, TagCo, TagTm, TagTm] [m] [RANom (CoRefl (proS m))] [x, xs]

-- | @Box n@.
boxTy :: Ty -> Ty
boxTy n = tConApp n4 [n]

-- | @MkBox \@(S Z) \@Z (S Z) True@: its equation sits after its first field.
boxE :: Expr
boxE = ECon n4 n0 [proS proZ] [TagTyK, TagTm, TagCo, TagTm] [proZ] [RANom (CoRefl (proS proZ))] [succE zeroE, trueE]

-- | @MkIx (S Z) \@Z (MkTag True)@: its existential binder sits after its first field.
mkIxE :: Expr
mkIxE = ECon n5 n0 [] [TagTm, TagTyK, TagTm] [proZ] [] [succE zeroE, mkTag proZ trueE]

-- | @Cmp n@.
cmpTy :: Ty -> Ty
cmpTy n = tConApp n6 [n]

{- | @MkLt \@(S Z) Z True@: the equation @S Z ~ S Z@ mentions the retained
field @Z@ before it, by its form.
-}
ltE :: Expr
ltE = ECon n6 n0 [proS proZ] [TagTm, TagCo, TagTm] [] [RANom (CoRefl (proS proZ))] [zeroE, trueE]

{- | The boolean of a @Cmp@: the alternative binds the retained field, then
the equation over its successor.
-}
unLtE :: Expr -> Expr
unLtE e = ECase TMultMany e boolTy [ELamR ModeP Required TMultMany natTy (ECoLam (proS proZ) (proS (TVar n0)) (ELam ModeP TMultMany boolTy (EVar n0)))]

{- | Is the first field of an @Ix@ a successor? The alternative binds a
type after a field, and the match on the field forces the push into it.
-}
unIxE :: Expr -> Expr
unIxE e = ECase TMultMany e boolTy [ELam ModeP TMultMany natTy (ETLam ModeP natK (ELam ModeP TMultMany (tagTy (TVar n0)) (ECase TMultMany (EVar n2) boolTy [falseE, ELam ModeP TMultMany natTy trueE])))]

-- | The second field of a @Box@: the boolean after the equation.
unboxE :: Expr
unboxE =
    ECase
        TMultMany
        boxE
        boolTy
        [ETLam ModeP natK (ELam ModeP TMultMany natTy (ECoLam (proS proZ) (proS (TVar n1)) (ELam ModeP TMultMany boolTy (EVar n0))))]

{- | @headV :: forall a (n :: Nat). Vec a (S n) -> a@, with the alternative
that GHC omits: @VNil@ would need @S n ~ Z@ ('EAbsurd'). In the body, 0 is
the argument, 1 is @n@ and 2 is @a@.
-}
headVE :: Expr
headVE = ETLam ModeP KType (ETLam ModeP natK (ELam ModeP TMultMany (vecTy (TVar n1) (proS (TVar n0))) (ECase TMultMany (EVar n0) (TVar n2) [altNil, altCons])))
  where
    altNil = ECoLam (proS (TVar n1)) proZ (EAbsurd (TVar n3) (CoVar n0))
    altCons = ETLam ModeP natK (ECoLam (proS (TVar n2)) (proS (TVar n0)) (ELam ModeP TMultMany (TVar (Succ n3)) (ELam ModeP TMultMany (vecTy (TVar (Succ (Succ n3))) (TVar n2)) (EVar n1))))

{- | @tailV :: forall a (n :: Nat). Vec a (S n) -> Vec a n@. The tail has the
type @Vec a m@, and the decomposition of @co : S n ~ S m@ gives @n ~ m@
('CoNth', GHC's @SelCo@).
-}
tailVE :: Expr
tailVE = ETLam ModeP KType (ETLam ModeP natK (ELam ModeP TMultMany (vecTy (TVar n1) (proS (TVar n0))) (ECase TMultMany (EVar n0) (vecTy (TVar n2) (TVar n1)) [altNil, altCons])))
  where
    altNil = ECoLam (proS (TVar n1)) proZ (EAbsurd (vecTy (TVar n3) (TVar n2)) (CoVar n0))
    altCons =
        ETLam
            ModeP
            natK
            ( ECoLam
                (proS (TVar n2))
                (proS (TVar n0))
                ( ELam
                    ModeP
                    TMultMany
                    (TVar (Succ n3))
                    ( ELam
                        ModeP
                        TMultMany
                        (vecTy (TVar (Succ (Succ n3))) (TVar n2))
                        (ECast (EVar n0) (CoCon n3 [CoRefl (TVar (Succ (Succ (Succ n3)))), CoSym (CoNth n0 (CoVar n2))]))
                    )
                )
            )

-- | @isNil :: Vec a Z -> Bool@, applied: a match on a vector of length zero.
isNilAtE :: Ty -> Expr -> Expr
isNilAtE a v = ECase TMultMany v boolTy [ECoLam proZ proZ trueE, ETLam ModeP natK (ECoLam proZ (proS (TVar n0)) (ELam ModeP TMultMany a (ELam ModeP TMultMany (vecTy a (TVar n2)) falseE)))]

-- | @isNil :: Vec Bool Z -> Bool@, applied: a match on a vector of length zero.
isNilE :: Expr -> Expr
isNilE = isNilAtE boolTy

-- | A vector of one element.
oneE :: Expr
oneE = vconsE boolTy proZ trueE (vnilE boolTy)

-- | Wrap a @Nat@ as an @Age@.
mkAgeE :: Expr -> Expr
mkAgeE e = ECastR e (RCoSym (RCoNew n7 []))

-- | Unwrap an @Age@ to a @Nat@.
unAgeE :: Expr -> Expr
unAgeE e = ECastR e (RCoNew n7 [])

-- | Check whether a @Nat@ is zero.
isZeroE :: Expr -> Expr
isZeroE e = ECase TMultMany e boolTy [trueE, ELam ModeP TMultMany natTy falseE]

-- | Predecessor of a @Nat@ (zero maps to zero).
predE :: Expr -> Expr
predE e = ECase TMultMany e natTy [zeroE, ELam ModeP TMultMany natTy (EVar n0)]

-- | Increment on @Nat@.
incNatE :: Expr
incNatE = ELam ModeP TMultMany natTy (succE (EVar n0))

-- | Increment coerced to @Age -> Age@.
incAgeE :: Expr
incAgeE = ECastR incNatE (RCoArr ModeP unmatchableTy (CoRefl TMultMany) (RCoSym (RCoNew n7 [])) (RCoSym (RCoNew n7 [])))

-- | @Endo Age@ wrapping @incAgeE@, coerced to @Endo Nat@ and unwrapped to @Nat -> Nat@.
endoIncNatE :: Expr
endoIncNatE =
    ECastR
        ( ECastR
            (ECastR incAgeE (RCoSym (RCoNew n8 [ageTy])))
            (RCoCon n8 [RARep (RCoNew n7 [])])
        )
        (RCoNew n8 [natTy])

-- | @tagE@ coerced to return @TagW n@ via @RCoPi@.
tagWE :: Expr
tagWE = ECastR tagE (RCoPi ModeP Required Required TMultMany natTy (RCoSym (RCoNew n9 [TVar n0])))

-- | Polymorphic constant @forall a. a -> Nat@ coerced to @forall a. a -> Age@ via @RCoAll@.
polyAgeE :: Expr
polyAgeE =
    ECastR
        (ETLam ModeP KType (ELam ModeP TMultMany (TVar n0) zeroE))
        (RCoAll ModeP unmatchableTy KType (RCoArr ModeP unmatchableTy (CoRefl TMultMany) (RCoRefl (TVar n0)) (RCoSym (RCoNew n7 []))))

-- | Coercion-abstracted expression coerced via @RCoSub@.
coFunCastE :: Expr
coFunCastE =
    ECastR
        (ECoLam proZ proZ zeroE)
        (RCoSub (CoRefl (TCoArr proZ proZ natTy)))

-- | A vector of one @Age@ element coerced to @Vec Nat (S Z)@.
oneAgeToNatE :: Expr
oneAgeToNatE =
    ECastR
        (vconsE ageTy proZ (mkAgeE zeroE) (vnilE ageTy))
        (RCoCon n3 [RARep (RCoNew n7 []), RANom (CoRefl (proS proZ))])

-- | Recursive newtype value @MkRec (\_ -> True) :: Rec@.
constRecE :: Expr
constRecE = ECastR (ELam ModeP TMultMany recTy trueE) (RCoSym (RCoNew n10 []))

-- | Unwrapping @MkAge Z@ reduces in two steps to @Z@ inside a type index.
ageStepTagE :: Expr
ageStepTagE =
    let e0 = unAgeE (mkAgeE zeroE)
        e1 = ECastR zeroE (RCoTrans (RCoSym (RCoNew n7 [])) (RCoNew n7 []))
     in ECast
            (mkTag (TTm e0) trueE)
            (CoCon n2 [CoTrans (CoStep e0 e1) (CoStep e1 zeroE)])

-- | Nominal cast around a representational-cast newtype value (@SCastNomR@).
nomAroundRepTagWE :: Expr
nomAroundRepTagWE =
    ECastR
        ( ECast
            (ECastR (mkTag proZ trueE) (RCoSym (RCoNew n9 [proZ])))
            (CoCon n9 [CoSym (CoStep (EApp idE zeroE) zeroE)])
        )
        (RCoNew n9 [TTm (EApp idE zeroE)])

-- | A type test: a name, an expression and the expected type.
data TyTest = TyTest String Expr (Maybe Ty)

tyTests :: [TyTest]
tyTests =
    [ TyTest "wired-in matchability is a lifted type" (ELam ModeP TMultMany TMatchability (EVar n0)) (Just (TArr ModeP unmatchableTy TMultMany TMatchability TMatchability))
    , TyTest "reject a vacuous raw required retained type" (ELam ModeP TMultMany (TPi ModeP Required TMultMany natTy boolTy) trueE) Nothing
    , TyTest "accept a vacuous raw specified retained type" (ELam ModeP TMultMany (TPi ModeP Specified TMultMany natTy boolTy) trueE) (Just (TArr ModeP unmatchableTy TMultMany (TPi ModeP Specified TMultMany natTy boolTy) boolTy))
    , TyTest "accept a vacuous raw inferred retained type" (ELam ModeP TMultMany (TPi ModeP Inferred TMultMany natTy boolTy) trueE) (Just (TArr ModeP unmatchableTy TMultMany (TPi ModeP Inferred TMultMany natTy boolTy) boolTy))
    , TyTest "a two-constructor datatype cannot supply arrow matchability" (ELam ModeP TMultMany (TArr ModeP (reflect trueE) TMultMany boolTy boolTy) trueE) Nothing
    , TyTest "both enum branches must return the declared result type" (ECaseMatch (EMatch Matchable) boolTy trueE zeroE) Nothing
    , TyTest "reject an unrelated enum scrutinee" (ECaseMatch trueE boolTy trueE falseE) Nothing
    , TyTest "machine Int addition rejects a Word# operand" (EIntAdd Int64Bits (ELit (wordLit 1)) (ELit (intLit 2))) Nothing
    , TyTest "strict literal case rejects mixed key types" (ECaseLit (ELit (intLit 7)) boolTy [charLit 'x'] [trueE] falseE) Nothing
    , TyTest "strict literal case rejects duplicate keys" (ECaseLit (ELit (intLit 7)) boolTy [intLit 0, intLit 0] [trueE, falseE] falseE) Nothing
    , TyTest "strict literal case rejects unsorted signed keys" (ECaseLit (ELit (intLit 7)) boolTy [intLit 1, intLit (-1)] [trueE, falseE] falseE) Nothing
    , TyTest "strict literal case rejects missing branch" (ECaseLit (ELit (intLit 7)) boolTy [intLit 7] [] trueE) Nothing
    , TyTest "strict literal case checks its default at the result type" (ECaseLit (ELit (charLit 'λ')) boolTy [] [] (EVar n0)) Nothing
    , TyTest "a signed literal has unboxed Int# type" (ELit (intLit (-7))) (Just (TPrim PInt))
    , TyTest "ordinary case rejects a Char# alternative at Word# result" (ECase TMultMany trueE (TPrim PWord) [ELit (wordLit 65), ELit (charLit 'A')]) Nothing
    , TyTest "floating literal alternatives require DEFAULT only" (ECaseLit (ELit (floatBits 0)) boolTy [floatBits 0] [trueE] falseE) Nothing
    , TyTest "an IEEE binary64 cannot be cast with binary32 evidence" (ECastR (ELit (doubleBits 0)) (RCoRefl (TPrim PFloat))) Nothing
    , litApartTest "signed zero has distinct promoted binary32 bits" (floatBits 0x80000000) (floatBits 0) True
    , litApartTest "different NaN payloads are distinct promoted binary64 indices" (doubleBits 0x7ff8000000000001) (doubleBits 0x7ff8000000000002) True
    , litApartTest "the same NaN payload is one promoted index" (floatBits 0x7fc00001) (floatBits 0x7fc00001) False
    , TyTest "an unsigned machine literal has Word# type" (ELit (wordLit 65)) (Just (TPrim PWord))
    , TyTest "equal character and word code values have distinct nominal types" (ECast (ELit (charLit 'A')) (CoRefl (TPrim PWord))) Nothing
    , TyTest "WordRep does not make Word# and Char# representationally equal" (ECastR (ELit (wordLit 65)) (RCoRefl (TPrim PChar))) Nothing
    , TyTest "a character literal has unboxed Char# type" (ELit (charLit 'λ')) (Just (TPrim PChar))
    , TyTest "a lifted function can return Int#" (ELam ModeP TMultMany boolTy (ELit (intLit (-7)))) (Just (TArr ModeP unmatchableTy TMultMany boolTy (TPrim PInt)))
    , TyTest "reject an unboxed ordinary lambda argument" (ELam ModeP TMultMany (TPrim PInt) (EVar n0)) Nothing
    , TyTest "reject Int# at a lifted type parameter" (ETApp (ETLam ModeP KType trueE) (TPrim PInt)) Nothing
    , TyTest
        "retained case congruence keeps the target refinement and field binder"
        refinedSuccessor
        (let i = proS proZ in Just (tagTy (TTm (ECaseR TMultMany i (succE zeroE) (CoSym (CoRefl i)) natTy (retainedArms i)))))
    , TyTest
        "retained case congruence transports a real cast on the scrutinee"
        ( let i = proS proZ
              proof = CoGRefl i (CoRefl natTy)
              arms = retainedArms i
              left = ECaseR TMultMany i (succE zeroE) (CoRefl i) natTy arms
              co = CoCaseR TMultMany (CoRefl i) (CoRefl i) proof (CoRefl natTy) proof (map (CoRefl . reflect) arms)
           in ECast (mkTag (TTm left) trueE) (CoCon n2 [co])
        )
        ( let i = proS proZ
              co = CoRefl natTy
           in Just (tagTy (TTm (ECaseR TMultMany i (ECast (succE zeroE) co) (CoGRefl i co) natTy (retainedArms i))))
        )
    , TyTest
        "retained case congruence rejects a wrong target refinement"
        (let r = CoRefl (proS proZ) in retainedCaseCast r r (CoRefl proZ))
        Nothing
    , TyTest
        "retained case congruence rejects a wrong saved index"
        (let r = CoRefl (proS proZ) in retainedCaseCast (CoRefl proZ) r r)
        Nothing
    , TyTest
        "Pico case congruence reduces a scrutinee and a nullary arm"
        nullaryCaseCast
        (Just (tagTy (TTm (ECase TMultMany trueE natTy [zeroE, zeroE]))))
    , TyTest
        "Pico case congruence checks an alternative under its field binder"
        (caseTagCast natTy (succE zeroE) [zeroE, idE] (fieldCaseCo [CoRefl proZ, CoRefl (reflect idE)]))
        (Just (tagTy (TTm (ECase TMultMany (succE zeroE) natTy [zeroE, idE]))))
    , TyTest
        "Pico case congruence rejects a missing alternative"
        (caseTagCast natTy (succE zeroE) [zeroE, idE] (fieldCaseCo [CoRefl proZ]))
        Nothing
    , TyTest
        "Pico case congruence rejects an alternative without its field binder"
        (caseTagCast natTy (succE zeroE) [zeroE, idE] (fieldCaseCo [CoRefl proZ, CoRefl proZ]))
        Nothing
    , TyTest
        "Pico case congruence checks the target even when the source case is well typed"
        (ECoLam natTy boolTy (caseTagCast natTy trueE [zeroE, zeroE] (CoCase TMultMany (CoVar n0) (CoRefl (reflect trueE)) [CoRefl proZ, CoRefl proZ])))
        Nothing
    , TyTest
        "Pico case congruence rejects a result type that disagrees with its alternatives"
        (caseTagCast natTy trueE [zeroE, zeroE] (CoCase TMultMany (CoRefl boolTy) (CoRefl (reflect trueE)) [CoRefl proZ, CoRefl proZ]))
        Nothing
    , litApartTest "apart signed integer literals" (intLit (-7)) (intLit 7) True
    , litApartTest "apart characters in descending order" (charLit 'λ') (charLit 'A') True
    , litApartTest "equal integer literals cannot eliminate an arm" (intLit (-7)) (intLit (-7)) False
    , litApartTest "equal character literals cannot eliminate an arm" (charLit 'λ') (charLit 'λ') False
    , litApartTest "distinct primitive sorts cannot form an equality binder" (intLit 65) (charLit 'A') False
    , TyTest "reject a primitive cast with the wrong source type" (ECastR (ELit (charLit 'x')) (RCoRefl (TPrim PInt))) Nothing
    , TyTest "reject binding an unboxed RHS in an ordinary lazy let" (ELet TMultMany (TPrim PInt) (ELit (intLit 7)) trueE) Nothing
    , TyTest "tag" tagE (Just (TPi ModeP Required TMultMany natTy (tagTy (TVar n0))))
    , TyTest "tag (S Z)" (EApp tagE (succE zeroE)) (Just (tagTy (proS proZ)))
    , TyTest "tagSucc" tagSuccE (Just (TPi ModeP Required TMultMany natTy (tagTy (proS (TVar n0)))))
    , TyTest "keep" keepE (Just (TPi ModeP Required TMultMany natTy (TArr ModeP unmatchableTy TMultMany (tagTy (TVar n0)) (tagTy (TVar n0)))))
    , TyTest "twice" twiceE (Just (TPi ModeP Required TMultMany natTy (tagTy (TVar n0))))
    , TyTest "double" doubleE (Just (TArr ModeP unmatchableTy TMultMany natTy natTy))
    , TyTest "tagDouble" tagDoubleE (Just (TPi ModeP Required TMultMany natTy (tagTy (TTm (EApp doubleE (EVar n0))))))
    , TyTest "tag (id Z)" (EApp tagE (EApp idE zeroE)) (Just (tagTy (TTm (EApp idE zeroE))))
    , TyTest "useF" useFE (Just (TPi ModeP Required TMultMany funTy (tagTy (TTm (EApp (EVar n0) zeroE)))))
    , TyTest
        "reject a retained function variable used directly as an index"
        (ELamR ModeP Required TMultMany funTy (mkTag (TVar n0) trueE))
        Nothing
    , TyTest
        "reject a non-index call expression used as an index"
        (ELamR ModeP Required TMultMany (TArr ModeP unmatchableTy TMultMany natTy funTy) (mkTag (TTm (EApp (EVar n0) zeroE)) trueE))
        Nothing
    , TyTest
        "reject a non-canonical TTm variable"
        (ELamR ModeP Required TMultMany natTy (mkTag (TTm (EVar n0)) trueE))
        Nothing
    , TyTest
        "a congruence into a call of a retained function variable"
        ( ETLam
            ModeP
            natK
            ( ELamR
                ModeP
                Required
                TMultMany
                funTy
                ( ECoLam
                    (TVar n1)
                    proZ
                    ( ELam
                        ModeP
                        TMultMany
                        (tagTy (TTm (EApp (EVar n1) (EVar n2))))
                        (ECast (EVar n0) (CoCon n2 [CoCall (EVar n2) [CoVar n1]]))
                    )
                )
            )
        )
        ( Just
            ( TAll
                ModeP
                unmatchableTy
                natK
                ( TPi
                    ModeP
                    Required
                    TMultMany
                    funTy
                    ( TCoArr
                        (TVar n1)
                        proZ
                        ( TArr
                            ModeP
                            unmatchableTy
                            TMultMany
                            (tagTy (TTm (EApp (EVar n1) (EVar n2))))
                            (tagTy (TTm (EApp (EVar n1) zeroE)))
                        )
                    )
                )
            )
        )
    , TyTest "field of tagDouble (S Z)" (fieldE (EApp tagDoubleE (succE zeroE))) (Just boolTy)
    , TyTest
        "reject an ordinary lambda whose body type mentions its binder"
        (ELam ModeP TMultMany natTy (mkTag (TVar n0) trueE))
        Nothing
    , TyTest
        "reject a cast between different index terms"
        (ECast (mkTag proZ trueE) (CoRefl (tagTy (proS proZ))))
        Nothing
    , TyTest
        "reject an alternative without its cast"
        (ELamR ModeP Required TMultMany natTy (ECaseR TMultMany (TVar n0) (EVar n0) (CoRefl (TVar n0)) (tagTy (TVar n0)) [ECoLam (TVar n0) proZ (mkTag proZ trueE), ELamR ModeP Required TMultMany natTy (ECoLam (TVar n1) (proS (TVar n0)) (mkTag (proS (TVar n1)) falseE))]))
        Nothing
    , TyTest
        "reject a coercion argument for other index terms"
        (ECoApp (ECoLam proZ (proS proZ) trueE) (CoRefl proZ))
        Nothing
    , TyTest
        "a retained lambda at a function type"
        (ELamR ModeP Required TMultMany funTy trueE)
        (Just (TArr ModeP unmatchableTy TMultMany funTy boolTy))
    , TyTest
        "a retained match on an ordinary variable"
        (ELam ModeP TMultMany natTy (ECaseR TMultMany (TVar n0) (EVar n0) (CoRefl (TVar n0)) boolTy [ECoLam (TVar n0) proZ trueE, ELamR ModeP Required TMultMany natTy (ECoLam (TVar n1) (proS (TVar n0)) falseE)]))
        (Just (TArr ModeP unmatchableTy TMultMany natTy boolTy))
    , TyTest
        "reject a retained match with a coercion to another index"
        (ELamR ModeP Required TMultMany natTy (ECaseR TMultMany (TVar n0) (EVar n0) (CoRefl proZ) boolTy [ECoLam (TVar n0) proZ trueE, ELamR ModeP Required TMultMany natTy (ECoLam (TVar n1) (proS (TVar n0)) falseE)]))
        Nothing
    , TyTest "VNil" (vnilE boolTy) (Just (vecTy boolTy proZ))
    , TyTest "VNil rejects a representational equality slot" (ECon n3 n0 [boolTy, proZ] [TagCo] [] [RARep (RCoRefl proZ)] []) Nothing
    , TyTest "VNil rejects a phantom equality slot" (ECon n3 n0 [boolTy, proZ] [TagCo] [] [RAPhant proZ proZ] []) Nothing
    , TyTest "VNil rejects an absent equality argument" (ECon n3 n0 [boolTy, proZ] [TagCo] [] [] []) Nothing
    , TyTest "VNil rejects an extra field" (ECon n3 n0 [boolTy, proZ] [TagCo] [] [RANom (CoRefl proZ)] [trueE]) Nothing
    , TyTest "VCons" oneE (Just (vecTy boolTy (proS proZ)))
    , TyTest "headV" headVE (Just (TAll ModeP unmatchableTy KType (TAll ModeP unmatchableTy natK (TArr ModeP unmatchableTy TMultMany (vecTy (TVar n1) (proS (TVar n0))) (TVar n1)))))
    , TyTest "tailV" tailVE (Just (TAll ModeP unmatchableTy KType (TAll ModeP unmatchableTy natK (TArr ModeP unmatchableTy TMultMany (vecTy (TVar n1) (proS (TVar n0))) (vecTy (TVar n1) (TVar n0))))))
    , TyTest
        "reject VCons with a wrong equation coercion"
        (ECon n3 n1 [boolTy, proS proZ] [TagTyK, TagCo, TagTm, TagTm] [proZ] [RANom (CoRefl proZ)] [trueE, vnilE boolTy])
        Nothing
    , TyTest
        "reject VCons with a wrong existential type"
        (ECon n3 n1 [boolTy, proS proZ] [TagTyK, TagCo, TagTm, TagTm] [proS proZ] [RANom (CoRefl (proS proZ))] [trueE, vnilE boolTy])
        Nothing
    , TyTest
        "reject EAbsurd without different heads"
        (ETLam ModeP KType (ETLam ModeP natK (ELam ModeP TMultMany (vecTy (TVar n1) (proS (TVar n0))) (ECase TMultMany (EVar n0) (TVar n2) [ECoLam (proS (TVar n1)) proZ (EAbsurd (TVar n3) (CoRefl proZ)), ETLam ModeP natK (ECoLam (proS (TVar n2)) (proS (TVar n0)) (ELam ModeP TMultMany (TVar (Succ n3)) (ELam ModeP TMultMany (vecTy (TVar (Succ (Succ n3))) (TVar n2)) (EVar n1))))]))))
        Nothing
    , TyTest
        "reject a step coercion with a wrong result"
        (ECast (mkTag (TTm (EApp idE zeroE)) trueE) (CoCon n2 [CoStep (EApp idE zeroE) (succE zeroE)]))
        Nothing
    , TyTest
        "an erased variable in an expression in a type (Rel)"
        (ETLam ModeP natK (ELam ModeP TMultMany (tagTy (TTm (EApp idE (EVar n0)))) trueE))
        (Just (TAll ModeP unmatchableTy natK (TArr ModeP unmatchableTy TMultMany (tagTy (TTm (EApp idE (EVar n0)))) boolTy)))
    , TyTest
        "reject an erased variable as an expression"
        (ETLam ModeP natK (EVar n0))
        Nothing
    , TyTest
        "a congruence into a call by an equation"
        (ETLam ModeP natK (ECoLam (TVar n0) proZ (ELam ModeP TMultMany (tagTy (TTm (EApp idE (EVar n1)))) (ECast (EVar n0) (CoCon n2 [CoCall idE [CoVar n1]])))))
        (Just (TAll ModeP unmatchableTy natK (TCoArr (TVar n0) proZ (TArr ModeP unmatchableTy TMultMany (tagTy (TTm (EApp idE (EVar n1)))) (tagTy (TTm (EApp idE zeroE)))))))
    , TyTest
        "a closed congruence into a call"
        (ECast (mkTag (TTm (EApp idE zeroE)) trueE) (CoCon n2 [CoCall idE [CoRefl proZ]]))
        (Just (tagTy (TTm (EApp idE zeroE))))
    , TyTest
        "reject a congruence into a call at other arguments"
        (ECast (mkTag (TTm (EApp idE zeroE)) trueE) (CoCon n2 [CoCall idE [CoRefl (proS proZ)]]))
        Nothing
    , TyTest "a box with an equation after a field" boxE (Just (boxTy (proS proZ)))
    , TyTest
        "reject a box with a wrong equation coercion"
        (ECon n4 n0 [proS proZ] [TagTyK, TagTm, TagCo, TagTm] [proZ] [RANom (CoRefl proZ)] [succE zeroE, trueE])
        Nothing
    , TyTest "unbox a box" unboxE (Just boolTy)
    , TyTest
        "reject a box whose tags are in grouped order"
        (ECon n4 n0 [proS proZ] [TagTyK, TagCo, TagTm, TagTm] [proZ] [RANom (CoRefl (proS proZ))] [succE zeroE, trueE])
        Nothing
    , TyTest
        "reject a box whose tags are too short"
        (ECon n4 n0 [proS proZ] [TagTyK, TagTm] [proZ] [RANom (CoRefl (proS proZ))] [succE zeroE, trueE])
        Nothing
    , TyTest "a constructor with a type binder after a field" mkIxE (Just (TCon n5))
    , TyTest "match on a constructor with a type binder after a field" (unIxE mkIxE) (Just boolTy)
    , TyTest "an equation over the successor of a retained field" ltE (Just (cmpTy (proS proZ)))
    , TyTest
        "reject an equation over a retained field with a wrong coercion"
        (ECon n6 n0 [proS proZ] [TagTm, TagCo, TagTm] [] [RANom (CoRefl proZ)] [zeroE, trueE])
        Nothing
    , TyTest "match on an equation over a retained field" (unLtE ltE) (Just boolTy)
    , TyTest "newtype identity (Age)" (ELam ModeP TMultMany ageTy (EVar n0)) (Just (TArr ModeP unmatchableTy TMultMany ageTy ageTy))
    , TyTest "parameterized newtype (Endo Bool)" (ELam ModeP TMultMany (endoTy boolTy) (EVar n0)) (Just (TArr ModeP unmatchableTy TMultMany (endoTy boolTy) (endoTy boolTy)))
    , TyTest "index-parameterized newtype (TagW Z)" (ELam ModeP TMultMany (tagWTy proZ) (EVar n0)) (Just (TArr ModeP unmatchableTy TMultMany (tagWTy proZ) (tagWTy proZ)))
    , TyTest "recursive newtype (Rec)" (ELam ModeP TMultMany recTy (EVar n0)) (Just (TArr ModeP unmatchableTy TMultMany recTy recTy))
    , TyTest "retained binder of a newtype type" (ELamR ModeP Required TMultMany ageTy trueE) (Just (TArr ModeP unmatchableTy TMultMany ageTy boolTy))
    , TyTest
        "constructor holding a newtype field"
        (ELam ModeP TMultMany ageTy (ECon n11 n0 [] [TagTm] [] [] [EVar n0]))
        (Just (TArr ModeP unmatchableTy TMultMany ageTy ageBoxTy))
    , TyTest "reject ECon on a newtype" (ECon n7 n0 [] [TagTm] [] [] [zeroE]) Nothing
    , TyTest
        "reject ECase on a newtype"
        (ELam ModeP TMultMany ageTy (ECase TMultMany (EVar n0) natTy [ELam ModeP TMultMany natTy (EVar n0)]))
        Nothing
    , TyTest "a newtype as a term kind (KTy Age)" (ETLam ModeP (KTy ageTy) trueE) (Just (TAll ModeP unmatchableTy (KTy ageTy) boolTy))
    , TyTest "reject an ill-kinded type inside KTy" (ETLam ModeP (KTy proZ) trueE) Nothing
    , TyTest "a retained function variable used directly as a term of kind KTy (Nat -> Nat)" (ELamR ModeP Required TMultMany funTy (ETApp (ETLam ModeP (KTy funTy) trueE) (TVar n0))) (Just (TArr ModeP unmatchableTy TMultMany funTy boolTy))
    , TyTest "reject a newtype with wrong parameter kind" (ELam ModeP TMultMany (tagWTy boolTy) trueE) Nothing
    , TyTest "reject a newtype with wrong arity" (ELam ModeP TMultMany (TCon n8) trueE) Nothing
    , TyTest "wrap Nat into Age via ECastR" (mkAgeE zeroE) (Just ageTy)
    , TyTest "unwrap Age into Nat via ECastR" (unAgeE (mkAgeE zeroE)) (Just natTy)
    , TyTest "coerce function Nat -> Nat to Age -> Age" incAgeE (Just (TArr ModeP unmatchableTy TMultMany ageTy ageTy))
    , TyTest "coerce Endo Age to Endo Nat and unwrap" endoIncNatE (Just (TArr ModeP unmatchableTy TMultMany natTy natTy))
    , TyTest "coerce dependent function via RCoPi" tagWE (Just (TPi ModeP Required TMultMany natTy (tagWTy (TVar n0))))
    , TyTest "coerce polymorphic function via RCoAll" polyAgeE (Just (TAll ModeP unmatchableTy KType (TArr ModeP unmatchableTy TMultMany (TVar n0) ageTy)))
    , TyTest "coerce coercion lambda via RCoSub" coFunCastE (Just (TCoArr proZ proZ natTy))
    , TyTest "coerce Vec Age (S Z) to Vec Nat (S Z)" oneAgeToNatE (Just (vecTy natTy (proS proZ)))
    , TyTest "recursive newtype self-application" (EApp (ECastR constRecE (RCoNew n10 [])) constRecE) (Just boolTy)
    , TyTest "CoStep through representational cast in a type index" ageStepTagE (Just (tagTy proZ))
    , TyTest "nominal cast around representational newtype cast" nomAroundRepTagWE (Just (tagTy (TTm (EApp idE zeroE))))
    , TyTest "phantom cast Tag Z -> Tag (S Z)" (ECastR (mkTag proZ trueE) (RCoCon n2 [RAPhant proZ (proS proZ)])) (Just (tagTy (proS proZ)))
    , TyTest "reject ECastR with wrong source type" (ECastR zeroE (RCoNew n7 [])) Nothing
    , TyTest
        "reject ECastR with role violation at nominal GADT index"
        (ECastR (vconsE ageTy proZ (mkAgeE zeroE) (vnilE ageTy)) (RCoCon n3 [RARep (RCoNew n7 []), RAPhant (proS proZ) proZ]))
        Nothing
    , TyTest
        "reject ECase directly on a newtype-wrapped value"
        (ECase TMultMany (mkAgeE zeroE) natTy [ELam ModeP TMultMany natTy (EVar n0)])
        Nothing
    , TyTest
        "reject CoCoArrL on a non-coercion-arrow RCo"
        (ECoApp (ECoLam proZ (proS proZ) trueE) (CoCoArrL (RCoNew n7 [])))
        Nothing
    , TyTest
        "reject CoFieldR on a newtype RCo"
        (ECast (mkTag proZ trueE) (CoCon n2 [CoFieldR n0 n0 [] [] [] (RCoNew n7 [])]))
        Nothing
    , TyTest
        "reject CoFieldR on a non-equation field slot"
        (ECast zeroE (CoFieldR n0 n0 [] [] [trueE] (RCoCon n2 [RAPhant proZ (proS proZ)])))
        Nothing
    ]

-- | A signature well-formedness test: a name, a signature, an expression, and the expected type.
data SigTest = SigTest String Sig Expr (Maybe Ty)

-- | Check kind direction when a malformed family RHS cites its own coercion.
familyIndexTests :: [SigTest]
familyIndexTests =
    let f = TFam n0 []
        operand = EFix f (EVar n0)
        ax = CoFamily n0 n0 [] []
        cast = ECast operand ax
        family t = MkFamilyDecl [] ClosedEquations [MkFamilyRule [] [] t]
        indexed e = [family (TApp (TCon n1) (TTm e)), MkDecl [KTy TMatchability] []]
        flag = EMatch Matchable
     in [ SigTest "kind-check a constant family with a cast at its axiom" [family TMatchability] cast (Just TMatchability)
        , SigTest "reject a term-index family result before entering its own cast" [family (TTm cast)] flag Nothing
        , SigTest "reject a nested family index with the wrong nominal cast target" (indexed cast) flag Nothing
        , SigTest "reject a nested family index with the wrong representational cast target" (indexed (ECastR operand (RCoSub ax))) flag Nothing
        ]

-- | Repeated constructor-headed instantiations need the checked generic identity scheme.
declarationOrderTests :: [SigTest]
declarationOrderTests =
    let familyId = MkFamilyDecl [KType] ClosedEquations [MkFamilyRule [KType] [Capture] (TVar n0)]
        demand f a = ECast (EFix (TFam f [a]) (EVar n0)) (CoFamily f n0 [a] [a])
        decls f t tag box =
            let a = TCon t
                inner = TApp (TCon tag) (TTm (demand f a))
                outer = TApp (TCon box) (TTm (demand f inner))
             in (MkDecl [KTy a] [], MkDecl [KTy inner] [], MkNewDecl [] outer)
        (oldTag, oldBox, oldNew) = decls n0 n4 n1 n2
        (lateTag, lateBox, lateNew) = decls n4 n1 n2 n3
        base = MkDecl [] []
        good = Just TMatchability
        flag = EMatch Matchable
        f = TFam n0 []
        rhsCo = CoFamily n0 n0 [] []
        rhs = TApp (TCon n1) (TTm (ECast (EFix f (EVar n0)) (CoSym (CoSym rhsCo))))
        bad = [MkFamilyDecl [] ClosedEquations [MkFamilyRule [] [] rhs], MkDecl [KTy rhs] []]
     in [ SigTest "prior generic family checks repeated same-rank instances" [familyId, oldTag, oldBox, oldNew, base] flag good
        , SigTest "later generic family checks repeated same-rank instances" [lateNew, base, lateTag, lateBox, familyId] flag good
        , SigTest "reject required self-cast under two symmetries" bad flag Nothing
        ]

sigTests :: [SigTest]
sigTests =
    [ SigTest "reject newtype with free type variable" (sigTag ++ [MkNewDecl [] (TVar n0)]) trueE Nothing
    , SigTest "reject newtype with index-kinded rep" (sigTag ++ [MkNewDecl [] proZ]) trueE Nothing
    , SigTest "accept newtype with TTm in rep" (sigTag ++ [MkNewDecl [] (tagTy (TTm (EApp doubleE zeroE)))]) trueE (Just boolTy)
    , SigTest "accept newtype with newtype parameter kind (KTy Age)" (sigTag ++ [MkNewDecl [KTy ageTy] boolTy]) trueE (Just boolTy)
    , SigTest "accept datatype with newtype parameter kind (KTy Age)" (sigTag ++ [MkDecl [KTy ageTy] [MkCon []]]) trueE (Just boolTy)
    , SigTest "accept datatype with dependent parameter kind (KTy (TVar 0))" (sigTag ++ [MkDecl [KType, KTy (TVar n0)] [MkCon []]]) trueE (Just boolTy)
    , SigTest "reject datatype with out-of-scope parameter kind (KTy (TVar 0) at pos 0)" (sigTag ++ [MkDecl [KTy (TVar n0)] [MkCon []]]) trueE Nothing
    , SigTest "reject datatype with non-KType parameter kind (KTy 'Z)" (sigTag ++ [MkDecl [KTy proZ] [MkCon []]]) trueE Nothing
    , SigTest
        "accept promoted constructor of datatype with newtype field"
        (sigTag ++ [MkDecl [] [MkCon [], MkCon [SField TMultMany ageTy]]])
        (ECoLam (TPro (Succ n11) n0 [] []) (TPro (Succ n11) n0 [] []) trueE)
        (Just (TCoArr (TPro (Succ n11) n0 [] []) (TPro (Succ n11) n0 [] []) boolTy))
    , SigTest
        "reject promoted constructor of non-vanilla GADT (Vec)"
        sigTag
        (ECoLam (TPro n3 n0 [boolTy, proZ] []) (TPro n3 n0 [boolTy, proZ] []) trueE)
        Nothing
    , SigTest
        "parameterized promoted constructor and retained match (List Bool)"
        sigList
        isNilListRE
        (Just (TPi ModeP Required TMultMany (listTy boolTy) (ltagTy (TVar n0))))
    , SigTest
        "accept datatype with TTm in constructor field"
        (sigTag ++ [MkDecl [] [MkCon [SField TMultMany (tagTy (TTm (EApp idE zeroE)))]]])
        trueE
        (Just boolTy)
    , SigTest
        "accept datatype with higher-order (TArr, TAll, TPi, TCoArr) fields"
        ( sigTag
            ++ [ MkDecl
                    [KType, natK]
                    [ MkCon
                        [ SField TMultMany (TArr ModeP unmatchableTy TMultMany (TVar n1) (tagTy (TVar n0)))
                        , SField TMultMany (TAll ModeP unmatchableTy KType (TArr ModeP unmatchableTy TMultMany (TVar n0) (TVar n3)))
                        , SField TMultMany (TPi ModeP Required TMultMany natTy (tagTy (TVar n0)))
                        , SField TMultMany (TCoArr (TVar n3) proZ boolTy)
                        ]
                    ]
               ]
        )
        trueE
        (Just boolTy)
    , SigTest
        "nominal cast on higher-order indexed datatype (HOBox)"
        sigHOBox
        hoBoxCastApplyE
        (Just boolTy)
    , SigTest "KType equality sym (TyEq)" sigTypeEq symTyEqE (Just (TAll ModeP unmatchableTy KType (TAll ModeP unmatchableTy KType (TArr ModeP unmatchableTy TMultMany (tyEqTy (TVar n1) (TVar n0)) (tyEqTy (TVar n0) (TVar n1))))))
    , SigTest "KType equality cast (TyEq)" sigTypeEq castTyEqE (Just (TAll ModeP unmatchableTy KType (TAll ModeP unmatchableTy KType (TArr ModeP unmatchableTy TMultMany (tyEqTy (TVar n1) (TVar n0)) (TArr ModeP unmatchableTy TMultMany (TVar n1) (TVar n0))))))
    , SigTest "reject TyRefl with a phantom equation slot (TyEq roles are nominal)" sigTypeEq (ECon (Succ n11) n0 [natTy, natTy] [TagCo] [] [RAPhant natTy natTy] []) Nothing
    , SigTest "reject CoFieldR over TyBox with a phantom parameter" sigTypeEq (ECast zeroE (CoFieldR (Succ (Succ (Succ n11))) n0 [natTy] [RAPhant natTy boolTy] [zeroE] (RCoCon (Succ (Succ (Succ n11))) [RAPhant natTy boolTy]))) Nothing
    , SigTest "KType GADT match (TB Bool)" sigTypeEq useTBE (Just (TArr ModeP unmatchableTy TMultMany (tbTy boolTy) boolTy))
    , SigTest "ApartCon on impossible KType GADT (TB Nat)" sigTypeEq absurdTBE (Just (TArr ModeP unmatchableTy TMultMany (tbTy natTy) boolTy))
    , SigTest "ApartHead on arrow vs datatype (TyEq (Nat -> Nat) Bool)" sigTypeEq absurdArrConE (Just (TArr ModeP unmatchableTy TMultMany (tyEqTy (TArr ModeP unmatchableTy TMultMany natTy natTy) boolTy) boolTy))
    , SigTest "ApartHead on forall vs datatype (TyEq (forall a. a) Bool)" sigTypeEq absurdAllConE (Just (TArr ModeP unmatchableTy TMultMany (tyEqTy (TAll ModeP unmatchableTy KType (TVar n0)) boolTy) boolTy))
    , SigTest "ApartCon on newtype vs rep nominally (TyEq Age Nat)" sigTypeEq absurdAgeNatE (Just (TArr ModeP unmatchableTy TMultMany (tyEqTy ageTy natTy) boolTy))
    , SigTest
        "nominal CoArr ModeP congruence"
        sigTypeEq
        coArrFunE
        (Just (TAll ModeP unmatchableTy KType (TAll ModeP unmatchableTy KType (TArr ModeP unmatchableTy TMultMany (tyEqTy (TVar n1) (TVar n0)) (tyEqTy (TArr ModeP unmatchableTy TMultMany (TVar n1) boolTy) (TArr ModeP unmatchableTy TMultMany (TVar n0) boolTy))))))
    , SigTest
        "nominal CoDom arrow decomposition"
        sigTypeEq
        coDomFunE
        (Just (TAll ModeP unmatchableTy KType (TAll ModeP unmatchableTy KType (TAll ModeP unmatchableTy KType (TAll ModeP unmatchableTy KType (TArr ModeP unmatchableTy TMultMany (tyEqTy (TArr ModeP unmatchableTy TMultMany (TVar n3) (TVar n2)) (TArr ModeP unmatchableTy TMultMany (TVar n1) (TVar n0))) (tyEqTy (TVar n3) (TVar n1))))))))
    , SigTest
        "nominal CoCod arrow decomposition"
        sigTypeEq
        coCodFunE
        (Just (TAll ModeP unmatchableTy KType (TAll ModeP unmatchableTy KType (TAll ModeP unmatchableTy KType (TAll ModeP unmatchableTy KType (TArr ModeP unmatchableTy TMultMany (tyEqTy (TArr ModeP unmatchableTy TMultMany (TVar n3) (TVar n2)) (TArr ModeP unmatchableTy TMultMany (TVar n1) (TVar n0))) (tyEqTy (TVar n2) (TVar n0))))))))
    , SigTest
        "nominal CoAll ModeP + CoInst"
        sigTypeEq
        coAllInstFunE
        (Just (TAll ModeP unmatchableTy KType (TAll ModeP unmatchableTy KType (TArr ModeP unmatchableTy TMultMany (tyEqTy (TVar n1) (TVar n0)) (tyEqTy (TArr ModeP unmatchableTy TMultMany natTy (TVar n1)) (TArr ModeP unmatchableTy TMultMany natTy (TVar n0)))))))
    , SigTest
        "nominal CoPi ModeP congruence"
        sigTypeEq
        coPiFunE
        ( Just
            ( TAll
                ModeP
                unmatchableTy
                natK
                ( TAll
                    ModeP
                    unmatchableTy
                    natK
                    ( TArr
                        ModeP
                        unmatchableTy
                        TMultMany
                        (tyEqTy (tagTy (TVar n1)) (tagTy (TVar n0)))
                        (tyEqTy (TArr ModeP unmatchableTy TMultMany natTy (tagTy (TVar n1))) (TArr ModeP unmatchableTy TMultMany natTy (tagTy (TVar n0))))
                    )
                )
            )
        )
    , SigTest "accept heterogeneous nominal ECoLam (Nat ~ 'Z)" sigTypeEq (ECoLam natTy proZ trueE) (Just (TCoArr natTy proZ boolTy))
    , SigTest "reject EAbsurd on identical datatype head (Nat ~ Nat)" sigTypeEq (EAbsurd boolTy (CoRefl natTy)) Nothing
    , SigTest "reject EAbsurd on identical arrow head" sigTypeEq (EAbsurd boolTy (CoRefl (TArr ModeP unmatchableTy TMultMany natTy boolTy))) Nothing
    , SigTest "reject CoDom on non-arrow" sigTypeEq (ECast zeroE (CoDom (CoRefl natTy))) Nothing
    , SigTest "reject CoInst with wrong argument kind" sigTypeEq (ECast zeroE (CoInst (CoRefl (TAll ModeP unmatchableTy KType (TVar n0))) (CoRefl proZ))) Nothing
    , SigTest "reject forging nominal TyEq Age Nat with CoRefl" sigTypeEq (ECon n12 n0 [ageTy, natTy] [TagCo] [] [RANom (CoRefl ageTy)] []) Nothing
    ]
  where
    n12 = Succ n11

-- | @sigTag@ extended with @data List a = Nil | Cons a (List a)@ (12) and @data LTag (xs :: List Bool) = MkLTag Bool@ (13).
sigList :: Sig
sigList =
    sigTag
        ++ [ MkDecl [KType] [MkCon [], MkCon [SField TMultMany (TVar n0), SField TMultMany (tConApp (Succ n11) [TVar n1])]]
           , MkDecl [KTy (listTy boolTy)] [MkCon [SField TMultMany boolTy]]
           ]

listTy :: Ty -> Ty
listTy a = tConApp (Succ n11) [a]

ltagTy :: Ty -> Ty
ltagTy xs = tConApp (Succ (Succ n11)) [xs]

proNil :: Ty -> Ty
proNil a = TPro (Succ n11) n0 [a] []

proCons :: Ty -> Ty -> Ty -> Ty
proCons a x xs = TPro (Succ n11) n1 [a] [x, xs]

nilE :: Ty -> Expr
nilE a = ECon (Succ n11) n0 [a] [] [] [] []

consE :: Ty -> Expr -> Expr -> Expr
consE a x xs = ECon (Succ n11) n1 [a] [TagTm, TagTm] [] [] [x, xs]

mkLTag :: Ty -> Expr -> Expr
mkLTag xs b = ECon (Succ (Succ n11)) n0 [xs] [TagTm] [] [] [b]

isNilListRE :: Expr
isNilListRE =
    ELamR
        ModeP
        Required
        TMultMany
        (listTy boolTy)
        (ECaseR TMultMany (TVar n0) (EVar n0) (CoRefl (TVar n0)) (ltagTy (TVar n0)) [altNil, altCons])
  where
    n13 = Succ (Succ n11)
    altNil = ECoLam (TVar n0) (proNil boolTy) (ECast (mkLTag (proNil boolTy) trueE) (CoCon n13 [CoSym (CoVar n0)]))
    altCons =
        ELamR
            ModeP
            Required
            TMultMany
            boolTy
            ( ELamR
                ModeP
                Required
                TMultMany
                (listTy boolTy)
                ( ECoLam
                    (TVar n2)
                    (proCons boolTy (TVar n1) (TVar n0))
                    (ECast (mkLTag (proCons boolTy (TVar n2) (TVar n1)) falseE) (CoCon n13 [CoSym (CoVar n0)]))
                )
            )

-- | @sigTag@ extended with @data HOBox (n :: Nat) = MkHOBox (Tag n -> Bool)@ (12).
sigHOBox :: Sig
sigHOBox = sigTag ++ [MkDecl [natK] [MkCon [SField TMultMany (TArr ModeP unmatchableTy TMultMany (tagTy (TVar n0)) boolTy)]]]

-- | Cast @MkHOBox (\\t -> field t) :: HOBox (id Z)@ to @HOBox Z@, extract the function, and apply it to @MkTag Z True@.
hoBoxCastApplyE :: Expr
hoBoxCastApplyE =
    let n12 = Succ n11
        idZero = TTm (EApp idE zeroE)
        mkBox = ECon n12 n0 [idZero] [TagTm] [] [] [ELam ModeP TMultMany (tagTy idZero) (fieldE (EVar n0))]
        castBox = ECast mkBox (CoCon n12 [CoStep (EApp idE zeroE) zeroE])
     in ECase TMultMany castBox boolTy [ELam ModeP TMultMany (TArr ModeP unmatchableTy TMultMany (tagTy proZ) boolTy) (EApp (EVar n0) (mkTag proZ trueE))]

{- | @sigTag@ extended with kind-@Type@ GADTs:
(12) @data TyEq (a :: Type) (b :: Type) where TyRefl :: (a ~ b) => TyEq a b@,
(13) @data TB (a :: Type) where MkTB :: (a ~ Bool) => TB a@,
(14) @data TyBox (a :: Type) where MkTyBox :: (a ~ Nat) => a -> TyBox a@.
-}
sigTypeEq :: Sig
sigTypeEq =
    sigTag
        ++ [ MkDecl [KType, KType] [MkCon [SEq (MkEqn (TVar n1) (TVar n0))]]
           , MkDecl [KType] [MkCon [SEq (MkEqn (TVar n0) boolTy)]]
           , MkDecl [KType] [MkCon [SEq (MkEqn (TVar n0) natTy), SField TMultMany (TVar n1)]]
           ]

tyEqTy :: Ty -> Ty -> Ty
tyEqTy a b = tConApp (Succ n11) [a, b]

tbTy :: Ty -> Ty
tbTy a = tConApp (Succ (Succ n11)) [a]

mkTyRefl :: Ty -> Expr
mkTyRefl a = ECon (Succ n11) n0 [a, a] [TagCo] [] [RANom (CoRefl a)] []

mkTB :: Expr
mkTB = ECon (Succ (Succ n11)) n0 [boolTy] [TagCo] [] [RANom (CoRefl boolTy)] []

mkTyBox :: Expr -> Expr
mkTyBox e = ECon (Succ (Succ (Succ n11))) n0 [natTy] [TagCo, TagTm] [] [RANom (CoRefl natTy)] [e]

symTyEqE :: Expr
symTyEqE =
    ETLam
        ModeP
        KType
        ( ETLam
            ModeP
            KType
            ( ELam
                ModeP
                TMultMany
                (tyEqTy (TVar n1) (TVar n0))
                ( ECase
                    TMultMany
                    (EVar n0)
                    (tyEqTy (TVar n1) (TVar n2))
                    [ECoLam (TVar n2) (TVar n1) (ECon (Succ n11) n0 [TVar n2, TVar n3] [TagCo] [] [RANom (CoSym (CoVar n0))] [])]
                )
            )
        )

castTyEqE :: Expr
castTyEqE =
    ETLam
        ModeP
        KType
        ( ETLam
            ModeP
            KType
            ( ELam
                ModeP
                TMultMany
                (tyEqTy (TVar n1) (TVar n0))
                ( ELam
                    ModeP
                    TMultMany
                    (TVar n2)
                    ( ECase
                        TMultMany
                        (EVar n1)
                        (TVar n2)
                        [ECoLam (TVar n3) (TVar n2) (ECast (EVar n1) (CoVar n0))]
                    )
                )
            )
        )

useTBE :: Expr
useTBE = ELam ModeP TMultMany (tbTy boolTy) (ECase TMultMany (EVar n0) boolTy [ECoLam boolTy boolTy trueE])

-- | Transport an indexed tag using nominal congruence of two cases.
caseTagCast :: Ty -> Expr -> [Expr] -> Co -> Expr
caseTagCast result scrut arms co =
    ECast (mkTag (TTm (ECase TMultMany scrut result arms)) trueE) (CoCon n2 [co])

-- | Both the scrutinee and the first nullary alternative take a beta step.
nullaryCaseCast :: Expr
nullaryCaseCast =
    let scrut = EApp (ELam ModeP TMultMany boolTy (EVar n0)) trueE
        arm = EApp idE zeroE
        co = CoCase TMultMany (CoRefl natTy) (CoStep scrut trueE) [CoStep arm zeroE, CoRefl proZ]
     in caseTagCast natTy scrut [arm, zeroE] co

-- | The successor alternative has one field and uses its binder.
fieldCaseCo :: [Co] -> Co
fieldCaseCo = CoCase TMultMany (CoRefl natTy) (CoRefl (proS proZ))

-- | The successor branch uses its field under a constructor refinement.
retainedArms :: Ty -> [Expr]
retainedArms i =
    [ ECoLam i proZ zeroE
    , ELamR ModeP Required TMultMany natTy (ECoLam (shiftTy Zero i) (proS (TVar n0)) (EVar n1))
    ]

-- | Each endpoint carries its own refinement coercion.
retainedCaseCast :: Co -> Co -> Co -> Expr
retainedCaseCast indexCo leftRef rightRef =
    let i = proS proZ
        arms = retainedArms i
        left = ECaseR TMultMany i (succE zeroE) leftRef natTy arms
        co = CoCaseR TMultMany indexCo leftRef rightRef (CoRefl natTy) (CoRefl i) (map (CoRefl . reflect) arms)
     in ECast (mkTag (TTm left) trueE) (CoCon n2 [co])

-- | A reflexive index may have distinct proof terms at the two endpoints.
refinedSuccessor :: Expr
refinedSuccessor =
    let r = CoRefl (proS proZ)
     in retainedCaseCast r r (CoSym r)

-- | Eliminate a branch under an assumed nominal equality of literal values.
litApartTest :: String -> PrimLit -> PrimLit -> Bool -> TyTest
litApartTest name a b succeeds =
    let l = TTm (ELit a)
        r = TTm (ELit b)
        term = ECoLam l r (EAbsurd boolTy (CoVar n0))
     in TyTest name term (if succeeds then Just (TCoArr l r boolTy) else Nothing)

absurdTBE :: Expr
absurdTBE = ELam ModeP TMultMany (tbTy natTy) (ECase TMultMany (EVar n0) boolTy [ECoLam natTy boolTy (EAbsurd boolTy (CoVar n0))])

absurdArrConE :: Expr
absurdArrConE = ELam ModeP TMultMany (tyEqTy (TArr ModeP unmatchableTy TMultMany natTy natTy) boolTy) (ECase TMultMany (EVar n0) boolTy [ECoLam (TArr ModeP unmatchableTy TMultMany natTy natTy) boolTy (EAbsurd boolTy (CoVar n0))])

absurdAllConE :: Expr
absurdAllConE = ELam ModeP TMultMany (tyEqTy (TAll ModeP unmatchableTy KType (TVar n0)) boolTy) (ECase TMultMany (EVar n0) boolTy [ECoLam (TAll ModeP unmatchableTy KType (TVar n0)) boolTy (EAbsurd boolTy (CoVar n0))])

absurdAgeNatE :: Expr
absurdAgeNatE = ELam ModeP TMultMany (tyEqTy ageTy natTy) (ECase TMultMany (EVar n0) boolTy [ECoLam ageTy natTy (EAbsurd boolTy (CoVar n0))])

coArrFunE :: Expr
coArrFunE =
    ETLam
        ModeP
        KType
        ( ETLam
            ModeP
            KType
            ( ELam
                ModeP
                TMultMany
                (tyEqTy (TVar n1) (TVar n0))
                ( ECase
                    TMultMany
                    (EVar n0)
                    (tyEqTy (TArr ModeP unmatchableTy TMultMany (TVar n2) boolTy) (TArr ModeP unmatchableTy TMultMany (TVar n1) boolTy))
                    [ECoLam (TVar n2) (TVar n1) (ECon (Succ n11) n0 [TArr ModeP unmatchableTy TMultMany (TVar n3) boolTy, TArr ModeP unmatchableTy TMultMany (TVar n2) boolTy] [TagCo] [] [RANom (CoArr ModeP unmatchableTy (CoRefl TMultMany) (CoVar n0) (CoRefl boolTy))] [])]
                )
            )
        )

coDomFunE :: Expr
coDomFunE =
    ETLam
        ModeP
        KType
        ( ETLam
            ModeP
            KType
            ( ETLam
                ModeP
                KType
                ( ETLam
                    ModeP
                    KType
                    ( ELam
                        ModeP
                        TMultMany
                        (tyEqTy (TArr ModeP unmatchableTy TMultMany (TVar n3) (TVar n2)) (TArr ModeP unmatchableTy TMultMany (TVar n1) (TVar n0)))
                        ( ECase
                            TMultMany
                            (EVar n0)
                            (tyEqTy (TVar n4) (TVar n2))
                            [ECoLam (TArr ModeP unmatchableTy TMultMany (TVar n4) (TVar n3)) (TArr ModeP unmatchableTy TMultMany (TVar n2) (TVar n1)) (ECon (Succ n11) n0 [TVar n5, TVar n3] [TagCo] [] [RANom (CoDom (CoVar n0))] [])]
                        )
                    )
                )
            )
        )

coCodFunE :: Expr
coCodFunE =
    ETLam
        ModeP
        KType
        ( ETLam
            ModeP
            KType
            ( ETLam
                ModeP
                KType
                ( ETLam
                    ModeP
                    KType
                    ( ELam
                        ModeP
                        TMultMany
                        (tyEqTy (TArr ModeP unmatchableTy TMultMany (TVar n3) (TVar n2)) (TArr ModeP unmatchableTy TMultMany (TVar n1) (TVar n0)))
                        ( ECase
                            TMultMany
                            (EVar n0)
                            (tyEqTy (TVar n3) (TVar n1))
                            [ECoLam (TArr ModeP unmatchableTy TMultMany (TVar n4) (TVar n3)) (TArr ModeP unmatchableTy TMultMany (TVar n2) (TVar n1)) (ECon (Succ n11) n0 [TVar n4, TVar n2] [TagCo] [] [RANom (CoCod (CoVar n0))] [])]
                        )
                    )
                )
            )
        )

coAllInstFunE :: Expr
coAllInstFunE =
    ETLam
        ModeP
        KType
        ( ETLam
            ModeP
            KType
            ( ELam
                ModeP
                TMultMany
                (tyEqTy (TVar n1) (TVar n0))
                ( ECase
                    TMultMany
                    (EVar n0)
                    (tyEqTy (TArr ModeP unmatchableTy TMultMany natTy (TVar n2)) (TArr ModeP unmatchableTy TMultMany natTy (TVar n1)))
                    [ ECoLam
                        (TVar n2)
                        (TVar n1)
                        ( ECon
                            (Succ n11)
                            n0
                            [TArr ModeP unmatchableTy TMultMany natTy (TVar n3), TArr ModeP unmatchableTy TMultMany natTy (TVar n2)]
                            [TagCo]
                            []
                            [RANom (CoInst (CoAll ModeP unmatchableTy KType (CoArr ModeP unmatchableTy (CoRefl TMultMany) (CoRefl (TVar n0)) (CoVar n1))) (CoRefl natTy))]
                            []
                        )
                    ]
                )
            )
        )

coPiFunE :: Expr
coPiFunE =
    ETLam
        ModeP
        natK
        ( ETLam
            ModeP
            natK
            ( ELam
                ModeP
                TMultMany
                (tyEqTy (tagTy (TVar n1)) (tagTy (TVar n0)))
                ( ECase
                    TMultMany
                    (EVar n0)
                    (tyEqTy (TArr ModeP unmatchableTy TMultMany natTy (tagTy (TVar n2))) (TArr ModeP unmatchableTy TMultMany natTy (tagTy (TVar n1))))
                    [ ECoLam
                        (tagTy (TVar n2))
                        (tagTy (TVar n1))
                        ( ECon
                            (Succ n11)
                            n0
                            [TArr ModeP unmatchableTy TMultMany natTy (tagTy (TVar n3)), TArr ModeP unmatchableTy TMultMany natTy (tagTy (TVar n2))]
                            [TagCo]
                            []
                            [RANom (CoPi ModeP Required Required TMultMany natTy (CoVar n1))]
                            []
                        )
                    ]
                )
            )
        )

-- | Push a representational cast across a kind-@Type@ equation slot ('SPushRCon' + 'CoFieldR').
pushRCoFieldKTypeE :: Expr
pushRCoFieldKTypeE =
    ECase
        TMultMany
        (ECastR (mkTyBox zeroE) (RCoCon (Succ (Succ (Succ n11))) [RANom (CoRefl natTy)]))
        natTy
        [ECoLam natTy natTy (ELam ModeP TMultMany natTy (EVar n0))]

-- | Push a representational cast across a kind-@Type@ coercion lambda ('SPushRCoApp' + 'CCoArrL'/'CCoArrR').
pushRCoArrKTypeE :: Expr
pushRCoArrKTypeE =
    ECoApp
        (ECastR (ECoLam natTy natTy zeroE) (RCoSub (CoRefl (TCoArr natTy natTy natTy))))
        (CoRefl natTy)

{- | @sigTag@ extended with Slice 6b declarations exercising dependent parameter
telescopes, open retained fields, dependent existential kinds ('S_KPush'), and
GHC-aligned role checking:

  * (12) @data PolyEq (k :: Type) (a :: k) (b :: k) where PolyRefl :: (a ~ b) => PolyEq k a b@
  * (13) @data Is (a :: Type) (x :: a) where MkIs :: foreach (y :: a) -> (x ~ y) => Is a x@
  * (14) @data DepEx (a :: Type) where MkDepEx :: forall (x :: a). a -> DepEx a@
  * (15) @data DepPhant (a :: Type) (x :: a) = MkDepPhant@
  * (16) @data OpenRet (a :: Type) = MkOpenRet (foreach (x :: a) -> Bool)@
-}
sigSlice6b :: Sig
sigSlice6b =
    sigTag
        ++ [ MkDecl [KType, KTy (TVar n0), KTy (TVar n1)] [MkCon [SEq (MkEqn (TVar n1) (TVar n0))]]
           , MkDecl [KType, KTy (TVar n0)] [MkCon [SField TMultMany (TVar n1), SEq (MkEqn (TVar n1) (TVar n0))]]
           , MkDecl [KType] [MkCon [SEx (KTy (TVar n0)), SField TMultMany (TVar n1)]]
           , MkDecl [KType, KTy (TVar n0)] [MkCon []]
           , MkDecl [KType] [MkCon [SField TMultMany (TVar n0), SField TMultMany boolTy]]
           ]

n12, n13, n14, n15, n16 :: Nat
n12 = Succ n11
n13 = Succ n12
n14 = Succ n13
n15 = Succ n14
n16 = Succ n15

polyEqTy :: Ty -> Ty -> Ty -> Ty
polyEqTy k a b = tConApp n12 [k, a, b]

polyReflE :: Ty -> Ty -> Expr
polyReflE k a = ECon n12 n0 [k, a, a] [TagCo] [] [RANom (CoRefl a)] []

symPolyEqE :: Expr
symPolyEqE =
    ETLam
        ModeP
        KType
        ( ETLam
            ModeP
            (KTy (TVar n0))
            ( ETLam
                ModeP
                (KTy (TVar n1))
                ( ELam
                    ModeP
                    TMultMany
                    (polyEqTy (TVar n2) (TVar n1) (TVar n0))
                    ( ECase
                        TMultMany
                        (EVar n0)
                        (polyEqTy (TVar n3) (TVar n1) (TVar n2))
                        [ECoLam (TVar n2) (TVar n1) (ECon n12 n0 [TVar n4, TVar n2, TVar n3] [TagCo] [] [RANom (CoSym (CoVar n0))] [])]
                    )
                )
            )
        )

isTy :: Ty -> Ty -> Ty
isTy a x = tConApp n13 [a, x]

mkIsE :: Ty -> Expr -> Expr
mkIsE a y = ECon n13 n0 [a, reflect y] [TagTm, TagCo] [] [RANom (CoRefl (reflect y))] [y]

unIsE :: Expr
unIsE =
    ETLam
        ModeP
        KType
        ( ETLam
            ModeP
            (KTy (TVar n0))
            ( ELam
                ModeP
                TMultMany
                (isTy (TVar n1) (TVar n0))
                ( ECase
                    TMultMany
                    (EVar n0)
                    (TVar n2)
                    [ELamR ModeP Required TMultMany (TVar n2) (ECoLam (TVar n2) (TVar n0) (EVar n1))]
                )
            )
        )

depExTy :: Ty -> Ty
depExTy a = tConApp n14 [a]

mkDepExE :: Ty -> Ty -> Expr -> Expr
mkDepExE a x v = ECon n14 n0 [a] [TagTyK, TagTm] [x] [] [v]

-- | Push a nominal cast across a dependent existential ('SPush' + 'TagTyK' + 'kpushXs').
pushNomDepExE :: Expr
pushNomDepExE =
    ECast (mkDepExE natTy proZ zeroE) (CoRefl (depExTy natTy))

-- | Push a representational cast across a dependent existential ('SPushRCon' + 'TagTyK' + 'pushXsOrdR').
pushRepDepExE :: Expr
pushRepDepExE =
    ECastR (mkDepExE natTy proZ zeroE) (RCoCon n14 [RANom (CoRefl natTy)])

-- | Unpack a 'DepEx Nat' to its field.
unDepExNatE :: Expr -> Expr
unDepExNatE e = ECase TMultMany e natTy [ETLam ModeP natK (ELam ModeP TMultMany natTy (EVar n0))]

-- | Push a representational cast across an open dependent field ('SField (TVar 0)').
pushRepOpenRetE :: Expr
pushRepOpenRetE =
    ECastR
        (ECon n16 n0 [ageTy] [TagTm, TagTm] [] [] [mkAgeE zeroE, trueE])
        (RCoCon n16 [RARep (RCoNew n7 [])])

unOpenRetNatE :: Expr -> Expr
unOpenRetNatE e = ECase TMultMany e natTy [ELamR ModeP Required TMultMany natTy (ELam ModeP TMultMany boolTy (EVar n1))]

slice6bSigTests :: [SigTest]
slice6bSigTests =
    [ SigTest
        "native polymorphic PolyEq sym"
        sigSlice6b
        symPolyEqE
        ( Just
            ( TAll
                ModeP
                unmatchableTy
                KType
                ( TAll
                    ModeP
                    unmatchableTy
                    (KTy (TVar n0))
                    ( TAll
                        ModeP
                        unmatchableTy
                        (KTy (TVar n1))
                        (TArr ModeP unmatchableTy TMultMany (polyEqTy (TVar n2) (TVar n1) (TVar n0)) (polyEqTy (TVar n2) (TVar n0) (TVar n1)))
                    )
                )
            )
        )
    , SigTest
        "native Is with dependent param kind and open SField"
        sigSlice6b
        unIsE
        (Just (TAll ModeP unmatchableTy KType (TAll ModeP unmatchableTy (KTy (TVar n0)) (TArr ModeP unmatchableTy TMultMany (isTy (TVar n1) (TVar n0)) (TVar n1)))))
    , SigTest
        "dependent existential DepEx (SEx (KTy (TVar 0)))"
        sigSlice6b
        (mkDepExE natTy proZ zeroE)
        (Just (depExTy natTy))
    , SigTest
        "reject DepEx with wrong existential tag (TagTy instead of TagTyK)"
        sigSlice6b
        (ECon n14 n0 [natTy] [TagTy, TagTm] [proZ] [] [zeroE])
        Nothing
    , SigTest
        "reject DepEx representational cast at nominal parameter (RSEx)"
        sigSlice6b
        (ECastR (mkDepExE ageTy (TTm (mkAgeE zeroE)) (mkAgeE zeroE)) (RCoCon n14 [RARep (RCoNew n7 [])]))
        Nothing
    , SigTest
        "reject DepPhant representational cast at kind-used parameter (RoleKinds)"
        sigSlice6b
        (ECastR (ECon n15 n0 [ageTy, TTm (mkAgeE zeroE)] [] [] [] []) (RCoCon n15 [RARep (RCoNew n7 []), RAPhant (TTm (mkAgeE zeroE)) proZ]))
        Nothing
    , SigTest
        "accept DepPhant phantom cast at second parameter"
        sigSlice6b
        (ECastR (ECon n15 n0 [natTy, proZ] [] [] [] []) (RCoCon n15 [RANom (CoRefl natTy), RAPhant proZ (proS proZ)]))
        (Just (tConApp n15 [natTy, proS proZ]))
    ]

{- | Higher-kinded signature for Slice 7:
@sigTag@ extended with:
(12) @data Maybe a = Nothing | Just a@
(13) @data HK (f :: Type -> Type) (a :: Type) = MkHK (f a)@
(14) @data NatF (f :: Nat -> Type) (n :: Nat) = MkNatF (f n)@
(15) @data DepHK (f :: forall (a :: Type) -> a -> Type) (a :: Type) (x :: a) = MkDepHK (f a x)@
(16) @data MaybeBox a = MkMaybeBox (Maybe a)@
(17) @data FlipApp (f :: Type -> Type) (a :: Type) = MkFlipApp (f Bool)@
(18) @data HKEx a where MkHKEx :: forall (f :: Type -> Type). f a -> HKEx a@
(19) @data PairDep (a :: Type) (x :: a) = MkPairDep Bool@
-}
sigSlice7 :: Sig
sigSlice7 =
    sigTag
        ++ [ MkDecl [KType] [MkCon [], MkCon [SField TMultMany (TVar n0)]]
           , MkDecl [kTT, KType] [MkCon [SField TMultMany (TApp (TVar n1) (TVar n0))]]
           , MkDecl [kArr natK KType, natK] [MkCon [SField TMultMany (TApp (TVar n1) (TVar n0))]]
           , MkDecl
                [KFun matchableTy KType (KFun matchableTy (KTy (TVar n0)) KType), KType, KTy (TVar n0)]
                [MkCon [SField TMultMany (TApp (TApp (TVar n2) (TVar n1)) (TVar n0))]]
           , MkDecl [KType] [MkCon [SField TMultMany (tConApp n12 [TVar n0])]]
           , MkDecl [kTT, KType] [MkCon [SField TMultMany (TApp (TVar n1) boolTy)]]
           , MkDecl [KType] [MkCon [SEx kTT, SField TMultMany (TApp (TVar n0) (TVar n1))]]
           , MkDecl [KType, KTy (TVar n0)] [MkCon [SField TMultMany boolTy]]
           ]
  where
    kTT = kArr KType KType

n17, n18, n19 :: Nat
n17 = Succ n16
n18 = Succ n17
n19 = Succ n18

justE :: Ty -> Expr -> Expr
justE a e = ECon n12 n1 [a] [TagTm] [] [] [e]

mkHKE :: Ty -> Ty -> Expr -> Expr
mkHKE f a e = ECon n13 n0 [f, a] [TagTm] [] [] [e]

mkNatFE :: Ty -> Ty -> Expr -> Expr
mkNatFE f n e = ECon n14 n0 [f, n] [TagTm] [] [] [e]

mkDepHKE :: Ty -> Ty -> Ty -> Expr -> Expr
mkDepHKE f a x e = ECon n15 n0 [f, a, x] [TagTm] [] [] [e]

mkHKExE :: Ty -> Ty -> Expr -> Expr
mkHKExE a f e = ECon n18 n0 [a] [TagTyArr, TagTm] [f] [] [e]

-- | Higher-kinded identity @/\\(f :: Type -> Type). \\(x :: f Bool). x@.
hkIdE :: Expr
hkIdE = ETLam ModeP (kArr KType KType) (ELam ModeP TMultMany (TApp (TVar n0) boolTy) (EVar n0))

-- | Reflexive representational coercion over @forall (f :: Type -> Type). f Bool -> f Bool@.
rcoHKId :: RCo
rcoHKId = RCoAll ModeP unmatchableTy (kArr KType KType) (RCoRefl (TArr ModeP unmatchableTy TMultMany (TApp (TVar n0) boolTy) (TApp (TVar n0) boolTy)))

-- | End-to-end test exercising 'SPushRTAppArr', 'RCoInstArr', 'TCast', 'CRVCast', 'SCastRTrans', and 'SPushRCon'.
castArrRoundTripE :: Expr
castArrRoundTripE =
    ECase
        TMultMany
        (EApp (ETApp (ECastR hkIdE rcoHKId) (TCon n12)) (justE boolTy trueE))
        boolTy
        [falseE, ELam ModeP TMultMany boolTy (EVar n0)]

-- | Push a nominal cast across a higher-kinded existential ('TagTyArr' + 'TCast').
pushNomHKExE :: Expr
pushNomHKExE = ECast (mkHKExE boolTy (TCon n12) (justE boolTy trueE)) (CoRefl (tConApp n18 [boolTy]))

-- | Push a representational cast across a higher-kinded existential ('TagTyArr' + 'CoFieldR').
pushRepHKExE :: Expr
pushRepHKExE = ECastR (mkHKExE boolTy (TCon n12) (justE boolTy trueE)) (RCoCon n18 [RANom (CoRefl boolTy)])

unHKExBoolE :: Expr -> Expr
unHKExBoolE e = ECase TMultMany e boolTy [ETLam ModeP (kArr KType KType) (ELam ModeP TMultMany (TApp (TVar n0) boolTy) trueE)]

slice7SigTests :: [SigTest]
slice7SigTests =
    [ SigTest
        "higher-kinded HK Maybe Bool construction"
        sigSlice7
        (mkHKE (TCon n12) boolTy (justE boolTy trueE))
        (Just (tConApp n13 [TCon n12, boolTy]))
    , SigTest
        "higher-kinded NatF Tag Z construction"
        sigSlice7
        (mkNatFE (TCon n2) proZ (mkTag proZ trueE))
        (Just (tConApp n14 [TCon n2, proZ]))
    , SigTest
        "dependent kind arrow DepHK PairDep Nat Z construction"
        sigSlice7
        (mkDepHKE (TCon n19) natTy proZ (ECon n19 n0 [natTy, proZ] [TagTm] [] [] [trueE]))
        (Just (tConApp n15 [TCon n19, natTy, proZ]))
    , SigTest
        "partial type constructor Vec Age applied to Z via TApp"
        sigSlice7
        (ELam ModeP TMultMany (TApp (tConApp n3 [boolTy]) proZ) (EVar n0))
        (Just (TArr ModeP unmatchableTy TMultMany (vecTy boolTy proZ) (vecTy boolTy proZ)))
    , SigTest
        "reject KFun returning KTy in ETLam ModeP (TypeRetKind)"
        sigSlice7
        (ETLam ModeP (KFun matchableTy KType natK) trueE)
        Nothing
    , SigTest
        "reject HK Maybe Age ~R HK Maybe Nat via RCoCon (RTApp forces RNom)"
        sigSlice7
        (ECastR (mkHKE (TCon n12) ageTy (justE ageTy (mkAgeE zeroE))) (RCoCon n13 [RARep (RCoRefl (TCon n12)), RARep (RCoNew n7 [])]))
        Nothing
    , SigTest
        "accept MaybeBox Age ~R MaybeBox Nat via RCoCon (RTDApp preserves RRep)"
        sigSlice7
        (ECastR (ECon n16 n0 [ageTy] [TagTm] [] [] [justE ageTy (mkAgeE zeroE)]) (RCoCon n16 [RARep (RCoNew n7 [])]))
        (Just (tConApp n16 [natTy]))
    , SigTest
        "accept FlipApp Maybe Age ~R FlipApp Maybe Nat (phantom second arg)"
        sigSlice7
        (ECastR (ECon n17 n0 [TCon n12, ageTy] [TagTm] [] [] [justE boolTy trueE]) (RCoCon n17 [RARep (RCoRefl (TCon n12)), RAPhant ageTy natTy]))
        (Just (tConApp n17 [TCon n12, natTy]))
    , SigTest
        "partial RCoCon + RCoApp: (Vec Age ~R Vec Nat) Z"
        sigSlice7
        (ECastR (vnilE ageTy) (RCoApp (RCoCon n3 [RARep (RCoNew n7 [])]) (CoRefl proZ)))
        (Just (vecTy natTy proZ))
    , SigTest
        "CoApp congruence on higher-kinded parameter"
        sigSlice7
        ( ETLam
            ModeP
            (kArr KType KType)
            ( ECoLam
                (TVar n0)
                (TCon n12)
                ( ELam
                    ModeP
                    TMultMany
                    (TApp (TVar n1) boolTy)
                    (ECast (EVar n0) (CoApp (CoVar n1) (CoRefl boolTy)))
                )
            )
        )
        (Just (TAll ModeP unmatchableTy (kArr KType KType) (TCoArr (TVar n0) (TCon n12) (TArr ModeP unmatchableTy TMultMany (TApp (TVar n1) boolTy) (tConApp n12 [boolTy])))))
    , SigTest
        "matchable variable projects argument equality"
        sigSlice7
        (ETLam ModeP (kArr KType KType) (ECoLam (TApp (TVar n0) natTy) (TApp (TVar n0) boolTy) (EAbsurd boolTy (CoAppR (CoVar n0)))))
        (Just (TAll ModeP unmatchableTy (kArr KType KType) (TCoArr (TApp (TVar n0) natTy) (TApp (TVar n0) boolTy) boolTy)))
    , SigTest
        "projection requires a matchable right head"
        sigSlice7
        (ETLam ModeP (KFun unmatchableTy KType KType) (ECoLam (tConApp n12 [natTy]) (TApp (TVar n0) boolTy) (EAbsurd boolTy (CoAppR (CoVar n0)))))
        Nothing
    , SigTest
        "projection requires a matchable left head"
        sigSlice7
        (ETLam ModeP (KFun unmatchableTy KType KType) (ECoLam (TApp (TVar n0) natTy) (tConApp n12 [boolTy]) (EAbsurd boolTy (CoAppR (CoVar n0)))))
        Nothing
    , SigTest
        "a matchable variable alone cannot prove application-head apartness"
        sigSlice7
        (ETLam ModeP (kArr KType KType) (ECoLam (TApp (TVar n0) boolTy) boolTy (EAbsurd boolTy (CoVar n0))))
        Nothing
    , SigTest
        "unconstrained head cannot project unequal arguments"
        sigSlice7
        (ETLam ModeP (KFun unmatchableTy KType KType) (ECoLam (TApp (TVar n0) natTy) (TApp (TVar n0) boolTy) (EAbsurd boolTy (CoAppR (CoVar n0)))))
        Nothing
    , SigTest
        "unconstrained heads cannot project function equality"
        sigSlice7
        ( ETLam
            ModeP
            (KFun unmatchableTy KType KType)
            ( ETLam
                ModeP
                (KFun unmatchableTy KType KType)
                ( ECoLam
                    (TApp (TVar n1) natTy)
                    (TApp (TVar n0) boolTy)
                    (ECoApp (ECoLam (TVar n2) (TVar n1) trueE) (CoAppL (CoVar n0)))
                )
            )
        )
        Nothing
    , SigTest
        "unconstrained application can equal a datatype"
        sigSlice7
        (ETLam ModeP (KFun unmatchableTy KType KType) (ECoLam (TApp (TVar n0) boolTy) boolTy (EAbsurd boolTy (CoVar n0))))
        Nothing
    , SigTest
        "CoAppL decomposition enables ApartCon on curried applications"
        sigSlice7
        (ECoLam (tConApp n12 [boolTy]) (tConApp n16 [boolTy]) (EAbsurd boolTy (CoAppL (CoVar n0))))
        (Just (TCoArr (tConApp n12 [boolTy]) (tConApp n16 [boolTy]) boolTy))
    , SigTest
        "CoAppR decomposition on curried applications"
        sigSlice7
        (ECoLam (tConApp n12 [natTy]) (tConApp n12 [boolTy]) (EAbsurd boolTy (CoAppR (CoVar n0))))
        (Just (TCoArr (tConApp n12 [natTy]) (tConApp n12 [boolTy]) boolTy))
    , SigTest
        "reject unsaturated RCoCon in RCoField (sameLenKinds check)"
        sigSlice7
        (ECastR trueE (RCoField n0 n0 [] [RANom (CoRefl proZ)] [] (RCoCon n3 [RARep (RCoNew n7 [])])))
        Nothing
    , SigTest
        "reject unsaturated RCoCon in CoFieldR (sameLenKinds check)"
        sigSlice7
        (ECast trueE (CoFieldR n0 n0 [] [RANom (CoRefl proZ)] [] (RCoCon n3 [RARep (RCoNew n7 [])])))
        Nothing
    , SigTest
        "higher-kinded cast round-trip (SPushRTAppArr + RCoInstArr + TCast + CRVCast)"
        sigSlice7
        castArrRoundTripE
        (Just boolTy)
    , SigTest
        "higher-kinded existential HKEx nominal push (TagTyArr)"
        sigSlice7
        (unHKExBoolE pushNomHKExE)
        (Just boolTy)
    , SigTest
        "higher-kinded existential HKEx rep push (TagTyArr + CoFieldR)"
        sigSlice7
        (unHKExBoolE pushRepHKExE)
        (Just boolTy)
    ]

slice7RoleTests :: [RoleTest]
slice7RoleTests =
    [ RoleTest
        "infer GHC-exact higher-kinded roles on sigSlice7"
        sigSlice7
        ( [ []
          , []
          , [RPhant]
          , [RRep, RNom]
          , [RNom]
          , []
          , [RNom]
          , []
          , [RRep]
          , [RPhant]
          , []
          , []
          , [RRep]
          , [RRep, RNom]
          , [RRep, RNom]
          , [RRep, RNom, RNom]
          , [RRep]
          , [RRep, RPhant]
          , [RNom]
          , [RNom, RPhant]
          ]
        )
    ]

slice7RCoTests :: [RCoTest]
slice7RCoTests =
    [ RCoTest
        "partial RCoCon: Vec Age ~R Vec Nat at arrow kind"
        (RCoCon n3 [RARep (RCoNew n7 [])])
        (Just (tConApp n3 [ageTy], tConApp n3 [natTy]))
    , RCoTest
        "RCoApp over partial RCoCon: Vec Age Z ~R Vec Nat Z"
        (RCoApp (RCoCon n3 [RARep (RCoNew n7 [])]) (CoRefl proZ))
        (Just (vecTy ageTy proZ, vecTy natTy proZ))
    , RCoTest
        "RCoInstArr instantiates higher-kinded universal with TCast"
        (RCoInstArr rcoHKId (TCon n12))
        ( Just
            ( TArr ModeP unmatchableTy TMultMany (TApp (TCast (TCon n12) (KCoSym (KCoAllDom rcoHKId))) boolTy) (TApp (TCast (TCon n12) (KCoSym (KCoAllDom rcoHKId))) boolTy)
            , TArr ModeP unmatchableTy TMultMany (tConApp n12 [boolTy]) (tConApp n12 [boolTy])
            )
        )
    , RCoTest
        "reject RCoApp on non-arrow left kind"
        (RCoApp (RCoNew n7 []) (CoRefl boolTy))
        Nothing
    ]

slice7EvalTests :: [EvalTest]
slice7EvalTests =
    [ EvalTest "eval castArrRoundTripE (SPushRTAppArr + CRVCast + SCastRTrans + SPushRCon)" castArrRoundTripE trueE
    , EvalTest "eval unHKExBoolE pushNomHKExE (SPush + TagTyArr + TCast)" (unHKExBoolE pushNomHKExE) trueE
    , EvalTest "eval unHKExBoolE pushRepHKExE (SPushRCon + TagTyArr + CoFieldR)" (unHKExBoolE pushRepHKExE) trueE
    ]

{- | Slice 8c signature extending 'sigTag' with expressions ('TTm') in
constructor slots, equations, existential kinds, and newtype representations:
(12) @data TmBox (n :: Nat) = MkTmBox (Tag (id n))@ (role @[RPhant]@, because @Tag@ is phantom),
(13) @data TmEq (n :: Nat) where MkTmEq :: forall (a :: Nat). (n ~ double a) => Tag a -> TmEq n@ (role @[RNom]@),
(14) @data TmEx (n :: Nat) where MkTmEx :: forall (t :: Tag (id n)). Bool -> TmEx n@ (role @[RNom]@),
(15) @newtype TmNew (n :: Nat) = MkTmNew (Vec Bool (id n))@ (role @[RNom]@ via 'RTTm'/'RoleExpr'),
(16) @data TmVec (a :: Type) (n :: Nat) = MkTmVec (Vec a (id n))@ (role @[RRep, RNom]@).
-}
sigSlice8c :: Sig
sigSlice8c =
    sigTag
        ++ [ MkDecl [natK] [MkCon [SField TMultMany (tagTy (TTm (EApp idE (EVar n0))))]]
           , MkDecl
                [natK]
                [ MkCon
                    [ SEx natK
                    , SEq (MkEqn (TVar n1) (TTm (EApp doubleE (EVar n0))))
                    , SField TMultMany (tagTy (TVar n1))
                    ]
                ]
           , MkDecl [natK] [MkCon [SEx (KTy (tagTy (TTm (EApp idE (EVar n0))))), SField TMultMany boolTy]]
           , MkNewDecl [natK] (vecTy boolTy (TTm (EApp idE (EVar n0))))
           , MkDecl [KType, natK] [MkCon [SField TMultMany (vecTy (TVar n1) (TTm (EApp idE (EVar n0))))]]
           ]

tmBoxD, tmEqD, tmExD, tmNewD, tmVecD :: Nat
tmBoxD = Succ n11
tmEqD = Succ tmBoxD
tmExD = Succ tmEqD
tmNewD = Succ tmExD
tmVecD = Succ tmNewD

tmBoxTy, tmEqTy, tmExTy, tmNewTy :: Ty -> Ty
tmBoxTy n = tConApp tmBoxD [n]
tmEqTy n = tConApp tmEqD [n]
tmExTy n = tConApp tmExD [n]
tmNewTy n = tConApp tmNewD [n]

tmVecTy :: Ty -> Ty -> Ty
tmVecTy a n = tConApp tmVecD [a, n]

-- | @VNil \@a \@(id Z) :: Vec a (id Z)@ witnessed by @CoStep (id Z) Z@.
vnilIdZE :: Ty -> Expr
vnilIdZE a = ECon n3 n0 [a, TTm (EApp idE zeroE)] [TagCo] [] [RANom (CoStep (EApp idE zeroE) zeroE)] []

-- | @MkTmBox \@i t :: TmBox i@.
mkTmBoxE :: Ty -> Expr -> Expr
mkTmBoxE i t = ECon tmBoxD n0 [i] [TagTm] [] [] [t]

-- | @unTmBox :: TmBox Z -> Bool@.
unTmBoxE :: Expr -> Expr
unTmBoxE e = ECase TMultMany e boolTy [ELam ModeP TMultMany (tagTy (TTm (EApp idE zeroE))) (fieldE (EVar n0))]

-- | Nominal cast pushing @TmBox (id Z)@ to @TmBox Z@ ('SPush' through a 'TTm' field slot).
pushNomTmBoxE :: Expr
pushNomTmBoxE =
    ECast
        (mkTmBoxE (TTm (EApp idE zeroE)) (mkTag (TTm (EApp idE (EApp idE zeroE))) trueE))
        (CoCon tmBoxD [CoStep (EApp idE zeroE) zeroE])

-- | @MkTmEq \@i \@a co t :: TmEq i@.
mkTmEqE :: Ty -> Ty -> Co -> Expr -> Expr
mkTmEqE i a co t = ECon tmEqD n0 [i] [TagTyK, TagCo, TagTm] [a] [RANom co] [t]

-- | Nominal cast pushing @TmEq (id (double (S Z)))@ to @TmEq (double (S Z))@ ('SPush' through a 'TTm' equation).
pushNomTmEqE :: Expr
pushNomTmEqE =
    ECast
        ( mkTmEqE
            (TTm (EApp idE (EApp doubleE (succE zeroE))))
            (proS proZ)
            (CoStep (EApp idE (EApp doubleE (succE zeroE))) (EApp doubleE (succE zeroE)))
            (mkTag (proS proZ) trueE)
        )
        (CoCon tmEqD [CoStep (EApp idE (EApp doubleE (succE zeroE))) (EApp doubleE (succE zeroE))])

-- | Unpack @TmEq (double (S Z))@ and read the boolean from its @Tag a@ field.
unTmEqE :: Expr -> Expr
unTmEqE e =
    ECase
        TMultMany
        e
        boolTy
        [ ETLam
            ModeP
            natK
            ( ECoLam
                (TTm (EApp doubleE (succE zeroE)))
                (TTm (EApp doubleE (EVar n0)))
                (ELam ModeP TMultMany (tagTy (TVar n1)) (fieldE (EVar n0)))
            )
        ]

-- | Nominal cast pushing @TmEx (id Z)@ to @TmEx Z@ ('SPush' + 'TagTyK' through a 'TTm' existential kind).
pushNomTmExE :: Expr
pushNomTmExE =
    ECast
        ( ECon
            tmExD
            n0
            [TTm (EApp idE zeroE)]
            [TagTyK, TagTm]
            [TPro n2 n0 [TTm (EApp idE (EApp idE zeroE))] [TPro n1 n0 [] []]]
            []
            [trueE]
        )
        (CoCon tmExD [CoStep (EApp idE zeroE) zeroE])

-- | Unpack @TmEx Z@ to its boolean field.
unTmExE :: Expr -> Expr
unTmExE e = ECase TMultMany e boolTy [ETLam ModeP (KTy (tagTy (TTm (EApp idE zeroE)))) (ELam ModeP TMultMany boolTy (EVar n0))]

-- | Representational cast pushing @TmVec Age Z@ to @TmVec Nat Z@ ('SPushRCon' + 'RCField' through a 'TTm' field).
pushRepTmVecE :: Expr
pushRepTmVecE =
    ECastR
        (ECon tmVecD n0 [ageTy, proZ] [TagTm] [] [] [vnilIdZE ageTy])
        (RCoCon tmVecD [RARep (RCoNew n7 []), RANom (CoRefl proZ)])

-- | Unpack @TmVec Nat Z@ and check that its @Vec Nat (id Z)@ field is @VNil@.
unTmVecE :: Expr -> Expr
unTmVecE e =
    ECase
        TMultMany
        e
        boolTy
        [ ELam
            ModeP
            TMultMany
            (vecTy natTy (TTm (EApp idE zeroE)))
            (isNilAtE natTy (ECast (EVar n0) (CoCon n3 [CoRefl natTy, CoStep (EApp idE zeroE) zeroE])))
        ]

-- | Wrap and unwrap @TmNew Z@ via 'RCoNew' (newtype with nominal 'TTm' representation).
wrapUnwrapTmNewE :: Expr
wrapUnwrapTmNewE =
    ECastR
        (ECastR (vnilIdZE boolTy) (RCoSym (RCoNew tmNewD [proZ])))
        (RCoNew tmNewD [proZ])

slice8cSigTests :: [SigTest]
slice8cSigTests =
    [ SigTest "accept sigSlice8c with TTm in field, equation, existential kind, and newtype rep" sigSlice8c trueE (Just boolTy)
    , SigTest
        "reject out-of-scope variable in TTm constructor field"
        (sigTag ++ [MkDecl [natK] [MkCon [SField TMultMany (tagTy (TTm (EApp idE (EVar n1))))]]])
        trueE
        Nothing
    , SigTest
        "reject out-of-scope variable in TTm newtype rep"
        (sigTag ++ [MkNewDecl [] (tagTy (TTm (EApp idE (EVar n0))))])
        trueE
        Nothing
    , SigTest
        "reject ill-typed TTm in constructor field"
        (sigTag ++ [MkDecl [] [MkCon [SField TMultMany (tagTy (TTm (EApp idE trueE)))]]])
        trueE
        Nothing
    , SigTest "nominal push through TTm field slot (TmBox)" sigSlice8c (unTmBoxE pushNomTmBoxE) (Just boolTy)
    , SigTest "nominal push through TTm equation slot (TmEq)" sigSlice8c (unTmEqE pushNomTmEqE) (Just boolTy)
    , SigTest "nominal push through TTm existential kind (TmEx)" sigSlice8c (unTmExE pushNomTmExE) (Just boolTy)
    , SigTest "rep push through TTm field slot (TmVec)" sigSlice8c (unTmVecE pushRepTmVecE) (Just boolTy)
    , SigTest
        "newtype wrap/unwrap with TTm rep (TmNew)"
        sigSlice8c
        (isNilAtE boolTy (ECast wrapUnwrapTmNewE (CoCon n3 [CoRefl boolTy, CoStep (EApp idE zeroE) zeroE])))
        (Just boolTy)
    ]

slice8cRoleTests :: [RoleTest]
slice8cRoleTests =
    [ RoleTest
        "infer least roles on sigSlice8c (phantom Tag shields TTm, nominal Vec forces RNom via RoleExpr)"
        sigSlice8c
        [ []
        , []
        , [RPhant]
        , [RRep, RNom]
        , [RNom]
        , []
        , [RNom]
        , []
        , [RRep]
        , [RPhant]
        , []
        , []
        , [RPhant]
        , [RNom]
        , [RNom]
        , [RNom]
        , [RRep, RNom]
        ]
    ]

slice8cRCoTests :: [RCoTest]
slice8cRCoTests =
    [ RCoTest
        "accept phantom coercion when TTm sits under phantom Tag (TmBox)"
        (RCoCon tmBoxD [RAPhant proZ (proS proZ)])
        (Just (tmBoxTy proZ, tmBoxTy (proS proZ)))
    , RCoTest
        "reject phantom coercion on parameter used in nominal TTm newtype rep (TmNew)"
        (RCoCon tmNewD [RAPhant proZ (proS proZ)])
        Nothing
    , RCoTest
        "reject phantom coercion on parameter used in nominal TTm field (TmVec)"
        (RCoCon tmVecD [RARep (RCoNew n7 []), RAPhant proZ (proS proZ)])
        Nothing
    , RCoTest
        "accept rep first arg + nominal TTm second arg (TmVec)"
        (RCoCon tmVecD [RARep (RCoNew n7 []), RANom (CoRefl proZ)])
        (Just (tmVecTy ageTy proZ, tmVecTy natTy proZ))
    , RCoTest
        "newtype axiom with TTm representation (TmNew Z ~R Vec Bool (id Z))"
        (RCoNew tmNewD [proZ])
        (Just (tmNewTy proZ, vecTy boolTy (TTm (EApp idE zeroE))))
    ]

slice8cEvalTests :: [EvalTest]
slice8cEvalTests =
    [ EvalTest "eval unTmBoxE pushNomTmBoxE (SPush through TTm field)" (unTmBoxE pushNomTmBoxE) trueE
    , EvalTest "eval unTmEqE pushNomTmEqE (SPush through TTm equation)" (unTmEqE pushNomTmEqE) trueE
    , EvalTest "eval unTmExE pushNomTmExE (SPush + TagTyK through TTm existential kind)" (unTmExE pushNomTmExE) trueE
    , EvalTest "eval unTmVecE pushRepTmVecE (SPushRCon + RCField through TTm field)" (unTmVecE pushRepTmVecE) trueE
    , EvalTest
        "eval wrapUnwrapTmNewE (newtype with TTm rep)"
        (isNilAtE boolTy (ECast wrapUnwrapTmNewE (CoCon n3 [CoRefl boolTy, CoStep (EApp idE zeroE) zeroE])))
        trueE
    ]

slice8cEraseZeroTests :: [(String, Expr)]
slice8cEraseZeroTests =
    [ ("nominal push through TTm field (TmBox) erases to 0 steps", pushNomTmBoxE)
    , ("nominal push through TTm equation (TmEq) erases to 0 steps", pushNomTmEqE)
    , ("nominal push through TTm existential kind (TmEx) erases to 0 steps", pushNomTmExE)
    , ("rep push through TTm field (TmVec) erases to 0 steps", pushRepTmVecE)
    , ("newtype wrap/unwrap with TTm rep (TmNew) erases to 0 steps", wrapUnwrapTmNewE)
    ]

{- | @sigTag@ extended with a constructor whose later field uses the coercion
bound by an earlier 'SEq' slot (Slice 9b-1 Step 2):
(12) @data CoCastBox (a :: Type) (n :: Nat) where
        MkCoCastBox :: foreach (x :: a) -> (co :: a ~ Nat) => Tag (x |> co) -> CoCastBox a n@.
-}
sigEqBind :: Sig
sigEqBind =
    sigTag
        ++ [ MkDecl
                [KType, natK]
                [ MkCon
                    [ SField TMultMany (TVar n1)
                    , SEq (MkEqn (TVar n2) natTy)
                    , SField TMultMany (tagTy (TTm (ECast (EVar n1) (CoVar n0))))
                    ]
                ]
           ]

coCastBoxD :: Nat
coCastBoxD = Succ n11

coCastBoxTy :: Ty -> Ty -> Ty
coCastBoxTy a n = tConApp coCastBoxD [a, n]

mkCoCastBoxE :: Expr
mkCoCastBoxE =
    ECon
        coCastBoxD
        n0
        [natTy, TTm (EApp idE zeroE)]
        [TagTm, TagCo, TagTm]
        []
        [RANom (CoRefl natTy)]
        [zeroE, mkTag (TTm (ECast zeroE (CoRefl natTy))) trueE]

unCoCastBoxE :: Expr -> Expr
unCoCastBoxE scrut =
    ECase
        TMultMany
        scrut
        boolTy
        [ ELamR
            ModeP
            Required
            TMultMany
            natTy
            ( ECoLam
                natTy
                natTy
                ( ELam
                    ModeP
                    TMultMany
                    (tagTy (TTm (ECast (EVar n1) (CoVar n0))))
                    (ECase TMultMany (EVar n0) boolTy [ELam ModeP TMultMany boolTy (EVar n0)])
                )
            )
        ]

pushNomCoCastBoxE :: Expr
pushNomCoCastBoxE =
    ECast mkCoCastBoxE (CoCon coCastBoxD [CoRefl natTy, CoStep (EApp idE zeroE) zeroE])

pushRepCoCastBoxE :: Expr
pushRepCoCastBoxE =
    ECastR mkCoCastBoxE (RCoCon coCastBoxD [RANom (CoRefl natTy), RAPhant (TTm (EApp idE zeroE)) proZ])

slice9bStep2SigTests :: [SigTest]
slice9bStep2SigTests =
    [ SigTest "accept sigEqBind (SEq binds CoVar 0 used in later SField)" sigEqBind mkCoCastBoxE (Just (coCastBoxTy natTy (TTm (EApp idE zeroE))))
    , SigTest "nominal push through SEq-bound CoVar in later SField" sigEqBind (unCoCastBoxE pushNomCoCastBoxE) (Just boolTy)
    , SigTest "rep push through SEq-bound CoVar in later SField" sigEqBind (unCoCastBoxE pushRepCoCastBoxE) (Just boolTy)
    , SigTest
        "reject wrong tag index on SEq-bound CoCastBox constructor"
        sigEqBind
        ( ECon
            coCastBoxD
            n0
            [natTy, proZ]
            [TagTm, TagCo, TagTm]
            []
            [RANom (CoRefl natTy)]
            [zeroE, mkTag proZ trueE]
        )
        Nothing
    , SigTest
        "reject SEqR binding a coercion variable in a later slot"
        ( sigTag
            ++ [ MkDecl
                    [KType]
                    [ MkCon
                        [ SField TMultMany (TVar n0)
                        , SEqR (MkEqn (TVar n1) natTy)
                        , SField TMultMany (tagTy (TTm (ECast (EVar n1) (CoVar n0))))
                        ]
                    ]
               ]
        )
        trueE
        Nothing
    , SigTest
        "reject out-of-scope CoVar in constructor without SEq"
        ( sigTag
            ++ [ MkDecl
                    [KType]
                    [MkCon [SField TMultMany (tagTy (TTm (ECast zeroE (CoVar n0))))]]
               ]
        )
        trueE
        Nothing
    , SigTest
        "reject unshifted TVar pointing at SEq entry"
        ( sigTag
            ++ [ MkDecl
                    [KType]
                    [MkCon [SEq (MkEqn (TVar n0) natTy), SField TMultMany (TVar n0)]]
               ]
        )
        trueE
        Nothing
    ]

slice9bStep2EvalTests :: [EvalTest]
slice9bStep2EvalTests =
    [ EvalTest "eval unCoCastBoxE pushNomCoCastBoxE (SPush + CoVar in SField)" (unCoCastBoxE pushNomCoCastBoxE) trueE
    , EvalTest "eval unCoCastBoxE pushRepCoCastBoxE (SPushRCon + CoVar in SField)" (unCoCastBoxE pushRepCoCastBoxE) trueE
    ]

slice9bStep2EraseZeroTests :: [(String, Expr)]
slice9bStep2EraseZeroTests =
    [ ("nominal push through SEq-bound CoVar erases to 0 steps", pushNomCoCastBoxE)
    , ("rep push through SEq-bound CoVar erases to 0 steps", pushRepCoCastBoxE)
    ]

-- | Slice 9b-1 step 3 tests: CoInst (Co_InstIrrel), CoInstR (Co_InstRel), CoCoInst (Co_CInst).
slice9bStep3SigTests :: [SigTest]
slice9bStep3SigTests =
    [ SigTest
        "CoInst with non-reflexive CoStep argument"
        sigTag
        (ECast (vnilE boolTy) (CoSym (CoInst (CoRefl (TAll ModeP unmatchableTy natK (vecTy boolTy (TVar n0)))) (CoStep (EApp idE zeroE) zeroE))))
        (Just (vecTy boolTy (TTm (EApp idE zeroE))))
    , SigTest
        "CoInst across heterogeneous kinds with CoGRefl"
        sigTag
        ( ETLam
            ModeP
            KType
            ( ECoLam
                natTy
                (TVar n0)
                ( ECoLam
                    (TAll ModeP unmatchableTy natK (vecTy boolTy (TVar n0)))
                    (TAll ModeP unmatchableTy (KTy (TVar n1)) (vecTy boolTy (TTm (ECast (EVar n0) (CoSym (CoVar n1))))))
                    ( ELam
                        ModeP
                        TMultMany
                        (vecTy boolTy proZ)
                        (ECast (EVar n0) (CoInst (CoVar n1) (CoGRefl proZ (CoVar n2))))
                    )
                )
            )
        )
        ( Just
            ( TAll
                ModeP
                unmatchableTy
                KType
                ( TCoArr
                    natTy
                    (TVar n0)
                    ( TCoArr
                        (TAll ModeP unmatchableTy natK (vecTy boolTy (TVar n0)))
                        (TAll ModeP unmatchableTy (KTy (TVar n1)) (vecTy boolTy (TTm (ECast (EVar n0) (CoSym (CoVar n1))))))
                        (TArr ModeP unmatchableTy TMultMany (vecTy boolTy proZ) (vecTy boolTy (TTm (ECast (ECast zeroE (CoVar n1)) (CoSym (CoVar n1))))))
                    )
                )
            )
        )
    , SigTest
        "CoInstR with CoPiD ModeP and CoGRefl across differing retained domains"
        sigTag
        ( ETLam
            ModeP
            KType
            ( ECoLam
                natTy
                (TVar n0)
                ( ELamR
                    ModeP
                    Required
                    TMultMany
                    natTy
                    ( ELam
                        ModeP
                        TMultMany
                        (vecTy boolTy (TVar n0))
                        ( ECast
                            (EVar n0)
                            (CoInstR (CoPiD ModeP Required Required (CoRefl TMultMany) (CoVar n2) (CoRefl (vecTy boolTy (TVar n0)))) (CoGRefl (TVar n1) (CoVar n2)))
                        )
                    )
                )
            )
        )
        ( Just
            ( TAll
                ModeP
                unmatchableTy
                KType
                ( TCoArr
                    natTy
                    (TVar n0)
                    ( TPi
                        ModeP
                        Required
                        TMultMany
                        natTy
                        (TArr ModeP unmatchableTy TMultMany (vecTy boolTy (TVar n0)) (vecTy boolTy (TTm (ECast (ECast (EVar n0) (CoVar n1)) (CoSym (CoVar n1))))))
                    )
                )
            )
        )
    , SigTest
        "CoInstR under an erased index type binder (HasKind premise)"
        sigTag
        ( ETLam
            ModeP
            natK
            ( ELam
                ModeP
                TMultMany
                (vecTy boolTy (TVar n0))
                (ECast (EVar n0) (CoInstR (CoRefl (TPi ModeP Required TMultMany natTy (vecTy boolTy (TVar n0)))) (CoRefl (TVar n1))))
            )
        )
        (Just (TAll ModeP unmatchableTy natK (TArr ModeP unmatchableTy TMultMany (vecTy boolTy (TVar n0)) (vecTy boolTy (TVar n0)))))
    , SigTest
        "CoCoInst with two distinct evidence coercions"
        sigTag
        ( ECoLam
            natTy
            natTy
            ( ELam
                ModeP
                TMultMany
                (vecTy boolTy (TTm (ECast zeroE (CoVar n0))))
                (ECast (EVar n0) (CoCoInst (CoRefl (TCoArr natTy natTy (vecTy boolTy (TTm (ECast zeroE (CoVar n0)))))) (CoVar n1) (CoRefl natTy)))
            )
        )
        ( Just
            ( TCoArr
                natTy
                natTy
                (TArr ModeP unmatchableTy TMultMany (vecTy boolTy (TTm (ECast zeroE (CoVar n0)))) (vecTy boolTy (TTm (ECast zeroE (CoRefl natTy)))))
            )
        )
    , SigTest
        "reject CoInst with mismatched right endpoint kind"
        sigTag
        ( ECoLam
            (TAll ModeP unmatchableTy natK natTy)
            (TAll ModeP unmatchableTy KType natTy)
            (ECast zeroE (CoInst (CoVar n0) (CoRefl proZ)))
        )
        Nothing
    , SigTest
        "reject CoInstR on non-TPi ModeP coercion"
        sigTag
        (ECast zeroE (CoInstR (CoRefl (TArr ModeP unmatchableTy TMultMany natTy boolTy)) (CoRefl proZ)))
        Nothing
    , SigTest
        "reject CoInstR with wrong argument kind"
        sigTag
        (ECast (vnilE boolTy) (CoInstR (CoRefl (TPi ModeP Required TMultMany natTy (vecTy boolTy (TVar n0)))) (CoRefl natTy)))
        Nothing
    , SigTest
        "reject CoCoInst on non-TCoArr coercion"
        sigTag
        (ECast zeroE (CoCoInst (CoRefl (TAll ModeP unmatchableTy KType (TVar n0))) (CoRefl natTy) (CoRefl natTy)))
        Nothing
    , SigTest
        "reject CoCoInst with mismatched left evidence"
        sigTag
        (ECast zeroE (CoCoInst (CoRefl (TCoArr natTy natTy natTy)) (CoRefl boolTy) (CoRefl natTy)))
        Nothing
    , SigTest
        "reject CoCoInst with mismatched right evidence"
        sigTag
        (ECast zeroE (CoCoInst (CoRefl (TCoArr natTy natTy natTy)) (CoRefl natTy) (CoRefl boolTy)))
        Nothing
    ]

-- | Slice 9b-1 post-step-5 tests: unified binding 'SField', promoted dependent all-field 'TPro', and 'ECaseR'.
sigDepPair :: Sig
sigDepPair =
    sigTag
        ++ [ MkDecl [] [MkCon [SField TMultMany natTy, SField TMultMany (tagTy (TVar n0))]]
           , MkDecl [KTy (TCon n12)] [MkCon [SField TMultMany boolTy]]
           ]

dPairTy :: Ty
dPairTy = TCon n12

dTagTy :: Ty -> Ty
dTagTy p = tConApp n13 [p]

proTrue :: Ty
proTrue = TPro n1 n1 [] []

mkDPairE :: Expr
mkDPairE = ECon n12 n0 [] [TagTm, TagTm] [] [] [zeroE, mkTag proZ trueE]

proDPairZero :: Ty
proDPairZero = TPro n12 n0 [] [proZ, TPro n2 n0 [proZ] [proTrue]]

unDPairE :: Expr -> Expr
unDPairE e =
    ECase
        TMultMany
        e
        boolTy
        [ ELamR
            ModeP
            Required
            TMultMany
            natTy
            (ELam ModeP TMultMany (tagTy (TVar n0)) (ECase TMultMany (EVar n0) boolTy [ELam ModeP TMultMany boolTy (EVar n0)]))
        ]

dTagOfDPairE :: Expr
dTagOfDPairE =
    ELamR
        ModeP
        Required
        TMultMany
        dPairTy
        ( ECaseR
            TMultMany
            (TVar n0)
            (EVar n0)
            (CoRefl (TVar n0))
            (dTagTy (TVar n0))
            [ ELamR
                ModeP
                Required
                TMultMany
                natTy
                ( ELamR
                    ModeP
                    Required
                    TMultMany
                    (tagTy (TVar n0))
                    ( ECoLam
                        (TVar n2)
                        (TPro n12 n0 [] [TVar n1, TVar n0])
                        ( ECast
                            (ECon n13 n0 [TPro n12 n0 [] [TVar n2, TVar n1]] [TagTm] [] [] [trueE])
                            (CoCon n13 [CoSym (CoVar n0)])
                        )
                    )
                )
            ]
        )

slice9bMergeSFieldSigTests :: [SigTest]
slice9bMergeSFieldSigTests =
    [ SigTest
        "promoted dependent all-field constructor via telescope-threaded KFields"
        sigDepPair
        (ECon n13 n0 [proDPairZero] [TagTm] [] [] [trueE])
        (Just (dTagTy proDPairZero))
    , SigTest
        "reject promoted dependent all-field constructor with mismatched second field kind"
        sigDepPair
        (ECon n13 n0 [TPro n12 n0 [] [proZ, TPro n2 n0 [proS proZ] [proTrue]]] [TagTm] [] [] [trueE])
        Nothing
    , SigTest
        "ordinary ECase on dependent all-field constructor"
        sigDepPair
        (unDPairE mkDPairE)
        (Just boolTy)
    , SigTest
        "retained ECaseR on dependent all-field constructor via telescope-threaded altTy"
        sigDepPair
        dTagOfDPairE
        (Just (TPi ModeP Required TMultMany dPairTy (dTagTy (TVar n0))))
    ]

slice9bMergeSFieldEvalTests :: [EvalTest]
slice9bMergeSFieldEvalTests =
    [ EvalTest
        "eval ordinary ECase on nominal-cast dependent all-field constructor"
        (unDPairE (ECast mkDPairE (CoRefl dPairTy)))
        trueE
    , EvalTest
        "eval retained ECaseR on dependent all-field constructor"
        (ECase TMultMany (EApp dTagOfDPairE mkDPairE) boolTy [ELam ModeP TMultMany boolTy (EVar n0)])
        trueE
    ]

-- | Slice 9b item 2 signature: @CoWrap@ (12), @CoExBox@ (13), and @CoRoleTest@ (14).
sigCoFun :: Sig
sigCoFun =
    sigTag
        ++ [ MkNewDecl [natK] (TAll ModeP unmatchableTy (KCoFun (TVar n0) (TVar n0) KType) boolTy)
           , MkDecl [natK] [MkCon [SEx (KCoFun (TVar n0) (TVar n0) KType), SField TMultMany (TCApp (TVar n0) (CoRefl (TVar n1)))]]
           , MkDecl [KType, KType] [MkCon [SEx (KCoFun (TVar n1) (TVar n0) KType), SField TMultMany boolTy]]
           ]

-- | Representational coercion relating @TAll (KCoFun (id Z) (id Z) Type) Bool@ to @TAll (KCoFun Z Z Type) Bool@.
rcoCoWrap :: RCo
rcoCoWrap =
    RCoTrans
        (RCoSym (RCoNew n12 [TTm (EApp idE zeroE)]))
        (RCoTrans (RCoCon n12 [RANom (CoStep (EApp idE zeroE) zeroE)]) (RCoNew n12 [proZ]))

-- | Slice 9b item 2 tests: 'KCoFun', 'TCApp', 'CoCApp', 'CoCoArr' + 'AlmostDevoid', and 'KCast'/'RCoInstArr' at 'KCoFun'.
slice9bItem2SigTests :: [SigTest]
slice9bItem2SigTests =
    [ SigTest
        "accept KCoFun binder and TCApp application"
        sigTag
        (ELam ModeP TMultMany (TAll ModeP unmatchableTy (KCoFun natTy natTy KType) (TCApp (TVar n0) (CoRefl natTy))) (EVar n0))
        ( Just
            ( TArr
                ModeP
                unmatchableTy
                TMultMany
                (TAll ModeP unmatchableTy (KCoFun natTy natTy KType) (TCApp (TVar n0) (CoRefl natTy)))
                (TAll ModeP unmatchableTy (KCoFun natTy natTy KType) (TCApp (TVar n0) (CoRefl natTy)))
            )
        )
    , SigTest
        "accept dependent KCoFun returning KFun with CoVar Zero in result kind"
        sigTag
        ( ETLam
            ModeP
            (KCoFun natTy natTy KType)
            ( ETLam
                ModeP
                (KCoFun natTy natTy (KFun unmatchableTy (KTy (TCApp (TVar n1) (CoVar n0))) KType))
                ( ELamR
                    ModeP
                    Required
                    TMultMany
                    (TCApp (TVar n1) (CoRefl natTy))
                    (ELam ModeP TMultMany (TApp (TCApp (TVar n1) (CoRefl natTy)) (TVar n0)) (EVar n0))
                )
            )
        )
        ( Just
            ( TAll
                ModeP
                unmatchableTy
                (KCoFun natTy natTy KType)
                ( TAll
                    ModeP
                    unmatchableTy
                    (KCoFun natTy natTy (KFun unmatchableTy (KTy (TCApp (TVar n1) (CoVar n0))) KType))
                    ( TPi
                        ModeP
                        Required
                        TMultMany
                        (TCApp (TVar n1) (CoRefl natTy))
                        ( TArr
                            ModeP
                            unmatchableTy
                            TMultMany
                            (TApp (TCApp (TVar n1) (CoRefl natTy)) (TVar n0))
                            (TApp (TCApp (TVar n1) (CoRefl natTy)) (TVar n0))
                        )
                    )
                )
            )
        )
    , SigTest
        "reject TCApp applied to a KFun head"
        sigTag
        (ELam ModeP TMultMany (TAll ModeP unmatchableTy (kArr KType KType) (TCApp (TVar n0) (CoRefl natTy))) (EVar n0))
        Nothing
    , SigTest
        "reject TCApp with mismatched coercion endpoints"
        sigTag
        (ELam ModeP TMultMany (TAll ModeP unmatchableTy (KCoFun natTy natTy KType) (TCApp (TVar n0) (CoRefl boolTy))) (EVar n0))
        Nothing
    , SigTest
        "accept heterogeneous KCoFun (Nat ~ 'Z => Type)"
        sigTag
        (ELam ModeP TMultMany (TAll ModeP unmatchableTy (KCoFun natTy proZ KType) boolTy) (EVar n0))
        (Just (TArr ModeP unmatchableTy TMultMany (TAll ModeP unmatchableTy (KCoFun natTy proZ KType) boolTy) (TAll ModeP unmatchableTy (KCoFun natTy proZ KType) boolTy)))
    , SigTest
        "reject KCoFun returning non-TypeRetKind KTy"
        sigTag
        (ELam ModeP TMultMany (TAll ModeP unmatchableTy (KCoFun natTy natTy natK) boolTy) (EVar n0))
        Nothing
    , SigTest
        "accept CoCApp equating distinct coercion arguments (proof irrelevance)"
        sigTag
        ( ETLam
            ModeP
            (KCoFun natTy natTy KType)
            ( ELam
                ModeP
                TMultMany
                (TCApp (TVar n0) (CoRefl natTy))
                (ECast (EVar n0) (CoCApp (CoRefl (TVar n1)) (CoRefl natTy) (CoSym (CoRefl natTy))))
            )
        )
        ( Just
            ( TAll
                ModeP
                unmatchableTy
                (KCoFun natTy natTy KType)
                (TArr ModeP unmatchableTy TMultMany (TCApp (TVar n0) (CoRefl natTy)) (TCApp (TVar n0) (CoSym (CoRefl natTy))))
            )
        )
    , SigTest
        "reject CoCApp with mismatched left coercion argument"
        sigTag
        ( ETLam
            ModeP
            (KCoFun natTy natTy KType)
            ( ELam
                ModeP
                TMultMany
                (TCApp (TVar n0) (CoRefl natTy))
                (ECast (EVar n0) (CoCApp (CoRefl (TVar n1)) (CoRefl boolTy) (CoRefl natTy)))
            )
        )
        Nothing
    , SigTest
        "reject CoCApp with mismatched right coercion argument"
        sigTag
        ( ETLam
            ModeP
            (KCoFun natTy natTy KType)
            ( ELam
                ModeP
                TMultMany
                (TCApp (TVar n0) (CoRefl natTy))
                (ECast (EVar n0) (CoCApp (CoRefl (TVar n1)) (CoRefl natTy) (CoRefl boolTy)))
            )
        )
        Nothing
    , SigTest
        "accept CoCoArr with non-reflexive endpoints and body"
        sigTag
        ( ECast
            (ECoLam (TTm (EApp idE zeroE)) proZ (mkTag (TTm (EApp idE zeroE)) trueE))
            (CoCoArr (CoStep (EApp idE zeroE) zeroE) (CoRefl proZ) (CoCon n2 [CoStep (EApp idE zeroE) zeroE]))
        )
        (Just (TCoArr proZ proZ (tagTy proZ)))
    , SigTest
        "accept CoCoArr with almost-devoid CoVar Zero inside a type argument"
        sigTag
        ( ETLam
            ModeP
            (KCoFun natTy natTy KType)
            ( ELam
                ModeP
                TMultMany
                (TCoArr natTy natTy (TCApp (TVar n1) (CoVar n0)))
                (ECast (EVar n0) (CoCoArr (CoRefl natTy) (CoRefl natTy) (CoRefl (TCApp (TVar n2) (CoVar n0)))))
            )
        )
        ( Just
            ( TAll
                ModeP
                unmatchableTy
                (KCoFun natTy natTy KType)
                ( TArr
                    ModeP
                    unmatchableTy
                    TMultMany
                    (TCoArr natTy natTy (TCApp (TVar n1) (CoVar n0)))
                    ( TCoArr
                        natTy
                        natTy
                        (TCApp (TVar n1) (CoTrans (CoTrans (CoRefl natTy) (CoVar n0)) (CoSym (CoRefl natTy))))
                    )
                )
            )
        )
    , SigTest
        "reject CoCoArr with bare CoVar Zero in body coercion position"
        sigTag
        (ELam ModeP TMultMany (TCoArr natTy natTy natTy) (ECast (EVar n0) (CoCoArr (CoRefl natTy) (CoRefl natTy) (CoVar n0))))
        Nothing
    , SigTest
        "reject CoCoArr with CoVar Zero under CoCon in body coercion"
        sigTag
        (ELam ModeP TMultMany (TCoArr proZ proZ (tagTy proZ)) (ECast (EVar n0) (CoCoArr (CoRefl proZ) (CoRefl proZ) (CoCon n2 [CoVar n0]))))
        Nothing
    , SigTest
        "reject CoCoArr with CoVar Zero inside CoGRefl coercion argument (thesis 5.10.5.2)"
        sigTag
        (ELam ModeP TMultMany (TCoArr natTy natTy (tagTy proZ)) (ECast (EVar n0) (CoCoArr (CoRefl natTy) (CoRefl natTy) (CoCon n2 [CoGRefl proZ (CoVar n0)]))))
        Nothing
    , SigTest
        "reject CoCoArr whose left endpoint disagrees with scrutinee"
        sigTag
        (ELam ModeP TMultMany (TCoArr natTy natTy boolTy) (ECast (EVar n0) (CoCoArr (CoRefl natTy) (CoRefl proZ) (CoRefl boolTy))))
        Nothing
    , SigTest
        "accept heterogeneous CoCoArr on Nat ~ 'Z"
        sigTag
        (ELam ModeP TMultMany (TCoArr natTy proZ boolTy) (ECast (EVar n0) (CoCoArr (CoRefl natTy) (CoRefl proZ) (CoRefl boolTy))))
        (Just (TArr ModeP unmatchableTy TMultMany (TCoArr natTy proZ boolTy) (TCoArr natTy proZ boolTy)))
    , SigTest
        "accept KCast and RCoInstArr at KCoFun"
        sigCoFun
        ( ETLam
            ModeP
            (KCoFun proZ proZ KType)
            ( ETApp
                (ECastR (ETLam ModeP (KCoFun (TTm (EApp idE zeroE)) (TTm (EApp idE zeroE)) KType) trueE) rcoCoWrap)
                (TVar n0)
            )
        )
        (Just (TAll ModeP unmatchableTy (KCoFun proZ proZ KType) boolTy))
    , SigTest
        "accept SEx (KCoFun ...) constructor construction and case"
        sigCoFun
        ( ETLam
            ModeP
            (KCoFun proZ proZ KType)
            ( ELam
                ModeP
                TMultMany
                (TCApp (TVar n0) (CoRefl proZ))
                ( ECase
                    TMultMany
                    (ECon n13 n0 [proZ] [TagTyArr, TagTm] [TVar n1] [] [EVar n0])
                    boolTy
                    [ETLam ModeP (KCoFun proZ proZ KType) (ELam ModeP TMultMany (TCApp (TVar n0) (CoRefl proZ)) trueE)]
                )
            )
        )
        (Just (TAll ModeP unmatchableTy (KCoFun proZ proZ KType) (TArr ModeP unmatchableTy TMultMany (TCApp (TVar n0) (CoRefl proZ)) boolTy)))
    ]

slice9bItem2RCoTests :: [RCoTest]
slice9bItem2RCoTests =
    [ RCoTest
        "RCoSub CoCApp with distinct coercion arguments"
        (RCoAll ModeP unmatchableTy (KCoFun natTy natTy KType) (RCoSub (CoCApp (CoRefl (TVar n0)) (CoRefl natTy) (CoSym (CoRefl natTy)))))
        ( Just
            ( TAll ModeP unmatchableTy (KCoFun natTy natTy KType) (TCApp (TVar n0) (CoRefl natTy))
            , TAll ModeP unmatchableTy (KCoFun natTy natTy KType) (TCApp (TVar n0) (CoSym (CoRefl natTy)))
            )
        )
    , RCoTest
        "RCoSub CoCoArr with non-reflexive endpoints and body"
        (RCoSub (CoCoArr (CoStep (EApp idE zeroE) zeroE) (CoRefl proZ) (CoCon n2 [CoStep (EApp idE zeroE) zeroE])))
        ( Just
            ( TCoArr (TTm (EApp idE zeroE)) proZ (tagTy (TTm (EApp idE zeroE)))
            , TCoArr proZ proZ (tagTy proZ)
            )
        )
    , RCoTest
        "RCoSub CoCoArr with almost-devoid CoVar Zero in type argument (coerUnusedKind + devoidUnion)"
        (RCoAll ModeP unmatchableTy (KCoFun natTy natTy KType) (RCoSub (CoCoArr (CoRefl natTy) (CoRefl natTy) (CoRefl (TCApp (TVar n1) (CoVar n0))))))
        ( Just
            ( TAll ModeP unmatchableTy (KCoFun natTy natTy KType) (TCoArr natTy natTy (TCApp (TVar n1) (CoVar n0)))
            , TAll
                ModeP
                unmatchableTy
                (KCoFun natTy natTy KType)
                ( TCoArr
                    natTy
                    natTy
                    (TCApp (TVar n1) (CoTrans (CoTrans (CoRefl natTy) (CoVar n0)) (CoSym (CoRefl natTy))))
                )
            )
        )
    , RCoTest
        "reject RCoSub CoCoArr with CoVar Zero inside CoGRefl coercion argument"
        (RCoSub (CoCoArr (CoRefl natTy) (CoRefl natTy) (CoCon n2 [CoGRefl proZ (CoVar n0)])))
        Nothing
    ]

slice9bItem2RoleTests :: [RoleTest]
slice9bItem2RoleTests =
    [ RoleTest
        "infer least roles on sigCoFun (RKCoFun and RTCApp demand RNom)"
        sigCoFun
        [ []
        , []
        , [RPhant]
        , [RRep, RNom]
        , [RNom]
        , []
        , [RNom]
        , []
        , [RRep]
        , [RPhant]
        , []
        , []
        , [RNom]
        , [RNom]
        , [RNom, RNom]
        ]
    ]

slice9bItem2EvalTests :: [EvalTest]
slice9bItem2EvalTests =
    [ EvalTest
        "eval ECoApp on CoCoArr-cast lambda (SCastLam + SPushRCoApp + SCoBeta)"
        ( fieldE
            ( ECoApp
                ( ECast
                    (ECoLam (TTm (EApp idE zeroE)) proZ (mkTag (TTm (EApp idE zeroE)) trueE))
                    (CoCoArr (CoStep (EApp idE zeroE) zeroE) (CoRefl proZ) (CoCon n2 [CoStep (EApp idE zeroE) zeroE]))
                )
                (CoRefl proZ)
            )
        )
        trueE
    ]

-- | Slice 9b item 3 tests: heterogeneous binders, KCo, CoKindDom, CoAllD/RCoAllD, and DevoidKCo controls.
slice9bItem3SigTests :: [SigTest]
slice9bItem3SigTests =
    [ SigTest
        "accept heterogeneous SEq constructor slot in WfSig"
        (sigTag ++ [MkDecl [KType, natK] [MkCon [SEq (MkEqn (TVar n1) (TVar n0))]]])
        (ETLam ModeP KType (ETLam ModeP natK (ECoLam (TVar n1) (TVar n0) (ECon n12 n0 [TVar n2, TVar n1] [TagCo] [] [RANom (CoVar n0)] []))))
        (Just (TAll ModeP unmatchableTy KType (TAll ModeP unmatchableTy natK (TCoArr (TVar n1) (TVar n0) (tConApp n12 [TVar n2, TVar n1])))))
    , SigTest
        "accept CoAllD ModeP changing outer matchability flag via CoStep"
        sigTag
        ( ELam
            ModeP
            TMultMany
            (TAll ModeP (TTm flagRedex) KType (TVar n0))
            (ECast (EVar n0) (CoAllD ModeP (CoStep flagRedex (EMatch Unmatchable)) (KCoRefl KType) (CoRefl (TVar n0))))
        )
        (Just (TArr ModeP unmatchableTy TMultMany (TAll ModeP (TTm flagRedex) KType (TVar n0)) (TAll ModeP unmatchableTy KType (TVar n0))))
    , SigTest
        "accept CoAllD ModeP over KCoCoFun with DevoidKCo"
        sigTag
        ( ELam
            ModeP
            TMultMany
            (TAll ModeP unmatchableTy (KCoFun (TTm (EApp idE zeroE)) proZ KType) boolTy)
            (ECast (EVar n0) (CoAllD ModeP (CoRefl unmatchableTy) (KCoCoFun (CoStep (EApp idE zeroE) zeroE) (CoRefl proZ) (KCoRefl KType)) (CoRefl boolTy)))
        )
        ( Just
            ( TArr
                ModeP
                unmatchableTy
                TMultMany
                (TAll ModeP unmatchableTy (KCoFun (TTm (EApp idE zeroE)) proZ KType) boolTy)
                (TAll ModeP unmatchableTy (KCoFun proZ proZ KType) boolTy)
            )
        )
    , SigTest
        "reject KCoCoFun with masked CoVar Zero inside KCoTy (DevoidKCo)"
        sigTag
        ( ELam
            ModeP
            TMultMany
            (TAll ModeP unmatchableTy (KCoFun natTy natTy (KFun matchableTy (KTy natTy) KType)) boolTy)
            ( ECast
                (EVar n0)
                ( CoAllD
                    ModeP
                    (CoRefl unmatchableTy)
                    (KCoCoFun (CoRefl natTy) (CoRefl natTy) (KCoFunK (CoRefl matchableTy) (KCoTy (CoVar n0)) (KCoRefl KType)))
                    (CoRefl boolTy)
                )
            )
        )
        Nothing
    , SigTest
        "reject CoCoArr with masked CoVar Zero inside CoGReflFun KCo argument (DevoidKCo)"
        sigTag
        ( ELam
            ModeP
            TMultMany
            (TCoArr natTy natTy (TAll ModeP unmatchableTy (KFun matchableTy (KTy natTy) KType) boolTy))
            ( ECast
                (EVar n0)
                ( CoCoArr
                    (CoRefl natTy)
                    (CoRefl natTy)
                    (CoAllD ModeP (CoRefl unmatchableTy) (KCoFunK (CoRefl matchableTy) (KCoTy (CoVar n0)) (KCoRefl KType)) (CoRefl boolTy))
                )
            )
        )
        Nothing
    , SigTest
        "reject CoAllD ModeP with mismatched kind tags (KType vs KTy)"
        sigTag
        ( ELam
            ModeP
            TMultMany
            (TAll ModeP unmatchableTy KType boolTy)
            (ECast (EVar n0) (CoAllD ModeP (CoRefl unmatchableTy) (KCoTy (CoRefl natTy)) (CoRefl boolTy)))
        )
        Nothing
    ]
  where
    n12 = Succ n11
    flagRedex = EApp (ELam ModeP TMultMany TMatchability (EVar n0)) (EMatch Unmatchable)

slice9bItem3RCoTests :: [RCoTest]
slice9bItem3RCoTests =
    [ RCoTest
        "RCoAllD ModeP with non-reflexive index kind KCoTy and newtype body"
        (RCoAllD ModeP (CoRefl unmatchableTy) (KCoTy (CoCon n2 [CoStep (EApp idE zeroE) zeroE])) (RCoNew n7 []))
        ( Just
            ( TAll ModeP unmatchableTy (KTy (tagTy (TTm (EApp idE zeroE)))) ageTy
            , TAll ModeP unmatchableTy (KTy (tagTy proZ)) natTy
            )
        )
    , RCoTest
        "CoKindDom projects index equality from KCoTy"
        (RCoSub (CoKindDom (KCoTy (CoCon n2 [CoStep (EApp idE zeroE) zeroE]))))
        (Just (tagTy (TTm (EApp idE zeroE)), tagTy proZ))
    , RCoTest
        "heterogeneous CoApp across changed index-domain function kind"
        ( let kco = KCoFunK (CoRefl matchableTy) (KCoTy (CoCon n2 [CoStep (EApp idE zeroE) zeroE])) (KCoRefl KType)
              tagCo = CoCon n2 [CoStep (EApp idE zeroE) zeroE]
              fKind = KFun matchableTy (KTy (tagTy (TTm (EApp idE zeroE)))) KType
              tWitness = TPro n2 n0 [TTm (EApp idE zeroE)] [TPro n1 n0 [] []]
           in RCoAll
                ModeP
                unmatchableTy
                fKind
                (RCoSub (CoApp (CoGReflFun (TVar n0) kco) (CoGRefl tWitness tagCo)))
        )
        ( let kco = KCoFunK (CoRefl matchableTy) (KCoTy (CoCon n2 [CoStep (EApp idE zeroE) zeroE])) (KCoRefl KType)
              tagCo = CoCon n2 [CoStep (EApp idE zeroE) zeroE]
              fKind = KFun matchableTy (KTy (tagTy (TTm (EApp idE zeroE)))) KType
              tWitness = TPro n2 n0 [TTm (EApp idE zeroE)] [TPro n1 n0 [] []]
           in Just
                ( TAll ModeP unmatchableTy fKind (TApp (TVar n0) tWitness)
                , TAll ModeP unmatchableTy fKind (TApp (TCast (TVar n0) kco) (TTm (ECast (mkTag (TTm (EApp idE zeroE)) trueE) tagCo)))
                )
        )
    , RCoTest
        "reject RCoAllD ModeP with non-Matchability matchability coercion"
        (RCoAllD ModeP (CoRefl natTy) (KCoRefl KType) (RCoRefl boolTy))
        Nothing
    ]

-- | Slice 9b item 4 tests: CoLam, CoLamR, CoTLam, CoCoLam, CoFix, CoLet, CoAbsurd, and negative controls.
slice9bItem4SigTests :: [SigTest]
slice9bItem4SigTests =
    [ SigTest
        "accept CoAbsurd with non-reflexive result coercion under apart nominal assumption"
        sigTag
        ( ECoLam
            natTy
            boolTy
            ( ELam
                ModeP
                TMultMany
                (TCoArr (TTm (EAbsurd (tagTy (TTm (EApp idE zeroE))) (CoVar n0))) natTy boolTy)
                ( ECast
                    (EVar n0)
                    (CoCoArr (CoAbsurd tagStepCo (CoVar n1) (CoVar n1)) (CoRefl natTy) (CoRefl boolTy))
                )
            )
        )
        ( Just
            ( TCoArr
                natTy
                boolTy
                ( TArr
                    ModeP
                    unmatchableTy
                    TMultMany
                    (TCoArr (TTm (EAbsurd (tagTy (TTm (EApp idE zeroE))) (CoVar n0))) natTy boolTy)
                    (TCoArr (TTm (EAbsurd (tagTy proZ) (CoVar n0))) natTy boolTy)
                )
            )
        )
    , SigTest
        "accept CoCoLam with heterogeneous endpoints and CoVar body cast via adjustCoLamBody"
        sigTag
        ( ELam
            ModeP
            TMultMany
            ( TCoArr
                (TTm (ECoLam (tagTy (TTm (EApp idE zeroE))) (tagTy proZ) (ELam ModeP TMultMany (tagTy (TTm (EApp idE zeroE))) (ECast (EVar n0) (CoVar n1)))))
                natTy
                boolTy
            )
            ( ECast
                (EVar n0)
                ( CoCoArr
                    ( CoCoLam
                        tagStepCo
                        (CoRefl (tagTy proZ))
                        (CoRefl (TTm (ELam ModeP TMultMany (tagTy (TTm (EApp idE zeroE))) (ECast (EVar n0) (CoVar n1)))))
                    )
                    (CoRefl natTy)
                    (CoRefl boolTy)
                )
            )
        )
        ( let lhsE = ECoLam (tagTy (TTm (EApp idE zeroE))) (tagTy proZ) (ELam ModeP TMultMany (tagTy (TTm (EApp idE zeroE))) (ECast (EVar n0) (CoVar n1)))
              rhsE =
                ECoLam
                    (tagTy proZ)
                    (tagTy proZ)
                    (adjustCoLamBody tagStepCo (CoRefl (tagTy proZ)) (ELam ModeP TMultMany (tagTy (TTm (EApp idE zeroE))) (ECast (EVar n0) (CoVar n1))))
           in Just (TArr ModeP unmatchableTy TMultMany (TCoArr (TTm lhsE) natTy boolTy) (TCoArr (TTm rhsE) natTy boolTy))
        )
    , SigTest
        "reject CoAbsurd with non-apart witness endpoints"
        sigTag
        ( ECoLam
            natTy
            natTy
            ( ELam
                ModeP
                TMultMany
                (TCoArr (TTm (EAbsurd natTy (CoVar n0))) natTy boolTy)
                ( ECast
                    (EVar n0)
                    (CoCoArr (CoAbsurd (CoRefl natTy) (CoVar n1) (CoVar n1)) (CoRefl natTy) (CoRefl boolTy))
                )
            )
        )
        Nothing
    ]

slice9bItem4RCoTests :: [RCoTest]
slice9bItem4RCoTests =
    [ RCoTest
        "CoLam ModeP with non-reflexive domain coercion adjusts body via adjustLamBody"
        (RCoSub (CoLam ModeP TMultMany tagStepCo (CoRefl (TVar n0))))
        ( Just
            ( TTm (ELam ModeP TMultMany (tagTy (TTm (EApp idE zeroE))) (EVar n0))
            , TTm (ELam ModeP TMultMany (tagTy proZ) (adjustLamBody tagStepCo (EVar n0)))
            )
        )
    , RCoTest
        "CoLamR ModeP Required with dependent body type Tag (TVar 0)"
        (RCoSub (CoLamR ModeP Required Required TMultMany (CoRefl natTy) (CoRefl (reflect (mkTag (TVar n0) trueE)))))
        ( Just
            ( TTm (ELamR ModeP Required TMultMany natTy (mkTag (TVar n0) trueE))
            , TTm (ELamR ModeP Required TMultMany natTy (adjustLamBody (CoRefl natTy) (mkTag (TVar n0) trueE)))
            )
        )
    , RCoTest
        "CoLamR ModeP Specified/Inferred with non-reflexive domain coercion"
        (RCoSub (CoLamR ModeP Specified Inferred TMultMany tagStepCo (CoRefl (TVar n0))))
        ( Just
            ( TTm (ELamR ModeP Specified TMultMany (tagTy (TTm (EApp idE zeroE))) (EVar n0))
            , TTm (ELamR ModeP Inferred TMultMany (tagTy proZ) (adjustLamBody tagStepCo (EVar n0)))
            )
        )
    , RCoTest
        "CoTLam ModeP with KCoRefl keeps right body definitionally unchanged"
        (RCoSub (CoTLam ModeP (KCoRefl KType) (CoRefl (TTm (ELam ModeP TMultMany (TVar n0) (EVar n0))))))
        ( Just
            ( TTm (ETLam ModeP KType (ELam ModeP TMultMany (TVar n0) (EVar n0)))
            , TTm (ETLam ModeP KType (ELam ModeP TMultMany (TVar n0) (EVar n0)))
            )
        )
    , RCoTest
        "CoTLam ModeP with non-reflexive KCoFunK adjusts body via adjustTLamBody"
        ( let kco = KCoFunK (CoRefl matchableTy) (KCoTy tagStepCo) (KCoRefl KType)
              tWitness = TPro n2 n0 [TTm (EApp idE zeroE)] [TPro n1 n0 [] []]
              bodyE = ELam ModeP TMultMany (TApp (TVar n0) tWitness) (EVar n0)
           in RCoSub (CoTLam ModeP kco (CoRefl (TTm bodyE)))
        )
        ( let kco = KCoFunK (CoRefl matchableTy) (KCoTy tagStepCo) (KCoRefl KType)
              fKind1 = KFun matchableTy (KTy (tagTy (TTm (EApp idE zeroE)))) KType
              fKind2 = KFun matchableTy (KTy (tagTy proZ)) KType
              tWitness = TPro n2 n0 [TTm (EApp idE zeroE)] [TPro n1 n0 [] []]
              bodyE = ELam ModeP TMultMany (TApp (TVar n0) tWitness) (EVar n0)
           in Just
                ( TTm (ETLam ModeP fKind1 bodyE)
                , TTm (ETLam ModeP fKind2 (adjustTLamBody fKind1 kco bodyE))
                )
        )
    , RCoTest
        "CoCoLam with heterogeneous endpoints (id Z ~ Z vs Nat ~ Nat) and non-reflexive step body"
        (RCoSub (CoCoLam (CoStep (EApp idE zeroE) zeroE) (CoRefl natTy) (CoStep (EApp idE zeroE) zeroE)))
        ( Just
            ( TTm (ECoLam (TTm (EApp idE zeroE)) natTy (EApp idE zeroE))
            , TTm (ECoLam proZ natTy zeroE)
            )
        )
    , RCoTest
        "CoFix with non-reflexive domain coercion casts body via adjustFixBody"
        (RCoSub (CoFix tagStepCo (CoRefl (TVar n0))))
        ( Just
            ( TTm (EFix (tagTy (TTm (EApp idE zeroE))) (EVar n0))
            , TTm (EFix (tagTy proZ) (adjustFixBody tagStepCo (EVar n0)))
            )
        )
    , RCoTest
        "CoLet with non-reflexive binder type and heterogeneous stepping RHS"
        ( let t0 = tagTy (TTm (EApp idE zeroE))
              v0 = mkTag (TTm (EApp idE zeroE)) trueE
              rhsStep = CoTrans (CoStep (EApp (ELam ModeP TMultMany t0 (EVar n0)) v0) v0) (CoGRefl (reflect v0) tagStepCo)
           in RCoSub (CoLet TMultMany tagStepCo rhsStep (CoRefl (TVar n0)))
        )
        ( let t0 = tagTy (TTm (EApp idE zeroE))
              v0 = mkTag (TTm (EApp idE zeroE)) trueE
           in Just
                ( TTm (ELet TMultMany t0 (EApp (ELam ModeP TMultMany t0 (EVar n0)) v0) (EVar n0))
                , TTm (ELet TMultMany (tagTy proZ) (ECast v0 tagStepCo) (adjustLamBody tagStepCo (EVar n0)))
                )
        )
    , RCoTest
        "reject CoLam ModeP violating FreshTy Zero on body result type"
        (RCoSub (CoLam ModeP TMultMany (CoRefl natTy) (CoRefl (TTm (mkTag (TVar n0) trueE)))))
        Nothing
    , RCoTest
        "reject CoLamR ModeP with incompatible Required/Specified visibility"
        (RCoSub (CoLamR ModeP Required Specified TMultMany (CoRefl natTy) (CoRefl (TVar n0))))
        Nothing
    , RCoTest
        "reject CoTLam ModeP with invalid non-KType KCoTy"
        (RCoSub (CoTLam ModeP (KCoTy (CoStep (EApp idE zeroE) zeroE)) (CoRefl proZ)))
        Nothing
    , RCoTest
        "reject CoTLam ModeP using erased KTy binder as runtime EVar Zero"
        (RCoSub (CoTLam ModeP (KCoRefl natK) (CoRefl (TVar n0))))
        Nothing
    , RCoTest
        "reject CoCoLam violating DevoidCo with direct CoVar Zero"
        (RCoSub (CoCoLam (CoRefl natTy) (CoRefl natTy) (CoVar n0)))
        Nothing
    , RCoTest
        "reject CoCoLam violating DevoidCo with CoVar Zero inside CoAbsurd"
        (RCoSub (CoCoLam (CoRefl natTy) (CoRefl boolTy) (CoAbsurd (CoRefl natTy) (CoVar n0) (CoVar n0))))
        Nothing
    , RCoTest
        "reject CoFix with body type mismatched to binder type"
        (RCoSub (CoFix (CoRefl natTy) (CoRefl (TTm trueE))))
        Nothing
    , RCoTest
        "reject CoLet with RHS type mismatched to binder type"
        (RCoSub (CoLet TMultMany (CoRefl natTy) (CoRefl (TTm trueE)) (CoRefl (TVar n0))))
        Nothing
    , RCoTest
        "reject CoLet violating FreshTy Zero on body result type"
        (RCoSub (CoLet TMultMany (CoRefl natTy) (CoRefl proZ) (CoRefl (TTm (mkTag (TVar n0) trueE)))))
        Nothing
    , RCoTest
        "reject CoAbsurd when witness endpoints are not apart"
        (RCoSub (CoAbsurd (CoRefl natTy) (CoRefl natTy) (CoRefl natTy)))
        Nothing
    ]

runSigTest :: SigTest -> IO Bool
runSigTest (SigTest name sig e expected) = do
    let actual = kernelType sig e
        ok = actual == expected
    putStrLn ((if ok then "PASS " else "FAIL ") ++ "dep " ++ name ++ ": " ++ maybe "untypable" show actual)
    pure ok

-- | The type that the kernel gives a closed expression in a signature (forcing derivations).
kernelType :: Sig -> Expr -> Maybe Ty
kernelType sig e = case checkClosed sig e of
    Just (Checked ws a d) -> wfSigSize ws `seq` derivSize d `seq` Just a
    Nothing -> Nothing

runTyTest :: TyTest -> IO Bool
runTyTest (TyTest name e expected) = do
    let actual = kernelType sigTag e
        ok = actual == expected
    putStrLn ((if ok then "PASS " else "FAIL ") ++ "dep " ++ name ++ ": " ++ maybe "untypable" show actual)
    pure ok

{- | An evaluation test: a name, a closed expression and its expected value.
The push of a cast into a constructor leaves a cast on each field, so the
tests of a @Tag@ value evaluate its field ('fieldE'); the type of the
result gives its index.
-}
data EvalTest = EvalTest String Expr Expr

evalTests :: [EvalTest]
evalTests =
    [ EvalTest
        "a matchability case can return an unboxed integer"
        (ECaseMatch (EMatch Matchable) (TPrim PInt) (ELit (intLit (-7))) (ELit (intLit 8)))
        (ELit (intLit (-7)))
    , EvalTest "strict matchability case selects the M arm" (ECaseMatch (EMatch Matchable) boolTy trueE falseE) trueE
    , EvalTest "strict matchability case selects the U arm" (ECaseMatch (EMatch Unmatchable) boolTy trueE falseE) falseE
    , EvalTest "a casted matchability value selects the U arm" (ECaseMatch (ECastR (EMatch Unmatchable) (RCoRefl TMatchability)) boolTy trueE falseE) falseE
    , EvalTest "ordinary case returns a Word# from the selected constructor" (ECase TMultMany falseE (TPrim PWord) [ELit (wordLit 1), ELit (wordLit 17)]) (ELit (wordLit 17))
    , EvalTest "a strict DEFAULT preserves floating negative zero" (ECaseLit (ELit (doubleBits 0x8000000000000000)) (TPrim PDouble) [] [] (EVar n0)) (ELit (doubleBits 0x8000000000000000))
    , EvalTest "a strict DEFAULT preserves subnormal and NaN bits" (ECaseLit (ELit (floatBits 0x7fc00001)) (TPrim PFloat) [] [] (EVar n0)) (ELit (floatBits 0x7fc00001))
    , EvalTest "32-bit machine Int addition wraps at the signed upper bound"
        (EIntAdd Int32Bits (ELit (intLit 2147483647)) (ELit (intLit 1)))
        (ELit (intLit (-2147483648)))
    , EvalTest "machine Int addition demands both operands through representational casts"
        (EIntAdd Int64Bits (ECastR (ELit (intLit 20)) (RCoRefl (TPrim PInt))) (ECastR (ELit (intLit 22)) (RCoRefl (TPrim PInt))))
        (ELit (intLit 42))
    , EvalTest "large unsigned case preserves the bound Word# field" (ECaseLit (ELit (wordLit 4294967295)) (TPrim PWord) [wordLit 1, wordLit 4294967295] [ELit (wordLit 0), EVar n0] (ELit (wordLit 2))) (ELit (wordLit 4294967295))
    , EvalTest "strict primitive case selects the signed negative key" (ECaseLit (ELit (intLit (-7))) boolTy [intLit (-7), intLit 7] [trueE, falseE] falseE) trueE
    , EvalTest "strict primitive case returns the observed default integer" (ECaseLit (ELit (intLit 12)) (TPrim PInt) [intLit (-7), intLit 7] [ELit (intLit 1), ELit (intLit 2)] (EVar n0)) (ELit (intLit 12))
    , EvalTest "a literal branch can return its unboxed case binder" (ECaseLit (ELit (charLit 'λ')) (TPrim PChar) [charLit 'x', charLit 'λ'] [ELit (charLit 'a'), EVar n0] (ELit (charLit 'b'))) (ELit (charLit 'λ'))
    , EvalTest "strict primitive case observes a cast character" (ECaseLit (ECastR (ELit (charLit 'λ')) (RCoRefl (TPrim PChar))) boolTy [charLit 'λ'] [trueE] falseE) trueE
    , EvalTest "strict primitive case computes its scrutinee" (ECaseLit (EApp (ELam ModeP TMultMany boolTy (ELit (intLit (-7)))) falseE) boolTy [intLit (-7)] [trueE] falseE) trueE
    , EvalTest "a lifted application returns the exact signed literal" (EApp (ELam ModeP TMultMany boolTy (ELit (intLit (-7)))) trueE) (ELit (intLit (-7)))
    , EvalTest "erasure preserves a non-ASCII character literal" (EApp (ELam ModeP TMultMany boolTy (ELit (charLit 'λ'))) falseE) (ELit (charLit 'λ'))
    , EvalTest "eval the field of tag Z" (fieldE (EApp tagE zeroE)) trueE
    , EvalTest "open a closure and apply it to the hidden type's identity" openClosureE trueE
    , EvalTest "eval the field of tag (S Z)" (fieldE (EApp tagE (succE zeroE))) falseE
    , EvalTest "eval the field of tagSucc Z" (fieldE (EApp tagSuccE zeroE)) falseE
    , EvalTest "eval the field of twice (S (S Z))" (fieldE (EApp twiceE (succE (succE zeroE)))) falseE
    , EvalTest "eval the field of twice Z" (fieldE (EApp twiceE zeroE)) trueE
    , EvalTest "eval the field of tag (id Z)" (fieldE (EApp tagE (EApp idE zeroE))) trueE
    , EvalTest "eval the field of tagDouble Z" (fieldE (EApp tagDoubleE zeroE)) trueE
    , EvalTest "eval the field of tagDouble (S Z)" (fieldE (EApp tagDoubleE (succE zeroE))) falseE
    , EvalTest "eval the field of useF double" (fieldE (EApp useFE doubleE)) trueE
    , EvalTest "eval the field of useF succ" (fieldE (EApp useFE (ELam ModeP TMultMany natTy (succE (EVar n0))))) falseE
    , EvalTest "eval headV of a vector" (EApp (ETApp (ETApp headVE boolTy) proZ) oneE) trueE
    , EvalTest
        "eval headV of a cast vector (the push into a GADT constructor)"
        (EApp (ETApp (ETApp headVE boolTy) proZ) (ECast oneE (CoRefl (vecTy boolTy (proS proZ)))))
        trueE
    , EvalTest "eval isNil of tailV of a vector" (isNilE (EApp (ETApp (ETApp tailVE boolTy) proZ) oneE)) trueE
    , EvalTest
        "eval the field of a cast by a congruence into a call (the push)"
        (fieldE (ECast (mkTag (TTm (EApp idE zeroE)) trueE) (CoCon n2 [CoCall idE [CoRefl proZ]])))
        trueE
    , EvalTest "eval double (S Z)" (EApp doubleE (succE zeroE)) (succE (succE (EApp doubleE zeroE)))
    , EvalTest "eval unbox a box" unboxE trueE
    , EvalTest "eval a match on a constructor with a type binder after a field" (unIxE mkIxE) trueE
    , EvalTest
        "eval a match on a cast constructor with a type binder after a field (the push)"
        (unIxE (ECast mkIxE (CoRefl (TCon n5))))
        trueE
    , EvalTest "eval a match on an equation over a retained field" (unLtE ltE) trueE
    , EvalTest
        "eval a match on a cast equation over a retained field (the push)"
        (unLtE (ECast ltE (CoRefl (cmpTy (proS proZ)))))
        trueE
    , EvalTest
        "eval unbox a cast box (the push into an interleaved constructor)"
        (ECase TMultMany (ECast boxE (CoRefl (boxTy (proS proZ)))) boolTy [ETLam ModeP natK (ELam ModeP TMultMany natTy (ECoLam (proS proZ) (proS (TVar n1)) (ELam ModeP TMultMany boolTy (EVar n0))))])
        trueE
    , EvalTest "eval newtype wrap is a CRVNew value" (mkAgeE zeroE) (mkAgeE zeroE)
    , EvalTest "eval unwrap of wrapped Age Z" (unAgeE (mkAgeE zeroE)) zeroE
    , EvalTest "eval isZero of unwrap of wrapped Age (S Z)" (isZeroE (unAgeE (mkAgeE (succE zeroE)))) falseE
    , EvalTest "eval pred of unwrap of wrapped Age (S Z) (RCoField push)" (isZeroE (predE (unAgeE (mkAgeE (succE zeroE))))) trueE
    , EvalTest "eval coerced function incAge on MkAge Z (SPushRApp)" (isZeroE (predE (unAgeE (EApp incAgeE (mkAgeE zeroE))))) trueE
    , EvalTest "eval coerced Endo Age -> Endo Nat applied to Z" (isZeroE (predE (EApp endoIncNatE zeroE))) trueE
    , EvalTest "eval coerced dependent function tagWE Z (SPushRAppR)" (fieldE (ECastR (EApp tagWE zeroE) (RCoNew n9 [proZ]))) trueE
    , EvalTest "eval coerced dependent function tagWE (S Z) (SPushRAppR)" (fieldE (ECastR (EApp tagWE (succE zeroE)) (RCoNew n9 [proS proZ]))) falseE
    , EvalTest "eval coerced polymorphic function polyAgeE (SPushRTApp)" (unAgeE (EApp (ETApp polyAgeE boolTy) trueE)) zeroE
    , EvalTest
        "eval coerced term-kinded universal lambda (SPushRTAppK + CoAllDom + RCoInstK)"
        (fieldE (ECastR (ETApp (ECastR (ETLam ModeP natK (mkTag (TVar n0) trueE)) (RCoAll ModeP unmatchableTy natK (RCoSym (RCoNew n9 [TVar n0])))) proZ) (RCoNew n9 [proZ])))
        trueE
    , EvalTest "eval coerced coercion lambda coFunCastE (SPushRCoApp)" (ECoApp coFunCastE (CoRefl proZ)) zeroE
    , EvalTest "eval phantom cast Tag Z -> Tag (S Z) (SPushRCon)" (fieldE (ECastR (mkTag proZ trueE) (RCoCon n2 [RAPhant proZ (proS proZ)]))) trueE
    , EvalTest "eval headV of coerced Vec Age (S Z) -> Vec Nat (S Z) (SPushRCon + CoFieldR + RCoField)" (EApp (ETApp (ETApp headVE natTy) proZ) oneAgeToNatE) zeroE
    , EvalTest "eval isNil of tailV of coerced Vec Age (S Z) -> Vec Nat (S Z)" (isNilAtE natTy (EApp (ETApp (ETApp tailVE natTy) proZ) oneAgeToNatE)) trueE
    , EvalTest "eval recursive newtype self-application (Rec)" (EApp (ECastR constRecE (RCoNew n10 [])) constRecE) trueE
    , EvalTest "eval nominal cast around representational newtype value (SCastNomR)" (fieldE nomAroundRepTagWE) trueE
    , EvalTest "eval nominal cast around representational lambda value (SCastNomR)" (isZeroE (predE (unAgeE (EApp (ECast incAgeE (CoRefl (TArr ModeP unmatchableTy TMultMany ageTy ageTy))) (mkAgeE zeroE))))) trueE
    , EvalTest "eval field of ageStepTagE (CoStep through ECastR)" (fieldE ageStepTagE) trueE
    , EvalTest
        "eval RCoPiD ModeP with a nominal domain step (SPushRAppR, RCoFunDom, RCoFunInst)"
        (fieldE (EApp (ECastR (ELamR ModeP Required TMultMany (tagTy (TTm (EApp idE zeroE))) (EVar n0)) (RCoPiD ModeP Required Specified (CoRefl TMultMany) tagStepCo (RCoSub tagStepCo))) (mkTag proZ trueE)))
        trueE
    , EvalTest
        "eval a dependent result cast with a nominal reflexive domain"
        (fieldE (ECastR (EApp (ECastR tagE (RCoPiD ModeP Required Inferred (CoRefl TMultMany) (CoRefl natTy) (RCoSym (RCoNew n9 [TVar n0])))) zeroE) (RCoNew n9 [TTm (ECast zeroE (CoSym (CoRefl natTy)))])))
        trueE
    , EvalTest
        "eval CoPiD ModeP nominal step domain cast applied to Tag Z (SCastNomR + SPushRAppR)"
        ( EApp
            ( ECast
                (ELamR ModeP Required TMultMany (tagTy (TTm (EApp idE zeroE))) trueE)
                (CoPiD ModeP Required Required (CoRefl TMultMany) (CoCon n2 [CoStep (EApp idE zeroE) zeroE]) (CoRefl boolTy))
            )
            (mkTag proZ falseE)
        )
        trueE
    , EvalTest
        "eval nested same-datatype ECastR over constructor fuses before SPushRCon (SCastRTrans)"
        (fieldE (ECastR (ECastR (mkTag proZ trueE) (RCoCon n2 [RAPhant proZ (proS proZ)])) (RCoCon n2 [RAPhant (proS proZ) proZ])))
        trueE
    , EvalTest
        "eval nested nominal ECast over constructor fuses before SPush (SCastTrans)"
        (fieldE (ECast (ECast (mkTag (TTm (EApp idE zeroE)) trueE) (CoCon n2 [CoStep (EApp idE zeroE) zeroE])) (CoRefl (tagTy proZ))))
        trueE
    , EvalTest
        "eval outer nominal ECast over same-datatype ECastR fuses before push (SCastNomR)"
        (fieldE (ECast (ECastR (mkTag proZ trueE) (RCoCon n2 [RAPhant proZ (proS proZ)])) (CoRefl (tagTy (proS proZ)))))
        trueE
    , EvalTest
        "eval outer ECastR over nominal ECast fuses before push (SCastRNom)"
        (fieldE (ECastR (ECast (mkTag (TTm (EApp idE zeroE)) trueE) (CoCon n2 [CoStep (EApp idE zeroE) zeroE])) (RCoCon n2 [RAPhant proZ (proS proZ)])))
        trueE
    ]

-- | The number of steps in a reduction trace.
starLength :: Star r a b -> Int
starLength StarRefl = 0
starLength (StarStep _ ss) = 1 + starLength ss

{- | Type check and evaluate a closed expression to a value, forcing its
derivations and verifying both forward and converse multi-step type erasure
('eraseSteps', 'reflectSteps', and 'evalRTerm').
-}
evalClosed :: Sig -> Expr -> Either String (Expr, Ty, Int, Int)
evalClosed sig e = case checkClosed sig e of
    Nothing -> Left "untypable"
    Just (Checked ws a d) ->
        wfSigSize ws `seq` derivSize d `seq` case eval sig ws n100 e d of
            OutOfFuel _ ss _ -> Left ("out of fuel after " ++ show (starLength ss) ++ " steps")
            Evaluated v ss _ dv ->
                derivSize dv `seq`
                    let rss = eraseSteps sig ws e d ss
                        rsteps = starLength rss
                     in case reflectSteps sig ws e d rss of
                            ReflectSteps _ ssRefl Refl ->
                                starLength ssRefl `seq` case evalRTerm n100 (eraseTerm e) of
                                    Just rv | rv == eraseTerm v -> rsteps `seq` Right (v, a, starLength ss, rsteps)
                                    Just rv -> Left ("erased evaluator mismatch: got " ++ show rv ++ ", expected " ++ show (eraseTerm v))
                                    Nothing -> Left "erased evaluator out of fuel"
  where
    n100 = iterate Succ Zero !! 100

runEvalSigTest :: Sig -> EvalTest -> IO Bool
runEvalSigTest sig (EvalTest name e expected) = do
    let (ok, shown) = case evalClosed sig e of
            Left err -> (False, err)
            Right (v, a, steps, rsteps) ->
                (v == expected, show v ++ " : " ++ show a ++ " after " ++ show steps ++ " steps (" ++ show rsteps ++ " erased)")
    putStrLn ((if ok then "PASS " else "FAIL ") ++ "dep " ++ name ++ ": " ++ shown)
    pure ok

runEvalTest :: EvalTest -> IO Bool
runEvalTest = runEvalSigTest sigTag

-- | Check that cast-only reductions erase to zero runtime steps.
eraseZeroTests :: [(String, Expr)]
eraseZeroTests =
    [ ("retained case congruence cast takes zero runtime steps", refinedSuccessor)
    , ("Pico case congruence cast takes zero runtime steps", nullaryCaseCast)
    , ("newtype wrap/unwrap erases to 0 steps", unAgeE (mkAgeE zeroE))
    , ("phantom cast Tag Z -> Tag (S Z) erases to 0 steps", ECastR (mkTag proZ trueE) (RCoCon n2 [RAPhant proZ (proS proZ)]))
    , ("coerced Vec Age -> Vec Nat erases to 0 steps", oneAgeToNatE)
    , ("nominal cast around newtype value erases to 0 steps", ECast (mkAgeE zeroE) (CoRefl ageTy))
    , ("nominal cast on lambda downgrades via SCastLam in 0 erased steps", ECast (ELam ModeP TMultMany natTy (EVar n0)) (CoRefl (TArr ModeP unmatchableTy TMultMany natTy natTy)))
    ]

runEraseZeroSigTest :: Sig -> (String, Expr) -> IO Bool
runEraseZeroSigTest sig (name, e) = do
    let (ok, shown) = case evalClosed sig e of
            Left err -> (False, err)
            Right (_, _, steps, rsteps) ->
                (steps > 0 && rsteps == 0, show steps ++ " typed steps -> " ++ show rsteps ++ " erased steps")
    putStrLn ((if ok then "PASS " else "FAIL ") ++ "dep " ++ name ++ ": " ++ shown)
    pure ok

runEraseZeroTest :: (String, Expr) -> IO Bool
runEraseZeroTest = runEraseZeroSigTest sigTag

-- | A role-inference test: a name, a signature, and the expected least role table.
data RoleTest = RoleTest String Sig RoleTable

-- | Signature with mutually recursive newtypes and a phantom loop newtype.
sigMutNew :: Sig
sigMutNew =
    sigTag
        ++ [ MkNewDecl [KType] (tConApp n13 [TVar n0])
           , MkNewDecl [KType] (vecTy (TVar n0) proZ)
           , MkNewDecl [KType] (tConApp n14 [TVar n0])
           ]
  where
    n13 = Succ (Succ n11)
    n14 = Succ n13

roleTests :: [RoleTest]
roleTests =
    [ RoleTest
        "infer least roles on sigTag"
        sigTag
        [ []
        , []
        , [RPhant]
        , [RRep, RNom]
        , [RNom]
        , []
        , [RNom]
        , []
        , [RRep]
        , [RPhant]
        , []
        , []
        ]
    , RoleTest
        "infer least roles on mutually recursive and looping newtypes"
        sigMutNew
        [ []
        , []
        , [RPhant]
        , [RRep, RNom]
        , [RNom]
        , []
        , [RNom]
        , []
        , [RRep]
        , [RPhant]
        , []
        , []
        , [RRep]
        , [RRep]
        , [RPhant]
        ]
    , RoleTest
        "infer least roles on sigTypeEq (TyEq/TB/TyBox are nominal)"
        sigTypeEq
        [ []
        , []
        , [RPhant]
        , [RRep, RNom]
        , [RNom]
        , []
        , [RNom]
        , []
        , [RRep]
        , [RPhant]
        , []
        , []
        , [RNom, RNom]
        , [RNom]
        , [RNom]
        ]
    , RoleTest
        "infer least roles on sigSlice6b (RoleKinds, RSEx, open RSField)"
        sigSlice6b
        [ []
        , []
        , [RPhant]
        , [RRep, RNom]
        , [RNom]
        , []
        , [RNom]
        , []
        , [RRep]
        , [RPhant]
        , []
        , []
        , [RNom, RNom, RNom]
        , [RNom, RNom]
        , [RNom]
        , [RNom, RPhant]
        , [RRep]
        ]
    ]

runRoleTest :: RoleTest -> IO Bool
runRoleTest (RoleTest name sig expected) = do
    let actual = case wfSig sig of
            Just ws -> case inferLeastRoles sig ws of
                HasLeastRoles rt (MkLeastRoles ok _) -> wfSigSize ws `seq` rolesOkSize ok `seq` Just rt
            Nothing -> Nothing
        ok = actual == Just expected
    putStrLn ((if ok then "PASS " else "FAIL ") ++ "dep " ++ name ++ ": " ++ maybe "ill-formed" show actual)
    pure ok

-- | Give the closure an identity function at the hidden type.
openClosureE :: Expr
openClosureE =
    EUnpackPack
        TMultMany
        (TExists ExplicitExists KType (TArr ModeP unmatchableTy TMultMany (TArr ModeP unmatchableTy TMultMany (TVar n0) (TVar n0)) boolTy))
        boolTy
        closureE
        (EApp (EVar n0) (ELam ModeP TMultMany (TVar n1) (EVar n0)))

-- | Transport and evaluate a suspended payload using the universal premise.
scopedTransportTests :: IO [Bool]
scopedTransportTests =
    sequence
        [ run "equal Type kinds unwrap Age" sigTag (RCoAll ModeP unmatchableTy KType (RCoNew n7 [])) boolTy (mkAgeE zeroE) KType boolTy natTy zeroE
        , run "index kind changes from Tag (id Z) to Tag Z" (signature KTy) co indexWitness trueE (KTy (tagTy proZ)) indexCast boolTy trueE
        , run "function domain changes from Tag (id Z) to Tag Z" (signature domain) co (TCon n13) falseE (domain (tagTy proZ)) (TCast (TCon n13) (KCoSym (KCoAllDom (RCoSym co)))) boolTy falseE
        ]
  where
    call = EApp idE zeroE
    computed = TTm call
    domain t = kArr (KTy t) KType
    signature binder = sigTag ++ [MkNewDecl [natK] (TAll ModeP unmatchableTy (binder (tagTy (TVar n0))) boolTy), MkDecl [KTy (tagTy computed)] []]
    co = RCoTrans (RCoSym (RCoNew n12 [computed])) (RCoTrans (RCoCon n12 [RANom (CoStep call zeroE)]) (RCoNew n12 [proZ]))
    indexWitness = reflect (mkTag computed trueE)
    indexCast = TTm (ECast (unreflect indexWitness) (CoSym (CoKindDom (KCoAllDom (RCoSym co)))))
    run :: String -> Sig -> RCo -> Ty -> Expr -> Kind -> Ty -> Ty -> Expr -> IO Bool
    run label sig scoped w e expectedKind expectedWitness expectedType expectedValue = do
        let result = case checkRCoClosed sig scoped of
                Just (RCoChecked ws _ _ (TAll ModeP (TTm (EMatch Unmatchable)) k1 b1) (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) dc) ->
                    let cr = checkRolesOf sig ws
                     in case (checkKind sig cr [] (TAll ModeP (TTm (EMatch Unmatchable)) k2 b2) KType, checkKind sig cr [] w k1, check sig cr [] e (instTy b1 w)) of
                            (Just kb, Just kw, Just de) -> case transportScoped sig k1 k2 b2 scoped w e ws dc kb kw de of
                                PackageView (Is w2) (Is e2) kw2 de2 Refl
                                    | k2 /= expectedKind || w2 /= expectedWitness -> Left ("unexpected witness " ++ show (w2, k2))
                                    | instTy b2 w2 /= expectedType || kindSize kw2 <= 0 || derivSize de2 <= 0 -> Left "incorrect payload type or missing derivation"
                                    | eraseTerm e2 /= eraseTerm e -> Left "payload erasure changed"
                                    | otherwise -> case checkRCoClosed sig (RCoExists ExplicitExists scoped) of
                                        Just (RCoChecked _ _ _ l r proof)
                                            | l == TExists ExplicitExists k1 b1 && r == TExists ExplicitExists k2 b2 && rcoSize proof > 0 ->
                                                case evalClosed sig e2 of
                                                    Right (v, t, _, _) | v == expectedValue && t == expectedType -> Right ()
                                                    other -> Left ("unexpected payload evaluation " ++ show other)
                                        _ -> Left "the enclosing existential congruence failed"
                            _ -> Left "the source witness, source payload or target schema failed"
                _ -> Left "the universal transport premise failed"
        putStrLn ((either (const "FAIL ") (const "PASS ") result) ++ "dep scoped transport: " ++ label ++ either (": " ++) (const "") result)
        pure (either (const False) (const True) result)

-- | Apply a function from Bool to Bool to True.
closureE :: Expr
closureE = ELam ModeP TMultMany (TArr ModeP unmatchableTy TMultMany boolTy boolTy) (EApp (EVar n0) trueE)

-- | Formation and elimination boundaries of erased existential types.
existsTyTests :: [TyTest]
existsTyTests =
    [ TyTest "explicit existential binds a type witness" (ELam ModeP TMultMany exType (EVar n0)) (Just (TArr ModeP unmatchableTy TMultMany exType exType))
    , TyTest "implicit existential binds an index witness" (ELam ModeP TMultMany exIndex (EVar n0)) (Just (TArr ModeP unmatchableTy TMultMany exIndex exIndex))
    , TyTest "pack an explicit existential with a type witness" (EPack exType boolTy trueE) (Just exType)
    , TyTest "pack an implicit existential with an index witness" (EPack exIndex proZ (mkTag proZ trueE)) (Just exIndex)
    , TyTest "open an explicit package and use both binders" openClosureE (Just boolTy)
    , TyTest "open an implicit package and read its field" (EUnpackPack TMultMany exIndex proZ (mkTag proZ trueE) (fieldE (EVar n0))) (Just boolTy)
    , TyTest
        "lower an outer result type across both opening binders"
        (ETLam ModeP KType (ELam ModeP TMultMany (TVar n0) (EUnpackPack TMultMany exType boolTy trueE (EVar n2))))
        (Just (TAll ModeP unmatchableTy KType (TArr ModeP unmatchableTy TMultMany (TVar n0) (TVar n0))))
    , TyTest "reject an escaping witness in the result type" (EUnpackPack TMultMany exType boolTy trueE (EVar n0)) Nothing
    , TyTest
        "reject an escaping payload in the result index"
        (EUnpackPack TMultMany (TExists ExplicitExists KType natTy) boolTy zeroE (mkTag (TVar n0) trueE))
        Nothing
    , TyTest
        "check the body with an abstract witness even when Bool was packed"
        (EUnpackPack TMultMany exType boolTy trueE (EApp (ELam ModeP TMultMany boolTy (EVar n0)) (EVar n0)))
        Nothing
    , TyTest "check a discarded visible package's payload" (EUnpackPack TMultMany exType natTy trueE trueE) Nothing
    , TyTest "reject a non-existential package schema" (EPack boolTy boolTy trueE) Nothing
    , TyTest "reject an ill-kinded package schema" (EPack (TExists ExplicitExists KType (TVar n1)) boolTy trueE) Nothing
    , TyTest "reject a witness of the wrong kind" (EPack exType proZ zeroE) Nothing
    , TyTest "reject a payload at a different witness" (EPack exIndex proZ (mkTag (proS proZ) trueE)) Nothing
    , TyTest "reject an existential payload of index kind" (ELam ModeP TMultMany (TExists ExplicitExists natK (TVar n0)) trueE) Nothing
    , TyTest "reject an existential with a free witness kind" (ELam ModeP TMultMany (TExists ExplicitExists (KTy (TVar n0)) boolTy) trueE) Nothing
    , TyTest "reject type application of an existential package" (ELam ModeP TMultMany exType (ETApp (EVar n0) boolTy)) Nothing
    , TyTest
        "a universal and an existential have distinct nominal heads"
        (ECoLam allType exType (EAbsurd natTy (CoVar n0)))
        (Just (TCoArr allType exType natTy))
    ]
  where
    exType = TExists ExplicitExists KType (TVar n0)
    allType = TAll ModeP unmatchableTy KType (TVar n0)
    exIndex = TExists ImplicitExists natK (tagTy (TVar n0))

-- | Forward existential congruence at both roles and its malformed premises.
existsRCoTests :: [RCoTest]
existsRCoTests =
    [ RCoTest
        "nominal existential congruence over a composite coercion"
        (RCoSub (CoExists ExplicitExists (CoSym (CoAll ModeP unmatchableTy KType (CoArr ModeP unmatchableTy (CoRefl TMultMany) (CoRefl (TVar n0)) (CoCon n2 [CoStep call zeroE]))))))
        (Just (explicit (tagTy proZ), explicit (tagTy (TTm call))))
    , RCoTest
        "representational existential congruence over a newtype"
        (RCoExists ImplicitExists (RCoAll ModeP unmatchableTy KType (RCoArr ModeP unmatchableTy (CoRefl TMultMany) (RCoRefl (TVar n0)) (RCoNew n7 []))))
        (Just (implicit ageTy, implicit natTy))
    , RCoTest
        "a package takes one step in its payload"
        (RCoSub (CoStep reduciblePack valuePack))
        (Just (TTm reduciblePack, TTm valuePack))
    , RCoTest
        "opening substitutes the witness in an annotation and the closure in operator position"
        (RCoSub (CoStep openClosureE opened))
        (Just (TTm openClosureE, TTm opened))
    , RCoTest
        "nominal cast of a package value becomes representational"
        (RCoSub (CoStep (ECast valuePack (CoRefl packageTy)) repPack))
        (Just (TTm (ECast valuePack (CoRefl packageTy)), TTm repPack))
    , RCoTest
        "nested representational casts on a package value compose"
        (RCoSub (CoStep (ECastR repPack (RCoRefl packageTy)) composedPack))
        (Just (TTm (ECastR repPack (RCoRefl packageTy)), TTm composedPack))
    , RCoTest
        "reject transitivity between different existential flags"
        (RCoTrans (RCoExists ExplicitExists scoped) (RCoExists ImplicitExists scoped))
        Nothing
    , RCoTest
        "a nominal arrow coercion preserves matchable metadata"
        (RCoSub (CoArr ModeP matchableTy (CoRefl TMultMany) (CoRefl natTy) (CoRefl boolTy)))
        (Just (TArr ModeP matchableTy TMultMany natTy boolTy, TArr ModeP matchableTy TMultMany natTy boolTy))
    , RCoTest
        "a representational forall coercion preserves matchable metadata"
        (RCoAll ModeP matchableTy KType (RCoRefl (TVar n0)))
        (Just (TAll ModeP matchableTy KType (TVar n0), TAll ModeP matchableTy KType (TVar n0)))
    , RCoTest
        "reject composition across different arrow flags"
        (RCoTrans (RCoRefl (TArr ModeP matchableTy TMultMany natTy boolTy)) (RCoRefl (TArr ModeP unmatchableTy TMultMany natTy boolTy)))
        Nothing
    , RCoTest
        "reject composition across different forall flags"
        (RCoTrans (RCoRefl (TAll ModeP matchableTy KType (TVar n0))) (RCoRefl (TAll ModeP unmatchableTy KType (TVar n0))))
        Nothing
    , RCoTest
        "explicit nominal existential congruence rejects a matchable universal"
        (RCoSub (CoExists ExplicitExists (CoRefl (TAll ModeP matchableTy KType (TVar n0)))))
        Nothing
    , RCoTest
        "implicit nominal existential congruence rejects a matchable universal"
        (RCoSub (CoExists ImplicitExists (CoRefl (TAll ModeP matchableTy KType (TVar n0)))))
        Nothing
    , RCoTest
        "explicit representational existential congruence rejects a matchable universal"
        (RCoExists ExplicitExists (RCoRefl (TAll ModeP matchableTy KType (TVar n0))))
        Nothing
    , RCoTest
        "implicit representational existential congruence rejects a matchable universal"
        (RCoExists ImplicitExists (RCoRefl (TAll ModeP matchableTy KType (TVar n0))))
        Nothing
    , RCoTest "reject existential congruence without a universal premise" (RCoExists ExplicitExists (RCoRefl natTy)) Nothing
    , RCoTest
        "reject nominal existential congruence with an ill-kinded payload"
        (RCoSub (CoExists ExplicitExists (CoRefl (TAll ModeP unmatchableTy natK (TVar n0)))))
        Nothing
    , RCoTest
        "reject a malformed left existential endpoint"
        (RCoExists ExplicitExists (RCoAll ModeP unmatchableTy KType (RCoCon n2 [RAPhant boolTy proZ])))
        Nothing
    , RCoTest
        "reject a malformed right existential endpoint"
        (RCoExists ExplicitExists (RCoAll ModeP unmatchableTy KType (RCoCon n2 [RAPhant proZ boolTy])))
        Nothing
    , RCoTest
        "reject nominal instantiation of existential evidence"
        (RCoSub (CoInst (CoExists ExplicitExists (CoRefl (TAll ModeP unmatchableTy KType (TVar n0)))) (CoRefl boolTy)))
        Nothing
    , RCoTest
        "reject representational instantiation of existential evidence"
        (RCoInst (RCoExists ImplicitExists scoped) boolTy)
        Nothing
    , RCoTest
        "reject universal domain projection from existential evidence"
        (RCoSub (CoKindDom (KCoAllDom (RCoExists ExplicitExists (RCoRefl (TAll ModeP unmatchableTy natK (tagTy (TVar n0))))))))
        Nothing
    ]
  where
    call = EApp idE zeroE
    packageTy = TExists ExplicitExists KType (TVar n0)
    valuePack = EPack packageTy boolTy trueE
    reduciblePack = EPack packageTy boolTy (EApp (ELam ModeP TMultMany boolTy (EVar n0)) trueE)
    opened = EApp closureE (ELam ModeP TMultMany boolTy (EVar n0))
    repPack = ECastR valuePack (RCoSub (CoRefl packageTy))
    composedPack = ECastR valuePack (RCoTrans (RCoSub (CoRefl packageTy)) (RCoRefl packageTy))
    explicit t = TExists ExplicitExists KType (TArr ModeP unmatchableTy TMultMany (TVar n0) t)
    implicit t = TExists ImplicitExists KType (TArr ModeP unmatchableTy TMultMany (TVar n0) t)
    scoped = RCoRefl (TAll ModeP unmatchableTy KType (TVar n0))

-- | A representational coercion test: a name, an RCo, and its expected endpoint pair.
data RCoTest = RCoTest String RCo (Maybe (Ty, Ty))

-- | A domain equality derived by reducing its Nat index.
tagStepCo :: Co
tagStepCo = CoCon n2 [CoStep (EApp idE zeroE) zeroE]

-- | The outer binder occurs in the argument discarded by the beta step.
retIndexRedex :: Expr
retIndexRedex = EApp (ELam ModeP TMultMany natTy zeroE) (EVar n0)

-- | A nominal retained congruence with an ordinary right endpoint.
nominalRetCross :: Co
nominalRetCross = CoPi ModeP Required Required TMultMany natTy (CoCon n2 [CoStep retIndexRedex zeroE])

rcoTests :: [RCoTest]
rcoTests =
    [ RCoTest "newtype axiom Age ~R Nat" (RCoNew n7 []) (Just (ageTy, natTy))
    , RCoTest "symmetric newtype axiom Nat ~R Age" (RCoSym (RCoNew n7 [])) (Just (natTy, ageTy))
    , RCoTest "parameterized newtype axiom Endo Age ~R (Age -> Age)" (RCoNew n8 [ageTy]) (Just (endoTy ageTy, TArr ModeP unmatchableTy TMultMany ageTy ageTy))
    , RCoTest
        "newtype transitivity Endo Age ~R (Nat -> Nat)"
        (RCoTrans (RCoNew n8 [ageTy]) (RCoArr ModeP unmatchableTy (CoRefl TMultMany) (RCoNew n7 []) (RCoNew n7 [])))
        (Just (endoTy ageTy, TArr ModeP unmatchableTy TMultMany natTy natTy))
    , RCoTest
        "newtype congruence Endo Age ~R Endo Nat"
        (RCoCon n8 [RARep (RCoNew n7 [])])
        (Just (endoTy ageTy, endoTy natTy))
    , RCoTest
        "phantom parameter congruence Tag Z ~R Tag (S Z)"
        (RCoCon n2 [RAPhant proZ (proS proZ)])
        (Just (tagTy proZ, tagTy (proS proZ)))
    , RCoTest
        "newtype wrapping phantom parameter TagW Z ~R TagW (S Z)"
        (RCoCon n9 [RAPhant proZ (proS proZ)])
        (Just (tagWTy proZ, tagWTy (proS proZ)))
    , RCoTest "recursive newtype axiom Rec ~R (Rec -> Bool)" (RCoNew n10 []) (Just (recTy, TArr ModeP unmatchableTy TMultMany recTy boolTy))
    , RCoTest
        "two unfoldings of recursive newtype Rec ~R ((Rec -> Bool) -> Bool)"
        (RCoTrans (RCoNew n10 []) (RCoArr ModeP unmatchableTy (CoRefl TMultMany) (RCoNew n10 []) (RCoRefl boolTy)))
        (Just (recTy, TArr ModeP unmatchableTy TMultMany (TArr ModeP unmatchableTy TMultMany recTy boolTy) boolTy))
    , RCoTest
        "mixed role congruence Vec Age Z ~R Vec Nat Z"
        (RCoCon n3 [RARep (RCoNew n7 []), RANom (CoRefl proZ)])
        (Just (vecTy ageTy proZ, vecTy natTy proZ))
    , RCoTest
        "lift nominal step coercion via RCoSub"
        (RCoSub (CoCon n3 [CoRefl boolTy, CoStep (EApp idE zeroE) zeroE]))
        (Just (vecTy boolTy (TTm (EApp idE zeroE)), vecTy boolTy proZ))
    , RCoTest
        "arrow domain decomposition RCoDom"
        (RCoDom (RCoTrans (RCoSym (RCoNew n8 [ageTy])) (RCoTrans (RCoCon n8 [RARep (RCoNew n7 [])]) (RCoNew n8 [natTy]))))
        (Just (ageTy, natTy))
    , RCoTest
        "arrow codomain decomposition RCoCod"
        (RCoCod (RCoTrans (RCoSym (RCoNew n8 [ageTy])) (RCoTrans (RCoCon n8 [RARep (RCoNew n7 [])]) (RCoNew n8 [natTy]))))
        (Just (ageTy, natTy))
    , RCoTest
        "universal congruence RCoAll"
        (RCoAll ModeP unmatchableTy KType (RCoArr ModeP unmatchableTy (CoRefl TMultMany) (RCoRefl (TVar n0)) (RCoNew n7 [])))
        (Just (TAll ModeP unmatchableTy KType (TArr ModeP unmatchableTy TMultMany (TVar n0) ageTy), TAll ModeP unmatchableTy KType (TArr ModeP unmatchableTy TMultMany (TVar n0) natTy)))
    , RCoTest
        "universal instantiation RCoInst"
        (RCoInst (RCoAll ModeP unmatchableTy KType (RCoArr ModeP unmatchableTy (CoRefl TMultMany) (RCoRefl (TVar n0)) (RCoNew n7 []))) boolTy)
        (Just (TArr ModeP unmatchableTy TMultMany boolTy ageTy, TArr ModeP unmatchableTy TMultMany boolTy natTy))
    , RCoTest
        "term-kinded universal instantiation RCoInstK"
        (RCoInstK (RCoAll ModeP unmatchableTy natK (RCoSym (RCoNew n9 [TVar n0]))) proZ)
        ( let rco = RCoAll ModeP unmatchableTy natK (RCoSym (RCoNew n9 [TVar n0]))
           in Just (tagTy (TTm (ECast zeroE (CoSym (CoKindDom (KCoAllDom rco))))), tagWTy proZ)
        )
    , RCoTest "nominal retained equality loses an unused binder at one endpoint" (RCoSub nominalRetCross) (Just (TPi ModeP Required TMultMany natTy (tagTy (TTm retIndexRedex)), TArr ModeP unmatchableTy TMultMany natTy (tagTy proZ)))
    , RCoTest "nominal domain of a retained to ordinary crossing" (RCoSub (CoDom nominalRetCross)) (Just (natTy, natTy))
    , RCoTest "specified and inferred retained functions are nominally compatible" (RCoSub (CoPi ModeP Specified Inferred TMultMany natTy (CoRefl boolTy))) (Just (TPi ModeP Specified TMultMany natTy boolTy, TPi ModeP Inferred TMultMany natTy boolTy))
    , RCoTest "reject nominal required to invisible coercion" (RCoSub (CoPi ModeP Required Specified TMultMany natTy (CoRefl boolTy))) Nothing
    , RCoTest "representational required to invisible coercion" (RCoPi ModeP Required Specified TMultMany natTy (RCoRefl boolTy)) (Just (TArr ModeP unmatchableTy TMultMany natTy boolTy, TPi ModeP Specified TMultMany natTy boolTy))
    , RCoTest "representational domain of a mixed nominal coercion" (RCoFunDom (RCoSub nominalRetCross)) (Just (natTy, natTy))
    , RCoTest "reject an unlifted retained result" (RCoPi ModeP Required Required TMultMany natTy (RCoRefl (TPrim PInt))) Nothing
    , RCoTest "reject an unlifted retained domain" (RCoPi ModeP Required Required TMultMany (TPrim PInt) (RCoRefl boolTy)) Nothing
    , RCoTest "instantiate a mixed function coercion" (RCoFunInst (RCoSub nominalRetCross) zeroE) (Just (instTm (tagTy (TTm retIndexRedex)) (ECastR zeroE (RCoSym (RCoFunDom (RCoSub nominalRetCross)))), tagTy proZ))
    , RCoTest
        "dependent function congruence RCoPi"
        (RCoPi ModeP Required Required TMultMany natTy (RCoCon n2 [RAPhant (TVar n0) proZ]))
        (Just (TPi ModeP Required TMultMany natTy (tagTy (TVar n0)), TArr ModeP unmatchableTy TMultMany natTy (tagTy proZ)))
    , RCoTest
        "domain of mixed retained and ordinary endpoints"
        (RCoFunDom (RCoPi ModeP Required Required TMultMany natTy (RCoCon n2 [RAPhant (TVar n0) proZ])))
        (Just (natTy, natTy))
    , RCoTest
        "non-reflexive nominal CoPiD ModeP via RCoSub"
        (RCoSub (CoPiD ModeP Required Required (CoRefl TMultMany) (CoCon n2 [CoStep (EApp idE zeroE) zeroE]) (CoRefl boolTy)))
        (Just (TArr ModeP unmatchableTy TMultMany (tagTy (TTm (EApp idE zeroE))) boolTy, TArr ModeP unmatchableTy TMultMany (tagTy proZ) boolTy))
    , RCoTest
        "nominal CoPiDom on non-reflexive CoPiD"
        (RCoSub (CoPiDom (CoPiD ModeP Specified Inferred (CoRefl TMultMany) (CoCon n2 [CoStep (EApp idE zeroE) zeroE]) (CoRefl boolTy))))
        (Just (tagTy (TTm (EApp idE zeroE)), tagTy proZ))
    , RCoTest
        "RCoPiD ModeP casts a dependent body by its nominal domain proof"
        (RCoPiD ModeP Required Inferred (CoRefl TMultMany) (CoRefl natTy) (RCoSym (RCoNew n9 [TVar n0])))
        (Just (TPi ModeP Required TMultMany natTy (tagTy (TVar n0)), TPi ModeP Inferred TMultMany natTy (tagWTy (TTm (ECast (EVar n0) (CoSym (CoRefl natTy)))))))
    , RCoTest
        "RCoPiDom extracts a non-reflexive nominal Tag domain"
        (RCoPiDom (RCoPiD ModeP Specified Inferred (CoRefl TMultMany) tagStepCo (RCoRefl boolTy)))
        (Just (tagTy (TTm (EApp idE zeroE)), tagTy proZ))
    , RCoTest
        "reject CoPiD ModeP with non-KType domain coercion"
        (RCoSub (CoPiD ModeP Required Required (CoRefl TMultMany) (CoStep (EApp idE zeroE) zeroE) (CoRefl boolTy)))
        Nothing
    , RCoTest
        "reject RCoPiD ModeP with non-KType domain coercion"
        (RCoPiD ModeP Required Required (CoRefl TMultMany) (CoStep (EApp idE zeroE) zeroE) (RCoRefl boolTy))
        Nothing
    , RCoTest
        "reject CoPiDom on non-TPi ModeP arrow coercion"
        (RCoSub (CoPiDom (CoRefl (TArr ModeP unmatchableTy TMultMany natTy boolTy))))
        Nothing
    , RCoTest
        "CoGRefl coherence coercion on promoted Z"
        (RCoSub (CoGRefl proZ (CoRefl natTy)))
        (Just (proZ, TTm (ECast zeroE (CoRefl natTy))))
    , RCoTest
        "CoPiD ModeP with dependent CoGRefl codomain"
        (RCoSub (CoPiD ModeP Required Required (CoRefl TMultMany) (CoRefl natTy) (CoCon n2 [CoGRefl (TVar n0) (CoRefl natTy)])))
        ( Just
            ( TPi ModeP Required TMultMany natTy (tagTy (TVar n0))
            , TPi ModeP Required TMultMany natTy (tagTy (TTm (ECast (ECast (EVar n0) (CoSym (CoRefl natTy))) (CoRefl natTy))))
            )
        )
    , RCoTest
        "chained CoGRefl cast round-trip cancellation"
        ( RCoSub
            ( CoSym
                ( CoTrans
                    (CoGRefl proZ (CoSym (CoRefl natTy)))
                    (CoGRefl (TTm (ECast zeroE (CoSym (CoRefl natTy)))) (CoRefl natTy))
                )
            )
        )
        (Just (TTm (ECast (ECast zeroE (CoSym (CoRefl natTy))) (CoRefl natTy)), proZ))
    , RCoTest
        "reject CoGRefl on KType"
        (RCoSub (CoGRefl natTy (CoRefl natTy)))
        Nothing
    , RCoTest
        "reject CoGRefl with mismatched domain coercion"
        (RCoSub (CoGRefl proZ (CoRefl boolTy)))
        Nothing
    , RCoTest
        "dependent function instantiation RCoInstR"
        (RCoInstR (RCoPi ModeP Required Required TMultMany natTy (RCoSym (RCoNew n9 [TVar n0]))) (succE zeroE))
        ( let rco = RCoPi ModeP Required Required TMultMany natTy (RCoSym (RCoNew n9 [TVar n0]))
           in Just (tagTy (TTm (ECastR (succE zeroE) (RCoSym (RCoPiDom rco)))), tagWTy (proS proZ))
        )
    , RCoTest
        "coercion function instantiation RCoCoInst"
        (RCoCoInst (RCoSub (CoRefl (TCoArr proZ proZ natTy))) (CoRefl proZ))
        (Just (natTy, natTy))
    , RCoTest
        "constructor field projection RCoField on Vec Age -> Vec Nat"
        (RCoField n1 n3 [proZ] [RANom (CoRefl (proS proZ))] [mkAgeE zeroE, vnilE ageTy] (RCoCon n3 [RARep (RCoNew n7 []), RANom (CoRefl (proS proZ))]))
        (Just (ageTy, natTy))
    , RCoTest "reject RCoNew on algebraic datatype Nat" (RCoNew n0 []) Nothing
    , RCoTest "reject RCoNew with wrong arity on Endo" (RCoNew n8 []) Nothing
    , RCoTest "reject RCoNew with wrong parameter kind on TagW" (RCoNew n9 [boolTy]) Nothing
    , RCoTest "reject phantom coercion at nominal parameter of Vec" (RCoCon n3 [RARep (RCoNew n7 []), RAPhant proZ (proS proZ)]) Nothing
    , RCoTest "reject representational coercion at nominal parameter of Vec" (RCoCon n3 [RARep (RCoNew n7 []), RARep (RCoRefl proZ)]) Nothing
    , RCoTest "reject phantom coercion at representational parameter of Vec" (RCoCon n3 [RAPhant ageTy natTy, RANom (CoRefl proZ)]) Nothing
    , RCoTest "reject phantom coercion at representational parameter of Endo" (RCoCon n8 [RAPhant ageTy natTy]) Nothing
    , RCoTest "reject phantom coercion at nominal parameter of Box" (RCoCon n4 [RAPhant proZ (proS proZ)]) Nothing
    , RCoTest "reject RCoDom on non-arrow" (RCoDom (RCoNew n7 [])) Nothing
    , RCoTest "reject RCoInst on non-universal" (RCoInst (RCoNew n7 []) boolTy) Nothing
    , RCoTest "reject RCoInst with wrong argument kind" (RCoInst (RCoAll ModeP unmatchableTy KType (RCoRefl (TVar n0))) proZ) Nothing
    , RCoTest "reject RCoInstR on non-dependent function" (RCoInstR (RCoNew n7 []) zeroE) Nothing
    , RCoTest "reject RCoCoInst on non-coercion-arrow" (RCoCoInst (RCoNew n7 []) (CoRefl proZ)) Nothing
    , RCoTest "reject RCoField on a newtype RCo" (RCoField n0 n0 [] [] [] (RCoNew n7 [])) Nothing
    ]

runRCoSigTest :: Sig -> RCoTest -> IO Bool
runRCoSigTest sig (RCoTest name rco expected) = do
    let actual = case checkRCoClosed sig rco of
            Just (RCoChecked ws rt lr t1 t2 d) ->
                wfSigSize ws `seq` rcoSize d `seq` case completeR sig rt [] rco ws lr NCNil d of
                    MkJoin _ _ -> Just (t1, t2)
            Nothing -> Nothing
        ok = actual == expected
    putStrLn ((if ok then "PASS " else "FAIL ") ++ "dep " ++ name ++ ": " ++ maybe "rejected" show actual)
    pure ok

runRCoTest :: RCoTest -> IO Bool
runRCoTest = runRCoSigTest sigTag

-- | A default-only primitive case must still demand a divergent scrutinee.
strictDefaultTest :: IO Bool
strictDefaultTest = do
    let arrow = TArr ModeP unmatchableTy TMultMany boolTy (TPrim PInt)
        divergent = EApp (EFix arrow (EVar n0)) trueE
        expression = ECaseLit divergent boolTy [] [] trueE
        ok = case checkClosed sigTag expression of
            Just (Checked ws _ deriv) -> case eval sigTag ws n10 expression deriv of
                OutOfFuel _ trace _ -> starLength trace == 10 && evalRTerm n10 (eraseTerm expression) == Nothing
                Evaluated _ _ _ _ -> False
            Nothing -> False
    putStrLn ((if ok then "PASS " else "FAIL ") ++ "dep default-only primitive case demands its scrutinee")
    pure ok

{- | Private dictionary arrows form a distinct nominal visibility class.
| Slice 9f Phase 1 tests: graded multiplicities, 'ESubMult', 'LetIndexOk', and equational multiplicity coercions.
-}
slice9fPhase1TyTests :: [TyTest]
slice9fPhase1TyTests =
    [ TyTest "EMultOne has type TMultiplicity" EMultOne (Just TMultiplicity)
    , TyTest "EMultMany has type TMultiplicity" EMultMany (Just TMultiplicity)
    , TyTest "EMultMul EMultOne EMultMany has type TMultiplicity" (EMultMul EMultOne EMultMany) (Just TMultiplicity)
    , TyTest
        "ESubMult weakens linear Nat %1 -> Nat to Nat %Many -> Nat via SMCoOne"
        (ESubMult (ELam ModeP TMultOne natTy (EVar n0)) (SMCoOne ModeP unmatchableTy TMultMany natTy natTy))
        (Just (TArr ModeP unmatchableTy TMultMany natTy natTy))
    , TyTest
        "reject weakening Many -> One via SMCoOne"
        (ESubMult (ELam ModeP TMultMany natTy (EVar n0)) (SMCoOne ModeP unmatchableTy TMultOne natTy natTy))
        Nothing
    , TyTest
        "accept ELet at TMultOne when binder is only used as a term"
        (ELet TMultOne natTy zeroE (EVar n0))
        (Just natTy)
    , TyTest
        "accept ELet at TMultMany when binder is used in an index (Tag n)"
        (ELet TMultMany natTy zeroE (fieldE (mkTag (TVar n0) trueE)))
        (Just boolTy)
    , TyTest
        "reject ELet at TMultOne when binder occurs in type/index position (CORE.md §3.2)"
        (ELet TMultOne natTy zeroE (fieldE (mkTag (TVar n0) trueE)))
        Nothing
    , TyTest
        "reject ECast with CoArr ModeP whose multiplicity does not have kind KTy TMultiplicity"
        (ECast (ELam ModeP TMultMany natTy (EVar n0)) (CoArr ModeP unmatchableTy (CoRefl natTy) (CoRefl natTy) (CoRefl natTy)))
        Nothing
    ]

slice9fPhase1RCoTests :: [RCoTest]
slice9fPhase1RCoTests =
    [ RCoTest
        "CoMultMul congruence on multiplicity multiplication"
        (RCoSub (CoMultMul (CoRefl TMultOne) (CoRefl TMultMany)))
        (Just (TMultMul TMultOne TMultMany, TMultMul TMultOne TMultMany))
    , RCoTest
        "CoSelMult extracts nominal multiplicity coercion from CoArr"
        (RCoSub (CoSelMult (CoArr ModeP unmatchableTy (CoRefl TMultOne) (CoRefl natTy) (CoRefl boolTy))))
        (Just (TMultOne, TMultOne))
    , RCoTest
        "CoSelMultR extracts nominal multiplicity coercion from RCoArr"
        (RCoSub (CoSelMultR (RCoArr ModeP unmatchableTy (CoRefl TMultOne) (RCoNew n7 []) (RCoRefl boolTy))))
        (Just (TMultOne, TMultOne))
    , RCoTest
        "reject CoSelMult on a non-function coercion"
        (RCoSub (CoSelMult (CoRefl natTy)))
        Nothing
    , RCoTest
        "reject CoPiD ModeP whose multiplicity coercion does not have kind KTy TMultiplicity"
        (RCoSub (CoPiD ModeP Required Required (CoRefl natTy) (CoRefl natTy) (CoRefl boolTy)))
        Nothing
    ]

slice9fPhase1EvalTests :: [EvalTest]
slice9fPhase1EvalTests =
    [ EvalTest
        "eval ESubMult SMCoRefl drops reflexive sub-multiplicity cast"
        (ESubMult zeroE (SMCoRefl natTy))
        zeroE
    , EvalTest
        "eval ESubMult SMCoOne ModeP applied to Z"
        (EApp (ESubMult (ELam ModeP TMultOne natTy (EVar n0)) (SMCoOne ModeP unmatchableTy TMultMany natTy natTy)) zeroE)
        zeroE
    , EvalTest
        "eval ESubMult SMCoTrans (SMCoRefl, SMCoOne) applied to Z"
        ( EApp
            ( ESubMult
                (ELam ModeP TMultOne natTy (EVar n0))
                (SMCoTrans (SMCoRefl (TArr ModeP unmatchableTy TMultOne natTy natTy)) (SMCoOne ModeP unmatchableTy TMultMany natTy natTy))
            )
            zeroE
        )
        zeroE
    , EvalTest
        "eval ESubMult SMCoAll ModeP pushes under ETApp and SMCoOne ModeP pushes under EApp"
        ( EApp
            ( ETApp
                ( ESubMult
                    (ETLam ModeP KType (ELam ModeP TMultOne (TVar n0) (EVar n0)))
                    (SMCoAll ModeP unmatchableTy KType (SMCoOne ModeP unmatchableTy TMultMany (TVar n0) (TVar n0)))
                )
                natTy
            )
            zeroE
        )
        zeroE
    , EvalTest
        "eval ESubMult SMCoArr ModeP pushes covariant codomain weakening"
        ( EApp
            ( EApp
                ( ESubMult
                    (ELam ModeP TMultMany natTy (ELam ModeP TMultOne boolTy (EVar n0)))
                    (SMCoArr ModeP unmatchableTy TMultMany (SMCoRefl natTy) (SMCoOne ModeP unmatchableTy TMultMany boolTy boolTy))
                )
                zeroE
            )
            trueE
        )
        trueE
    , EvalTest
        "eval ESubMult SMCoPi ModeP pushes dependent codomain weakening"
        ( EApp
            ( EApp
                ( ESubMult
                    (ELamR ModeP Required TMultOne natTy (ELam ModeP TMultOne (tagTy (TVar n0)) (EVar n0)))
                    (SMCoPi ModeP Required TMultOne natTy (SMCoOne ModeP unmatchableTy TMultMany (tagTy (TVar n0)) (tagTy (TVar n0))))
                )
                zeroE
            )
            (mkTag proZ trueE)
        )
        (mkTag proZ trueE)
    ]

slice9fPhase1EraseZeroTests :: [(String, Expr)]
slice9fPhase1EraseZeroTests =
    [ ("ESubMult SMCoRefl reduces in 0 erased steps", ESubMult zeroE (SMCoRefl natTy))
    ,
        ( "ESubMult SMCoTrans reduces in 0 erased steps"
        , ESubMult
            (ELam ModeP TMultOne natTy (EVar n0))
            (SMCoTrans (SMCoRefl (TArr ModeP unmatchableTy TMultOne natTy natTy)) (SMCoOne ModeP unmatchableTy TMultMany natTy natTy))
        )
    ]

dictionaryTests :: [(String, Bool)]
dictionaryTests =
    [
        ( "dictionary lambda retains its binder class"
        , case checkClosed [] (ELamR ModeP Dictionary TMultMany TMatchability (EVar n0)) of
            Just (Checked _ t _) -> t == TPi ModeP Dictionary TMultMany TMatchability TMatchability
            Nothing -> False
        )
    ,
        ( "private and required function kinds remain distinct"
        , case checkClosed [] (ECast (ELamR ModeP Dictionary TMultMany TMatchability (EVar n0)) (CoPi ModeP Dictionary Required TMultMany TMatchability (CoRefl TMatchability))) of
            Nothing -> True
            Just _ -> False
        )
    ,
        ( "representational congruence cannot change a dictionary binder to an inferred value"
        , case checkRCoClosed [] (RCoPi ModeP Dictionary Inferred TMultMany TMatchability (RCoRefl TMatchability)) of
            Nothing -> True
            Just _ -> False
        )
    ,
        ( "representational congruence can retain a dictionary binder"
        , case checkRCoClosed [] (RCoPi ModeP Dictionary Dictionary TMultMany TMatchability (RCoRefl TMatchability)) of
            Just (RCoChecked _ _ _ a b _) -> a == b && a == TPi ModeP Dictionary TMultMany TMatchability TMatchability
            Nothing -> False
        )
    ]

-- | Run the tests of the second kernel.
depTests :: IO [Bool]
depTests = do
    bounded <- mapM (\(label, ok) -> putStrLn ((if ok then "PASS " else "FAIL ") ++ label) >> pure ok) (("finite weakening, substitution and reflection", indexedOperations) : appendixCTests ++ soloResultTests ++ unitConsumerTests ++ fixedUnitResultTests ++ logicalTests ++ sizedTests ++ elevatedTests ++ systemDETests ++ callByNeedTests ++ combTests ++ superoptTests ++ hilbertTests ++ smallTheoremTests ++ realizabilityTests ++ combMorphismTests ++ sliceRelTests ++ kripkeTests ++ wkCommuteTests ++ systemTCompileTests ++ firstDemandTests ++ lexicalFocusTests ++ linearTests ++ linearTierTests ++ mixedTierTests ++ scopeTests ++ envTests ++ surfaceTests ++ declarationEndpointTests ++ positionFormationChecks ++ dictionaryTests ++ endpointTests ++ privateTests ++ selectorTests sigTag boolTy (TExists ImplicitExists natK (vecTy boolTy (TVar Zero))))
    flagCasts <- mapM (\(n, ok) -> putStrLn ((if ok then "PASS " else "FAIL ") ++ n) >> pure ok) funFlagTests
    strictFields <- strictFieldTests
    roleEvidence <- repBinderTests
    strictDefault <- strictDefaultTest
    newPackage <- newPackageTest
    transports <- scopedTransportTests
    ty <- mapM runTyTest (tyTests ++ existsTyTests ++ slice9fPhase1TyTests)
    sg <- mapM runSigTest (familyIndexTests ++ declarationOrderTests ++ sigTests ++ slice6bSigTests ++ slice7SigTests ++ slice8cSigTests ++ slice9bStep2SigTests ++ slice9bStep3SigTests ++ slice9bMergeSFieldSigTests ++ slice9bItem2SigTests ++ slice9bItem3SigTests ++ slice9bItem4SigTests)
    rl <- mapM runRoleTest (roleTests ++ slice7RoleTests ++ slice8cRoleTests ++ slice9bItem2RoleTests)
    rc <- mapM runRCoTest (rcoTests ++ existsRCoTests ++ slice9bItem2RCoTests ++ slice9bItem3RCoTests ++ slice9bItem4RCoTests ++ slice9fPhase1RCoTests)
    rc7 <- mapM (runRCoSigTest sigSlice7) slice7RCoTests
    rc8c <- mapM (runRCoSigTest sigSlice8c) slice8cRCoTests
    rcTyEq <-
        runRCoSigTest
            sigTypeEq
            (RCoTest "reject forging TyEq Age Nat ~R TyEq Nat Nat via RCoNew" (RCoCon (Succ n11) [RARep (RCoNew n7 []), RANom (CoRefl natTy)]) Nothing)
    ev <- mapM runEvalTest (evalTests ++ slice9fPhase1EvalTests)
    evHO <- runEvalSigTest sigHOBox (EvalTest "eval nominal cast on HOBox (SPush + SCastLam + SPushRApp)" hoBoxCastApplyE trueE)
    evList <-
        mapM
            (runEvalSigTest sigList)
            [ EvalTest "eval retained match on List Bool Nil" (fieldE (EApp isNilListRE (nilE boolTy))) trueE
            , EvalTest "eval retained match on List Bool (Cons True Nil)" (fieldE (EApp isNilListRE (consE boolTy trueE (nilE boolTy)))) falseE
            ]
    evTypeEq <-
        mapM
            (runEvalSigTest sigTypeEq)
            [ EvalTest "eval castTyEq @Bool @Bool Refl True" (EApp (EApp (ETApp (ETApp castTyEqE boolTy) boolTy) (mkTyRefl boolTy)) trueE) trueE
            , EvalTest "eval useTB MkTB" (EApp useTBE mkTB) trueE
            , EvalTest "eval pushRCoFieldKType (SPushRCon + CoFieldR at KType)" pushRCoFieldKTypeE zeroE
            , EvalTest "eval pushRCoArrKType (SPushRCoApp + CCoArrL/R at KType)" pushRCoArrKTypeE zeroE
            ]
    ev6b <-
        mapM
            (runEvalSigTest sigSlice6b)
            [ EvalTest "eval symPolyEq @Nat @Z @Z PolyRefl" (EApp (ETApp (ETApp (ETApp symPolyEqE natTy) proZ) proZ) (polyReflE natTy proZ)) (ECon n12 n0 [natTy, proZ, proZ] [TagCo] [] [RANom (CoSym (CoRefl proZ))] [])
            , EvalTest
                "eval unIs on nominal cast of MkIs (open SField push)"
                (EApp (ETApp (ETApp unIsE natTy) proZ) (ECast (mkIsE natTy (EApp idE zeroE)) (CoCon n13 [CoRefl natTy, CoStep (EApp idE zeroE) zeroE])))
                zeroE
            , EvalTest "eval unDepExNat on nominal cast (SPush + TagTyK)" (unDepExNatE pushNomDepExE) zeroE
            , EvalTest "eval unDepExNat on rep cast (SPushRCon + TagTyK + CoFieldR)" (unDepExNatE pushRepDepExE) zeroE
            , EvalTest "eval unOpenRetNat on rep cast (SPushRCon + open SField + RCField)" (unOpenRetNatE pushRepOpenRetE) zeroE
            ]
    ev7 <- mapM (runEvalSigTest sigSlice7) slice7EvalTests
    ev8c <- mapM (runEvalSigTest sigSlice8c) slice8cEvalTests
    ev9b2 <- mapM (runEvalSigTest sigEqBind) slice9bStep2EvalTests
    ev9bMerge <- mapM (runEvalSigTest sigDepPair) slice9bMergeSFieldEvalTests
    ev9bItem2 <- mapM runEvalTest slice9bItem2EvalTests
    ez <- mapM runEraseZeroTest (eraseZeroTests ++ slice9fPhase1EraseZeroTests)
    ez6b <-
        mapM
            (runEraseZeroSigTest sigSlice6b)
            [ ("nominal push into dependent existential (TagTyK) erases to 0 steps", pushNomDepExE)
            , ("rep push into dependent existential (TagTyK) erases to 0 steps", pushRepDepExE)
            , ("rep push into open SField erases to 0 steps", pushRepOpenRetE)
            ]
    ez7 <-
        mapM
            (runEraseZeroSigTest sigSlice7)
            [ ("nominal push into higher-kinded existential (TagTyArr) erases to 0 steps", pushNomHKExE)
            , ("rep push into higher-kinded existential (TagTyArr) erases to 0 steps", pushRepHKExE)
            ]
    ez8c <- mapM (runEraseZeroSigTest sigSlice8c) slice8cEraseZeroTests
    ez9b2 <- mapM (runEraseZeroSigTest sigEqBind) slice9bStep2EraseZeroTests
    pure (strictFields ++ roleEvidence ++ bounded ++ flagCasts ++ [strictDefault, newPackage] ++ transports ++ ty ++ sg ++ rl ++ rc ++ rc7 ++ rc8c ++ [rcTyEq] ++ ev ++ [evHO] ++ evList ++ evTypeEq ++ ev6b ++ ev7 ++ ev8c ++ ev9b2 ++ ev9bMerge ++ ev9bItem2 ++ ez ++ ez6b ++ ez7 ++ ez8c ++ ez9b2)
