{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | The strict Int# result adapter used by the native constructor case importer.
module DHCore.Dep.Prim.IntResult (
    boxIntResult (..),
    unboxIntResult (..),
    typeIntResult,
    reduceIntResult,
    eraseIntResult,
    selectIntResult,
    intResultDemand,
    intResultLoop (..),
    typeIntResultLoop,
    intResultLoopNoValue,
) where

import DHCore.Dep.EraseThm (eraseSteps)
import DHCore.Dep.EraseThm.Step (Absurd, RStep (..), RStepsTo, RValue, eraseTerm (..), rStepUnique, rValueNoStep)
import DHCore.Dep.Fresh (FreshTy (FreshTyFlag))
import DHCore.Dep.Logical.Open.Steps (ncsToSteps, stepsCaseScrut)
import DHCore.Dep.Sig (Con (MkCon), Decl (MkDecl), Lookup (LHere), Slot (SPrimField), lookupAlgInd)
import DHCore.Dep.Step (PrimFieldReduction, Step (..), StepsTo, applyOrd (..), stepUnique)
import DHCore.Dep.StrictFields (FieldStep (FieldHere), FieldsReady (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))

-- | Put an Int# operand in the sole strict primitive slot of I#.
boxIntResult :: Nat -> Expr -> Expr
boxIntResult d operand = ECon d Zero [] [TagPrim] [] [] [operand]

-- | The lifted function used to pass an observed primitive field to an arm.
intFieldType :: Ty
intFieldType = TArr ModeP unmatchableTy TMultMany TMatchability (TPrim PInt)

-- | Apply the field function to recover the literal that it holds.
intFieldSelector :: Expr
intFieldSelector = ELam ModeP TMultMany intFieldType (EApp (EVar Zero) (EMatch Matchable))

-- | Demand the lifted result of the indexed case and extract its Int#.
unboxIntResult :: Expr -> Expr
unboxIntResult e = ECase TMultMany e (TPrim PInt) [intFieldSelector]

-- | The adapter keeps the type of an arbitrary Int# operand.
typeIntResult ::
    Lookup sig d (MkDecl [] [MkCon [SPrimField PInt]]) ->
    HasType sig g operand (TPrim PInt) ->
    HasType sig g (unboxIntResult (boxIntResult d operand)) (TPrim PInt)
typeIntResult ld operand =
    let alg = lookupAlgInd ld
        wrapped = TyCon alg LHere KArgsNil (SlotsPrim operand SlotsNil)
        fieldKind = KArrPrim (KTm TyMatch Refl) KMultMany KMatchability
        selector = TyLam KMultMany fieldKind (TyApp (TyVar EHere) TyMatch) (FreshTyFlag Zero (TPrim PInt) Refl)
     in TyCase KMultMany wrapped alg KArgsNil PrimitiveResult (AltsCons (SlotMultsPrim SlotMultsNil) selector AltsNil)

-- | While the operand steps, evaluation of the adapter takes that step in I#.
intResultFieldStep :: PrimFieldReduction sig g e e' -> Step sig g (unboxIntResult (boxIntResult d e)) (unboxIntResult (boxIntResult d e'))
intResultFieldStep s = SCaseScrut (SConField (FieldHere s))

-- | After the operand reaches a literal, the case and two beta steps return it.
reduceIntResult ::
    forall {sig} {g} {e} {n} d.
    Star (PrimFieldReduction sig g) e (ELit (LInt n)) ->
    StepsTo sig g (unboxIntResult (boxIntResult d e)) (ELit (LInt n))
reduceIntResult StarRefl = StarStep (SCase (ReadyPrim ReadyEnd) LHere) (StarStep SBeta (StarStep SBeta StarRefl))
reduceIntResult (StarStep step rest) = StarStep (intResultFieldStep step) (reduceIntResult @d rest)

-- | The existing erasure simulation retains the strict field and its extraction.
eraseIntResult ::
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (d :: Nat) (e :: Expr) ->
    Lookup sig d (MkDecl [] [MkCon [SPrimField PInt]]) ->
    HasType sig [] e (TPrim PInt) ->
    Star (PrimFieldReduction sig []) e (ELit (LInt n)) ->
    RStepsTo (eraseTerm (unboxIntResult (boxIntResult d e))) (eraseTerm (ELit (LInt n)))
eraseIntResult sig ws d e ld operand trace =
    eraseSteps sig ws (ECase TMultMany (ECon d Zero [] [TagPrim] [] [] [e]) (TPrim PInt) [intFieldSelector]) (typeIntResult ld operand) (reduceIntResult trace)

-- | At a ready constructor, only the selected alternative supplies the operand.
selectIntResult ::
    StepsTo sig g scrut (ECon d tag ts ord xs kos es) ->
    FieldsReady ELit ord es ->
    Lookup arms tag alt ->
    StepsTo sig g (applyOrd ord alt xs kos es) (boxIntResult box e) ->
    Star (PrimFieldReduction sig g) e (ELit (LInt n)) ->
    StepsTo sig g (unboxIntResult (ECase q scrut (TCon box) arms)) (ELit (LInt n))
selectIntResult scrut ready chosen selected operand =
    starTrans (ncsToSteps (stepsCaseScrut (ncsToSteps (stepsCaseScrut scrut))))
        $ StarStep (SCaseScrut (SCase ready chosen))
        $ starTrans (ncsToSteps (stepsCaseScrut selected)) (reduceIntResult operand)

-- | No other adapter step is possible while the selected operand steps.
intResultDemand ::
    PrimFieldReduction sig g e e' ->
    Step sig g (unboxIntResult (boxIntResult d e)) actual ->
    actual :~: unboxIntResult (boxIntResult d e')
intResultDemand operand actual = stepUnique actual (intResultFieldStep operand)

-- | An Int# application that takes the same step again when demanded.
intResultLoop :: Expr
intResultLoop = EApp (EFix intFieldType (EVar Zero)) (EMatch Matchable)

-- | The looping operand has the same Int# type as a finite operand.
typeIntResultLoop :: HasType sig g intResultLoop (TPrim PInt)
typeIntResultLoop = TyApp (TyFix (KArrPrim (KTm TyMatch Refl) KMultMany KMatchability) (TyVar EHere)) TyMatch

-- | The erased box of the looping operand cannot reach a value.
intResultLoopNoValue :: RStepsTo (eraseTerm (unboxIntResult (boxIntResult d intResultLoop))) v -> RValue v -> Absurd
intResultLoopNoValue StarRefl value = rValueNoStep value (RSCaseScrut (RSConField (FieldHere (RSAppL RSFix))))
intResultLoopNoValue (StarStep step rest) value = case rStepUnique step (RSCaseScrut (RSConField (FieldHere (RSAppL RSFix)))) of
    Refl -> intResultLoopNoValue rest value
