{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Typing and indexing of ordinary fields in a structural branch.
module DHCore.Dep.Logical.FixDataFields (
    FieldChoice (..),
    CodeChoice (..),
    constructorChoice,
    UniformFields (..),
    FieldTypes (..),
    selectFieldTypes,
    shiftUniformFields,
    typeFields,
    OrdinaryCon (..),
    ordinaryCon,
    FixAltsShape (..),
    BranchShape (..),
    actDropTy,
    checkFixAltsShape,
    selectBranchShape,
    actFixAltsShape,
    fixAltScope,
) where

import DHCore.Arith (LE (LEZero), eqNatRefl, leRefl)
import DHCore.Dep.Eq (eqTy)
import DHCore.Dep.Logical.FixDataAct (FieldsThrough (..), FixAltScope (..), actStructuralAlts (..))
import DHCore.Dep.Logical.FixDataSteps (LamArgs (..), argsSteps, betaField, bindArg (..), bindArgs (..), bindArgsCons, bindArgsNil, ordinaryTags (..))
import DHCore.Dep.Logical.FixDataSyntax (DataFixAlt (..))
import DHCore.Dep.Logical.FixNat (appSL (..), lamsLenMono, lamsLenShift, shiftTyNComm)
import DHCore.Dep.Logical.FixNatAct (actLamBs (..), lamsLenAct)
import DHCore.Dep.Logical.FixNatSyntax (LamB (..), lamsE (..), lamsLen (..), shiftLamBs (..))
import DHCore.Dep.Logical.NbE (SubList (..), plusZeroR')
import DHCore.Dep.Logical.Open.FixNat (actTyAtConsShift)
import DHCore.Dep.Logical.Open.Steps (preserveNcs)
import DHCore.Dep.Logical.Skeleton (CompiledDecl (..), KeptParamEnv, OpenSkel (OSMatch), PosCode (PCSelf), SlotsCompileRes (..), compileCons (..), compileDecl (..), compileDeclCase (..), compilePosTy (..), compileSlots (..), consDeclCodes (..), consSlotCode (..), declCodes (..), declResCodes (..), keptParamEnv (..), lookupDeclAtSound, mentionsDeclTy (..), posResBases (..), posResCode (..), slotsResBases (..), slotsResCodes (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..), actTyShift, lenSL (..))
import DHCore.Dep.Logical.SubActionCon (actEAtLam)
import DHCore.Dep.Sig (Con (..), Decl (..), Is (..), Lookup (..), RoleTable, Sig, Slot (..), lookupVal, rolesOf (..), slotOrder (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Entry, HasType (..), SlotsOk (..), WfSig)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Dependent.Properties (eqNatMaybe)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Select only ordinary fields whose declared type is headed by @d@.
type FieldChoice :: Nat -> List Slot -> List Bool -> Type
data FieldChoice d slots chosen where
    NoFields :: FieldChoice d [] []
    SkipField :: FieldChoice d slots chosen -> FieldChoice d (SField m t : slots) (False : chosen)
    TakeField ::
        mentionsDeclTy d t :~: True ->
        tConSpine t :~: IsConSpine d ts ->
        FieldChoice d slots chosen ->
        FieldChoice d (SField m t : slots) (True : chosen)

-- | Each selected code is a direct occurrence of the datatype.
type CodeChoice :: List PosCode -> List Bool -> Type
data CodeChoice codes chosen where
    NoCodes :: CodeChoice [] []
    SkipCode :: CodeChoice codes chosen -> CodeChoice (c : codes) (False : chosen)
    TakeCode :: CodeChoice codes chosen -> CodeChoice (PCSelf : codes) (True : chosen)

-- | The code projection commutes with adding a field.
slotCodesCons ::
    foreach (p :: PosCode) (compiled :: SlotsCompileRes) ->
    slotsResCodes (consSlotCode p compiled) :~: (p : slotsResCodes compiled)
slotCodesCons _ (MkSlotsCompileRes _ _) = Refl

-- | The code projection commutes with adding a constructor.
declCodesCons ::
    foreach (codes :: List PosCode) (compiled :: CompiledDecl) ->
    declResCodes (consDeclCodes codes compiled) :~: (codes : declResCodes compiled)
declCodesCons _ (MkCompiledDecl _ _) = Refl

-- | Compiling the chosen constructor fields gives a direct code at each selection.
slotsChoice ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (env :: KeptParamEnv) (bases :: List OpenSkel) (slots :: List Slot) ->
    FieldChoice d slots chosen ->
    CodeChoice (slotsResCodes (compileSlots sig rt d env bases slots)) chosen
slotsChoice _ _ _ _ _ [] NoFields = NoCodes
slotsChoice sig rt d env bases (SField _ t : slots) (SkipField rest) =
    let compiled = compilePosTy sig rt d env bases t
        next = posResBases compiled
     in case slotCodesCons (posResCode compiled) (compileSlots sig rt d (OSMatch : env) next slots) of
            Refl -> SkipCode (slotsChoice sig rt d (OSMatch : env) next slots rest)
slotsChoice sig rt d env bases (SField _ _ : slots) (TakeField Refl Refl rest) =
    case eqNatRefl d of
        Refl -> case slotCodesCons PCSelf (compileSlots sig rt d (OSMatch : env) bases slots) of
            Refl -> TakeCode (slotsChoice sig rt d (OSMatch : env) bases slots rest)

-- | The field codes at the constructor index come from that constructor's slots.
consChoice ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) (env :: KeptParamEnv) (bases :: List OpenSkel) (cs :: List Con) ->
    Lookup cs j (MkCon slots) ->
    Lookup (declResCodes (compileCons sig rt d env bases cs)) j codes ->
    FieldChoice d slots chosen ->
    CodeChoice codes chosen
consChoice _ _ _ _ _ [] con _ _ = case con of {}
consChoice sig rt d env bases (MkCon slots : cs) con code fields =
    let compiled = compileSlots sig rt d env bases slots
        next = slotsResBases compiled
     in case declCodesCons (slotsResCodes compiled) (compileCons sig rt d env next cs) of
            Refl -> case con of
                LHere -> case code of
                    LHere -> slotsChoice sig rt d env bases slots fields
                LThere c -> case code of
                    LThere l -> consChoice sig rt d env next cs c l fields

-- | Align the syntax-side selection with the semantic constructor's fields.
constructorChoice ::
    foreach (sig :: Sig) (rt :: RoleTable) (d :: Nat) ->
    Lookup sig d (MkDecl ks cs) ->
    Lookup cs j (MkCon slots) ->
    Lookup (declCodes sig rt d) j codes ->
    FieldChoice d slots chosen ->
    CodeChoice codes chosen
constructorChoice sig rt d ld con code fields =
    case lookupDeclAtSound sig ld of
        Refl -> case lookupVal sig ld of
            Is (MkDecl ks cs) ->
                consChoice sig rt d (keptParamEnv ks (rolesOf rt d)) [] cs con code fields

-- | The type of each field after the preceding fields are bound.
type FieldTyping :: Sig -> List Entry -> Nat -> SubList -> List LamB -> Expr -> List Expr -> Ty -> Type
data FieldTyping sig g n sl bs body es r where
    TypedEnd :: HasType sig g (actEAt n Zero sl body) r -> FieldTyping sig g n sl [] body [] r
    TypedField ::
        HasType sig g e (actTyAt n Zero sl t) ->
        FieldTyping sig g n (bindArg e sl) bs body es r ->
        FieldTyping sig g n sl (MkLamB m mp t : bs) body (e : es) r

data TypedHead sig g e where
    TypedHead :: HasType sig g e t -> TypedHead sig g e

-- | Recover a typing derivation for the prefix of an ordinary application.
appHead :: foreach (f :: Expr) (es :: List Expr) -> HasType sig g (applyArgs f es) r -> TypedHead sig g f
appHead _ [] d = TypedHead d
appHead f (e : es) d =
    case appHead (EApp f e) es d of
        TypedHead (TyApp df _) -> TypedHead df
        TypedHead (TyAppR df _) -> TypedHead df

-- | A term lambda imposes its annotation on its applied argument.
appLamArg :: HasType sig g (EApp (ELam m mp a b) e) r -> HasType sig g e a
appLamArg (TyApp (TyLam _ _ _ _) de) = de
appLamArg (TyAppR df _) = case df of {}

-- | The body keeps its result type across the beta steps of the fields.
typeFields ::
    forall r.
    foreach (sig :: Sig) (g :: List Entry) ->
    WfSig sig ->
    foreach (n :: Nat) (sl :: SubList) (bs :: List LamB) (body :: Expr) (es :: List Expr) ->
    LamArgs bs es ->
    HasType sig g (applyArgs (actEAt n Zero sl (lamsE bs body)) es) r ->
    FieldTyping sig g n sl bs body es r
typeFields _ _ _ _ sl [] _ [] NoArgs d = case bindArgsNil sl of Refl -> TypedEnd d
typeFields sig g ws n sl (MkLamB m mp t : bs) body (e : es) (OneArg args) d =
    case actEAtLam n Zero sl m mp t (lamsE bs body) of
        Refl ->
            case appHead (EApp (ELam m (actTyAt n Zero sl mp) (actTyAt n Zero sl t) (actEAt n (Succ Zero) sl (lamsE bs body))) e) es d of
                TypedHead dHead ->
                    TypedField
                        (appLamArg dHead)
                        ( typeFields
                            sig
                            g
                            ws
                            n
                            (bindArg e sl)
                            bs
                            body
                            es
                            args
                            ( preserveNcs
                                sig
                                g
                                ws
                                (applyArgs (ELam m (actTyAt n Zero sl mp) (actTyAt n Zero sl t) (actEAt n (Succ Zero) sl (lamsE bs body))) (e : es))
                                (applyArgs (actEAt n Zero (bindArg e sl) (lamsE bs body)) es)
                                d
                                (argsSteps es (betaField n sl m mp t (lamsE bs body) e))
                            )
                        )

-- | Each chosen argument has the datatype weakened by its enclosing binders.
type UniformFields :: Ty -> Nat -> List LamB -> List Bool -> List Nat -> Type
data UniformFields a k bs mask ps where
    UniformEnd :: UniformFields a k [] [] []
    UniformSkip :: UniformFields a (Succ k) bs mask ps -> UniformFields a k (b : bs) (False : mask) ps
    UniformSelect ::
        UniformFields a (Succ k) bs mask ps ->
        UniformFields a k (MkLamB m mp (shiftTyN k a) : bs) (True : mask) (lamsLen Zero bs : ps)

-- | Repeated zero-cutoff shifts can move one shift to the start.
shiftUniformHead :: foreach (k :: Nat) (a :: Ty) -> shiftTyN k (shiftTy Zero a) :~: shiftTyN (Succ k) a
shiftUniformHead Zero _ = Refl
shiftUniformHead (Succ k) a = case shiftUniformHead k a of Refl -> Refl

-- | Inserting the self binder preserves the domain type of each chosen field.
shiftUniformFields ::
    foreach (a :: Ty) (k :: Nat) (bs :: List LamB) ->
    UniformFields a k bs mask ps ->
    UniformFields a (Succ k) (shiftLamBs k bs) mask ps
shiftUniformFields _ _ [] UniformEnd = UniformEnd
shiftUniformFields a k (MkLamB _ _ _ : bs) (UniformSkip fs) =
    UniformSkip (shiftUniformFields a (Succ k) bs fs)
shiftUniformFields a k (MkLamB _ _ _ : bs) (UniformSelect fs) =
    case plusZeroR' k of
        Refl -> case shiftTyNComm k Zero a of
            Refl -> case shiftUniformHead k a of
                Refl -> case lamsLenShift Zero (Succ k) bs of
                    Refl -> UniformSelect (shiftUniformFields a (Succ k) bs fs)

-- | The exact type of each selected term.
type FieldTypes :: Sig -> List Entry -> Ty -> List Bool -> List Expr -> Type
data FieldTypes sig g a mask es where
    FieldTypeEnd :: FieldTypes sig g a [] []
    FieldTypeSkip :: FieldTypes sig g a mask es -> FieldTypes sig g a (False : mask) (e : es)
    FieldTypeSelect :: HasType sig g e a -> FieldTypes sig g a mask es -> FieldTypes sig g a (True : mask) (e : es)

-- | Substituting for entries added at the front leaves the outer type alone.
actDropTy ::
    foreach (n :: Nat) (pre :: SubList) (rest :: SubList) (a :: Ty) ->
    actTyAt n Zero (appSL pre rest) (shiftTyN (lenSL pre) a) :~: actTyAt n Zero rest a
actDropTy _ SLNil _ _ = Refl
actDropTy n (SLCons k e pre) rest a =
    case actTyAtConsShift n k e (appSL pre rest) (shiftTyN (lenSL pre) a) of
        Refl -> actDropTy n pre rest a

-- | Extract the scrutinee-domain typing only at the selected fields.
selectFieldTypes ::
    foreach (n :: Nat) (a :: Ty) (pre :: SubList) (rest :: SubList) (bs :: List LamB) (es :: List Expr) ->
    LamArgs bs es ->
    UniformFields a (lenSL pre) bs mask ps ->
    FieldTyping sig g n (appSL pre rest) bs body es r ->
    FieldTypes sig g (actTyAt n Zero rest a) mask es
selectFieldTypes _ _ _ _ [] [] NoArgs UniformEnd (TypedEnd _) = FieldTypeEnd
selectFieldTypes n a pre rest (MkLamB _ _ _ : bs) (e : es) (OneArg args) (UniformSkip fs) (TypedField _ ds) =
    FieldTypeSkip (selectFieldTypes n a (bindArg e pre) rest bs es args fs ds)
selectFieldTypes n a pre rest (MkLamB _ _ _ : bs) (e : es) (OneArg args) (UniformSelect fs) (TypedField dt ds) =
    case actDropTy n pre rest a of
        Refl -> FieldTypeSelect dt (selectFieldTypes n a (bindArg e pre) rest bs es args fs ds)

-- | A constructor with only ordinary term slots.
type OrdinaryCon :: List LamB -> List SlotTag -> List Ty -> List RArg -> List Expr -> Type
data OrdinaryCon bs ord xs kos es where
    OrdinaryCon :: LamArgs bs es -> OrdinaryCon bs (ordinaryTags es) [] [] es

-- | Check alignment of the fields and lambdas using the common selection.
ordinaryCon ::
    FieldChoice d slots mask ->
    UniformFields a k bs mask ps ->
    SlotsOk sig g slots xs kos es env ->
    OrdinaryCon bs (slotOrder slots) xs kos es
ordinaryCon NoFields UniformEnd SlotsNil = OrdinaryCon NoArgs
ordinaryCon (SkipField fs) (UniformSkip bs) (SlotsField _ ok) =
    case ordinaryCon fs bs ok of OrdinaryCon args -> OrdinaryCon (OneArg args)
ordinaryCon (TakeField _ _ fs) (UniformSelect bs) (SlotsField _ ok) =
    case ordinaryCon fs bs ok of OrdinaryCon args -> OrdinaryCon (OneArg args)

-- | One ordinary alternative for every declared constructor.
type FixAltsShape :: Nat -> Ty -> Nat -> List Con -> List DataFixAlt -> Type
data FixAltsShape d a t cs alts where
    FixAltsEnd :: FixAltsShape d a t [] []
    FixAltsCons ::
        FieldChoice d slots mask ->
        UniformFields a (Succ t) bs mask ps ->
        FixAltsShape d a t cs alts ->
        FixAltsShape d a t (MkCon slots : cs) (MkDataFixAlt bs ps e : alts)

-- | The field binders and recursive indices of the selected branch.
type BranchShape :: Nat -> Ty -> Nat -> List DataFixAlt -> Nat -> List Slot -> Type
data BranchShape d a t alts j slots where
    BranchShape ::
        Is bs ->
        Is ps ->
        Is e ->
        Lookup alts j (MkDataFixAlt bs ps e) ->
        FieldChoice d slots mask ->
        UniformFields a (Succ t) bs mask ps ->
        BranchShape d a t alts j slots

-- | Look up the structural branch for the selected constructor.
selectBranchShape ::
    foreach (alts :: List DataFixAlt) ->
    Lookup cs j (MkCon slots) ->
    FixAltsShape d a t cs alts ->
    BranchShape d a t alts j slots
selectBranchShape [] at FixAltsEnd = case at of {}
selectBranchShape (MkDataFixAlt bs ps e : _) LHere (FixAltsCons fields types _) =
    BranchShape (Is bs) (Is ps) (Is e) LHere fields types
selectBranchShape (_ : alts) (LThere at) (FixAltsCons _ _ more) =
    case selectBranchShape alts at more of
        BranchShape bs ps e l fields types -> BranchShape bs ps e (LThere l) fields types

data MatchedFields d a k slots bs ps where
    MatchedFields :: FieldChoice d slots mask -> UniformFields a k bs mask ps -> MatchedFields d a k slots bs ps

-- | Validate field positions against the declaration and the branch annotations.
checkMatchedFields ::
    foreach (d :: Nat) (a :: Ty) (k :: Nat) (slots :: List Slot) (bs :: List LamB) (ps :: List Nat) ->
    Maybe (MatchedFields d a k slots bs ps)
checkMatchedFields _ _ _ [] [] [] = Just (MatchedFields NoFields UniformEnd)
checkMatchedFields d a k (SField _ ty : slots) (MkLamB tm mp t : bs) ps =
    case ps of
        [] -> skipFields d a k slots (MkLamB tm mp t) bs ps
        p : rest -> case eqNatMaybe p (lamsLen Zero bs) of
            Nothing -> skipFields d a k slots (MkLamB tm mp t) bs ps
            Just Refl -> case eqTy t (shiftTyN k a) of
                Nothing -> Nothing
                Just Refl -> case Is (tConSpine ty) of
                    Is (IsConSpine dn _) -> case eqNatMaybe dn d of
                        Nothing -> Nothing
                        Just Refl -> case Is (mentionsDeclTy d ty) of
                            Is False -> Nothing
                            Is True -> case checkMatchedFields d a (Succ k) slots bs rest of
                                Nothing -> Nothing
                                Just (MatchedFields fs us) -> Just (MatchedFields (TakeField Refl Refl fs) (UniformSelect us))
                    _ -> Nothing
checkMatchedFields _ _ _ _ _ _ = Nothing

-- | Leave this field without a recursive hypothesis.
skipFields ::
    foreach (d :: Nat) (a :: Ty) (k :: Nat) (slots :: List Slot) (b :: LamB) (bs :: List LamB) (ps :: List Nat) ->
    Maybe (MatchedFields d a k (SField m ty : slots) (b : bs) ps)
skipFields d a k slots _ bs ps =
    case checkMatchedFields d a (Succ k) slots bs ps of
        Nothing -> Nothing
        Just (MatchedFields fs us) -> Just (MatchedFields (SkipField fs) (UniformSkip us))

-- | Check the alternatives against the same constructor declaration.
checkFixAltsShape ::
    foreach (d :: Nat) (a :: Ty) (t :: Nat) (cs :: List Con) (alts :: List DataFixAlt) ->
    Maybe (FixAltsShape d a t cs alts)
checkFixAltsShape _ _ _ [] [] = Just FixAltsEnd
checkFixAltsShape d a t (MkCon slots : cs) (MkDataFixAlt bs ps _ : alts) =
    case checkMatchedFields d a (Succ t) slots bs ps of
        Nothing -> Nothing
        Just (MatchedFields fs us) -> case checkFixAltsShape d a t cs alts of
            Nothing -> Nothing
            Just rest -> Just (FixAltsCons fs us rest)
checkFixAltsShape _ _ _ _ _ = Nothing

-- | Closing the outer context commutes with weakening a field annotation.
actShiftedTy ::
    foreach (n :: Nat) (k :: Nat) (sl :: SubList) (a :: Ty) ->
    actTyAt n k sl (shiftTyN k a) :~: shiftTyN k (actTyAt n Zero sl a)
actShiftedTy _ Zero _ _ = Refl
actShiftedTy n (Succ k) sl a =
    case actTyShift Zero k n LEZero sl (shiftTyN k a) of
        Refl -> case actShiftedTy n k sl a of Refl -> Refl

-- | The selected fields still have the instantiated scrutinee type.
actUniformFields ::
    foreach (n :: Nat) (k :: Nat) (sl :: SubList) (a :: Ty) (bs :: List LamB) ->
    UniformFields a k bs mask ps ->
    UniformFields (actTyAt n Zero sl a) k (actLamBs n k sl bs) mask ps
actUniformFields _ _ _ _ [] UniformEnd = UniformEnd
actUniformFields n k sl a (MkLamB _ _ _ : bs) (UniformSkip fs) =
    UniformSkip (actUniformFields n (Succ k) sl a bs fs)
actUniformFields n k sl a (MkLamB _ _ _ : bs) (UniformSelect fs) =
    case actShiftedTy n k sl a of
        Refl -> case lamsLenAct Zero n (Succ k) sl bs of
            Refl -> UniformSelect (actUniformFields n (Succ k) sl a bs fs)

-- | Instantiate a structural match in a new semantic context.
actFixAltsShape ::
    foreach (n :: Nat) (t :: Nat) (sl :: SubList) (a :: Ty) (alts :: List DataFixAlt) ->
    FixAltsShape d a t cs alts ->
    FixAltsShape d (actTyAt n Zero sl a) t cs (actStructuralAlts n (Succ t) sl alts)
actFixAltsShape _ _ _ _ [] FixAltsEnd = FixAltsEnd
actFixAltsShape n t sl a (MkDataFixAlt bs _ _ : as) (FixAltsCons fs us rest) =
    FixAltsCons fs (actUniformFields n (Succ t) sl a bs us) (actFixAltsShape n t sl a as rest)

-- | The selected positions are below the surrounding branch depth.
fieldsInScope ::
    foreach (k :: Nat) (bs :: List LamB) ->
    UniformFields a k bs mask ps ->
    FieldsThrough (lamsLen k bs) ps
fieldsInScope _ [] UniformEnd = NoFieldsThrough
fieldsInScope k (_ : bs) (UniformSkip fs) = fieldsInScope (Succ k) bs fs
fieldsInScope k (_ : bs) (UniformSelect fs) =
    OneFieldThrough (lamsLenMono Zero (Succ k) bs LEZero) (fieldsInScope (Succ k) bs fs)

-- | Every recursive call in the match has an in-scope argument.
fixAltScope ::
    foreach (t :: Nat) (alts :: List DataFixAlt) ->
    FixAltsShape d a t cs alts ->
    FixAltScope t alts
fixAltScope _ [] FixAltsEnd = ScopeNil
fixAltScope t (MkDataFixAlt bs _ _ : as) (FixAltsCons _ us rest) =
    ScopeCons (fieldsInScope (Succ t) bs us) (fixAltScope t as rest)
