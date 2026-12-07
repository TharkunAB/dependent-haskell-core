{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Concrete Surface Dependent Haskell demonstration programs.

Every program in this module is written in the named-binder surface AST
("DHCore.Dep.Surface.AST") using bijective base-2 ASCII identifiers and
elaborates to a verified closed 'HasType' witness (or serves as a negative
control rejected by "DHCore.Dep.Surface.Elaborate").
-}
module DHCore.Dep.Surface.Demo (
    -- * Reusable surface names
    nmBool (..),
    nmFalse (..),
    nmTrue (..),
    nmNat (..),
    nmZ (..),
    nmS (..),
    nmTag (..),
    nmMkTag (..),
    nmVec (..),
    nmVNil (..),
    nmVCons (..),
    nmAge (..),
    nmMkAge (..),
    nmCmp (..),
    nmMkLt (..),
    nmNot (..),
    nmPlus (..),
    nmEqPlus (..),
    nmTagFn (..),
    nmHeadVec (..),
    nmTailVec (..),
    nmId (..),

    -- * Reusable surface declarations
    declBool (..),
    declNat (..),
    declTag (..),
    declVec (..),
    declAge (..),
    declCmp (..),

    -- * Positive verified surface programs
    progBoolNot (..),
    progPlusTag (..),
    progVecHead (..),
    progVecTail (..),
    progNewtypeAge (..),
    progRetainedCmp (..),
    progSysFId (..),
    modWithAssumed (..),

    -- * Negative control surface programs
    progBadIllTyped (..),
    progBadUnknownVar (..),
    progBadMissingAlt (..),
    progBadAssumed (..),
) where

import DHCore.Dep.Prim (Binary (..))
import DHCore.Dep.Surface.AST
import DHCore.Dep.Syntax (RetVis (..))
import Data.Nat.Dependent (Nat (..))

--------------------------------------------------------------------------------
-- Bijective base-2 ASCII code points for human-readable surface names
--------------------------------------------------------------------------------

chA, chB, chC, chF, chL, chM, chN, chS, chT, chV, chZ :: Binary
chA = B1 (B2 (B1 (B1 (B1 (B1 BZero)))))
chB = B2 (B2 (B1 (B1 (B1 (B1 BZero)))))
chC = B1 (B1 (B2 (B1 (B1 (B1 BZero)))))
chF = B2 (B2 (B2 (B1 (B1 (B1 BZero)))))
chL = B2 (B1 (B2 (B2 (B1 (B1 BZero)))))
chM = B1 (B2 (B2 (B2 (B1 (B1 BZero)))))
chN = B2 (B2 (B2 (B2 (B1 (B1 BZero)))))
chS = B1 (B1 (B2 (B1 (B2 (B1 BZero)))))
chT = B2 (B1 (B2 (B1 (B2 (B1 BZero)))))
chV = B2 (B2 (B2 (B1 (B2 (B1 BZero)))))
chZ = B2 (B2 (B1 (B2 (B2 (B1 BZero)))))

cha, chb, chc, chd, che, chg, chh, chi, chk, chl, chm, chn, cho, chp, chq, chr, chs, cht, chu, chv, chx, chy, chz, ch_ :: Binary
cha = B1 (B2 (B1 (B1 (B1 (B2 BZero)))))
chb = B2 (B2 (B1 (B1 (B1 (B2 BZero)))))
chc = B1 (B1 (B2 (B1 (B1 (B2 BZero)))))
chd = B2 (B1 (B2 (B1 (B1 (B2 BZero)))))
che = B1 (B2 (B2 (B1 (B1 (B2 BZero)))))
chg = B1 (B1 (B1 (B2 (B1 (B2 BZero)))))
chh = B2 (B1 (B1 (B2 (B1 (B2 BZero)))))
chi = B1 (B2 (B1 (B2 (B1 (B2 BZero)))))
chk = B1 (B1 (B2 (B2 (B1 (B2 BZero)))))
chl = B2 (B1 (B2 (B2 (B1 (B2 BZero)))))
chm = B1 (B2 (B2 (B2 (B1 (B2 BZero)))))
chn = B2 (B2 (B2 (B2 (B1 (B2 BZero)))))
cho = B1 (B1 (B1 (B1 (B2 (B2 BZero)))))
chp = B2 (B1 (B1 (B1 (B2 (B2 BZero)))))
chq = B1 (B2 (B1 (B1 (B2 (B2 BZero)))))
chr = B2 (B2 (B1 (B1 (B2 (B2 BZero)))))
chs = B1 (B1 (B2 (B1 (B2 (B2 BZero)))))
cht = B2 (B1 (B2 (B1 (B2 (B2 BZero)))))
chu = B1 (B2 (B2 (B1 (B2 (B2 BZero)))))
chv = B2 (B2 (B2 (B1 (B2 (B2 BZero)))))
chx = B2 (B1 (B1 (B2 (B2 (B2 BZero)))))
chy = B1 (B2 (B1 (B2 (B2 (B2 BZero)))))
chz = B2 (B2 (B1 (B2 (B2 (B2 BZero)))))
ch_ = B1 (B1 (B1 (B1 (B1 (B2 BZero)))))

--------------------------------------------------------------------------------
-- Named identifiers
--------------------------------------------------------------------------------

nmBool :: Name
nmBool = MkName (chB : cho : cho : chl : [])

nmFalse :: Name
nmFalse = MkName (chF : cha : chl : chs : che : [])

nmTrue :: Name
nmTrue = MkName (chT : chr : chu : che : [])

nmNat :: Name
nmNat = MkName (chN : cha : cht : [])

nmZ :: Name
nmZ = MkName (chZ : [])

nmS :: Name
nmS = MkName (chS : [])

nmTag :: Name
nmTag = MkName (chT : cha : chg : [])

nmMkTag :: Name
nmMkTag = MkName (chM : chk : chT : cha : chg : [])

nmVec :: Name
nmVec = MkName (chV : che : chc : [])

nmVNil :: Name
nmVNil = MkName (chV : chN : chi : chl : [])

nmVCons :: Name
nmVCons = MkName (chV : chC : cho : chn : chs : [])

nmAge :: Name
nmAge = MkName (chA : chg : che : [])

nmMkAge :: Name
nmMkAge = MkName (chM : chk : chA : chg : che : [])

nmCmp :: Name
nmCmp = MkName (chC : chm : chp : [])

nmMkLt :: Name
nmMkLt = MkName (chM : chk : chL : cht : [])

nmNot :: Name
nmNot = MkName (chn : cho : cht : [])

nmPlus :: Name
nmPlus = MkName (chp : chl : chu : chs : [])

nmEqPlus :: Name
nmEqPlus = MkName (che : chq : ch_ : chp : chl : chu : chs : [])

nmTagFn :: Name
nmTagFn = MkName (cht : cha : chg : [])

nmHeadVec :: Name
nmHeadVec = MkName (chh : che : cha : chd : chV : che : chc : [])

nmTailVec :: Name
nmTailVec = MkName (cht : cha : chi : chl : chV : che : chc : [])

nmId :: Name
nmId = MkName (chi : chd : [])

nmA, nmB, nmC, nmK, nmM, nmN, nmT, nmX, nmXs, nmY, nmZVar, nmAssumed, nmUnbound :: Name
nmA = MkName (cha : [])
nmB = MkName (chb : [])
nmC = MkName (chc : [])
nmK = MkName (chk : [])
nmM = MkName (chm : [])
nmN = MkName (chn : [])
nmT = MkName (cht : [])
nmX = MkName (chx : [])
nmXs = MkName (chx : chs : [])
nmY = MkName (chy : [])
nmZVar = MkName (chz : [])
nmAssumed = MkName (cha : chs : chs : chu : chm : che : chd : [])
nmUnbound = MkName (chv : [])

--------------------------------------------------------------------------------
-- Reusable declarations
--------------------------------------------------------------------------------

-- | @data Bool = False | True@.
declBool :: SDecl
declBool = SDataDecl nmBool [] (SCon nmFalse [] : SCon nmTrue [] : [])

-- | @data Nat = Z | S Nat@.
declNat :: SDecl
declNat = SDataDecl nmNat [] (SCon nmZ [] : SCon nmS (SSField STMultMany (STCon nmNat) : []) : [])

-- | @data Tag (n :: Nat) = MkTag Bool@.
declTag :: SDecl
declTag =
    SDataDecl
        nmTag
        (SParam nmN (SKTy (STCon nmNat)) : [])
        (SCon nmMkTag (SSField STMultMany (STCon nmBool) : []) : [])

-- | @data Vec (a :: Type) (n :: Nat) where VNil :: (n ~ 'Z) => Vec a n; VCons :: forall (m :: Nat). (n ~ 'S m) => a -> Vec a m -> Vec a n@.
declVec :: SDecl
declVec =
    SDataDecl
        nmVec
        (SParam nmA SKType : SParam nmN (SKTy (STCon nmNat)) : [])
        ( SCon nmVNil (SSEq Nothing (STVar nmN) (STPro nmZ [] []) : [])
            : SCon
                nmVCons
                ( SSEx nmM (SKTy (STCon nmNat))
                    : SSEq Nothing (STVar nmN) (STPro nmS [] (STVar nmM : []))
                    : SSField STMultMany (STVar nmA)
                    : SSField STMultMany (sTConApp nmVec (STVar nmA : STVar nmM : []))
                    : []
                )
            : []
        )

-- | @newtype Age = MkAge Nat@.
declAge :: SDecl
declAge = SNewDecl nmAge [] nmMkAge (STCon nmNat)

-- | @data Cmp (n :: Nat) where MkLt :: foreach (z :: Nat) -> (n ~ 'S z) => Bool -> Cmp n@.
declCmp :: SDecl
declCmp =
    SDataDecl
        nmCmp
        (SParam nmN (SKTy (STCon nmNat)) : [])
        ( SCon
            nmMkLt
            ( SSRField STMultMany nmZVar (STCon nmNat)
                : SSEq Nothing (STVar nmN) (STPro nmS [] (STVar nmZVar : []))
                : SSField STMultMany (STCon nmBool)
                : []
            )
            : []
        )

--------------------------------------------------------------------------------
-- Positive verified surface programs
--------------------------------------------------------------------------------

-- | @not False@ (evaluates to @True :: Bool@; also checked at compile time).
progBoolNot :: SProgram
progBoolNot =
    let boolTy = STCon nmBool
        notDef =
            SDefOpaque
                nmNot
                (STArr boolTy boolTy)
                ( SELam
                    STMultMany
                    nmB
                    boolTy
                    ( SECase
                        STMultMany
                        (SEVar nmB)
                        boolTy
                        boolTy
                        ( SAlt nmTrue [] (sCon nmFalse [] [])
                            : SAlt nmFalse [] (sCon nmTrue [] [])
                            : []
                        )
                    )
                )
     in SProgram (declBool : []) (notDef : []) (SEApp (SEVar nmNot) (sCon nmFalse [] []))

-- | Fuel constant 20 as Peano 'Nat' (1-arg helper avoids 0-arg CAF in promoted contexts).
fuel20 :: Nat -> Nat
fuel20 n = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ n)))))))))))))))))))

{- | Transparent @plus :: Nat -> Nat -> Nat@, dependent @tag :: foreach (n :: Nat) -> Tag n@
using named 'SECaseR', and a zero-trust 'SCoEval' cast proving
@Tag (plus ('S 'Z) ('S 'Z)) ~ Tag ('S ('S 'Z))@, yielding @False :: Bool@.
-}
progPlusTag :: SProgram
progPlusTag =
    let natTy = STCon nmNat
        boolTy = STCon nmBool
        plusTy = STArr natTy (STArr natTy natTy)
        zeroE = sCon nmZ [] []
        succE x = sCon nmS [] (x : [])
        oneE = succE zeroE
        twoE = succE oneE
        proZ = STPro nmZ [] []
        proS x = STPro nmS [] (x : [])
        tagTy x = sTConApp nmTag (x : [])
        plusBody =
            SEFix
                nmPlus
                plusTy
                ( SELam
                    STMultMany
                    nmX
                    natTy
                    ( SELam
                        STMultMany
                        nmY
                        natTy
                        ( SECase
                            STMultMany
                            (SEVar nmX)
                            natTy
                            natTy
                            ( SAlt nmZ [] (SEVar nmY)
                                : SAlt nmS (nmK : []) (succE (sEApps (SEVar nmPlus) (SEVar nmK : SEVar nmY : [])))
                                : []
                            )
                        )
                    )
                )
        plusDef = SDefTransparent nmPlus nmEqPlus plusTy plusBody
        tagDef =
            SDefOpaque
                nmTagFn
                (STPi Required nmN natTy (tagTy (STVar nmN)))
                ( SELamR
                    Required
                    STMultMany
                    nmN
                    natTy
                    ( SECaseR
                        STMultMany
                        (SEVar nmN)
                        natTy
                        (tagTy (STVar nmN))
                        ( SAltR
                            nmZ
                            []
                            nmC
                            ( SECast
                                (sCon nmMkTag (proZ : []) (sCon nmTrue [] [] : []))
                                (SCoCon nmTag (SCoSym (SCoVar nmC) : []))
                            )
                            : SAltR
                                nmS
                                (nmM : [])
                                nmC
                                ( SECast
                                    (sCon nmMkTag (proS (STVar nmM) : []) (sCon nmFalse [] [] : []))
                                    (SCoCon nmTag (SCoSym (SCoVar nmC) : []))
                                )
                            : []
                        )
                    )
                )
        -- Call @tag (plus 1 1)@, cast @Tag (plus 1 1)@ to @Tag 2@ via 'SCoEval', and unpack Bool.
        sumExpr = sEApps (SEVar nmPlus) (oneE : oneE : [])
        castTag =
            SECast
                (SEApp (SEVar nmTagFn) sumExpr)
                (SCoCon nmTag (SCoEval (fuel20 Zero) sumExpr : []))
        entry =
            SECase
                STMultMany
                castTag
                (tagTy (STTm twoE))
                boolTy
                (SAlt nmMkTag (nmB : []) (SEVar nmB) : [])
     in SProgram (declNat : declBool : declTag : []) (plusDef : tagDef : []) entry

{- | GADT @Vec a n@ with @headVec :: forall (a :: Type) (n :: Nat). Vec a ('S n) -> a@
using 'SEAbsurd' in the @VNil@ branch, applied to @VCons True VNil@ (evaluates to @True :: Bool@).
-}
progVecHead :: SProgram
progVecHead =
    let natTy = STCon nmNat
        boolTy = STCon nmBool
        proZ = STPro nmZ [] []
        proS x = STPro nmS [] (x : [])
        vecTy a n = sTConApp nmVec (a : n : [])
        headTy =
            STAll
                nmA
                SKType
                (STAll nmN (SKTy natTy) (STArr (vecTy (STVar nmA) (proS (STVar nmN))) (STVar nmA)))
        headBody =
            SETLam
                nmA
                SKType
                ( SETLam
                    nmN
                    (SKTy natTy)
                    ( SELam
                        STMultMany
                        nmXs
                        (vecTy (STVar nmA) (proS (STVar nmN)))
                        ( SECase
                            STMultMany
                            (SEVar nmXs)
                            (vecTy (STVar nmA) (proS (STVar nmN)))
                            (STVar nmA)
                            ( SAlt nmVNil (nmC : []) (SEAbsurd (STVar nmA) (SCoVar nmC))
                                : SAlt nmVCons (nmM : nmC : nmX : nmT : []) (SEVar nmX)
                                : []
                            )
                        )
                    )
                )
        vnilBool = SECon nmVNil (boolTy : proZ : []) (SArgCo (SCoRefl proZ) : [])
        voneBool =
            SECon
                nmVCons
                (boolTy : proS proZ : [])
                ( SArgTy proZ
                    : SArgCo (SCoRefl (proS proZ))
                    : SArgTm (sCon nmTrue [] [])
                    : SArgTm vnilBool
                    : []
                )
        entry = SEApp (sETApps (SEVar nmHeadVec) (boolTy : proZ : [])) voneBool
     in SProgram (declNat : declBool : declVec : []) (SDefOpaque nmHeadVec headTy headBody : []) entry

{- | GADT @Vec a n@ with @tailVec :: forall (a :: Type) (n :: Nat). Vec a ('S n) -> Vec a n@
using 'SCoNth' to project @n ~ m@ from @'S n ~ 'S m@, yielding @True :: Bool@ via @headVec@.
-}
progVecTail :: SProgram
progVecTail =
    let natTy = STCon nmNat
        boolTy = STCon nmBool
        proZ = STPro nmZ [] []
        proS x = STPro nmS [] (x : [])
        vecTy a n = sTConApp nmVec (a : n : [])
        tailTy =
            STAll
                nmA
                SKType
                (STAll nmN (SKTy natTy) (STArr (vecTy (STVar nmA) (proS (STVar nmN))) (vecTy (STVar nmA) (STVar nmN))))
        tailBody =
            SETLam
                nmA
                SKType
                ( SETLam
                    nmN
                    (SKTy natTy)
                    ( SELam
                        STMultMany
                        nmXs
                        (vecTy (STVar nmA) (proS (STVar nmN)))
                        ( SECase
                            STMultMany
                            (SEVar nmXs)
                            (vecTy (STVar nmA) (proS (STVar nmN)))
                            (vecTy (STVar nmA) (STVar nmN))
                            ( SAlt nmVNil (nmC : []) (SEAbsurd (vecTy (STVar nmA) (STVar nmN)) (SCoVar nmC))
                                : SAlt
                                    nmVCons
                                    (nmM : nmC : nmX : nmT : [])
                                    ( SECast
                                        (SEVar nmT)
                                        (SCoCon nmVec (SCoRefl (STVar nmA) : SCoSym (SCoNth Zero (SCoVar nmC)) : []))
                                    )
                                : []
                            )
                        )
                    )
                )
        headTy =
            STAll
                nmA
                SKType
                (STAll nmN (SKTy natTy) (STArr (vecTy (STVar nmA) (proS (STVar nmN))) (STVar nmA)))
        headBody =
            SETLam
                nmA
                SKType
                ( SETLam
                    nmN
                    (SKTy natTy)
                    ( SELam
                        STMultMany
                        nmXs
                        (vecTy (STVar nmA) (proS (STVar nmN)))
                        ( SECase
                            STMultMany
                            (SEVar nmXs)
                            (vecTy (STVar nmA) (proS (STVar nmN)))
                            (STVar nmA)
                            ( SAlt nmVNil (nmC : []) (SEAbsurd (STVar nmA) (SCoVar nmC))
                                : SAlt nmVCons (nmM : nmC : nmX : nmT : []) (SEVar nmX)
                                : []
                            )
                        )
                    )
                )
        vnilBool = SECon nmVNil (boolTy : proZ : []) (SArgCo (SCoRefl proZ) : [])
        v1 =
            SECon
                nmVCons
                (boolTy : proS proZ : [])
                ( SArgTy proZ
                    : SArgCo (SCoRefl (proS proZ))
                    : SArgTm (sCon nmTrue [] [])
                    : SArgTm vnilBool
                    : []
                )
        v2 =
            SECon
                nmVCons
                (boolTy : proS (proS proZ) : [])
                ( SArgTy (proS proZ)
                    : SArgCo (SCoRefl (proS (proS proZ)))
                    : SArgTm (sCon nmFalse [] [])
                    : SArgTm v1
                    : []
                )
        entry =
            SEApp
                (sETApps (SEVar nmHeadVec) (boolTy : proZ : []))
                (SEApp (sETApps (SEVar nmTailVec) (boolTy : proS proZ : [])) v2)
     in SProgram
            (declNat : declBool : declVec : [])
            (SDefOpaque nmTailVec tailTy tailBody : SDefOpaque nmHeadVec headTy headBody : [])
            entry

-- | Newtype wrap and unwrap round-trip: @unAge (MkAge (S Z)) :: Nat@.
progNewtypeAge :: SProgram
progNewtypeAge =
    let oneE = sCon nmS [] (sCon nmZ [] [] : [])
        entry = SENewUnwrap nmAge [] (SENewWrap nmMkAge [] oneE)
     in SProgram (declNat : declAge : []) [] entry

-- | Retained-field GADT constructor @Cmp@ matched with 'SECase' (evaluates to @True :: Bool@).
progRetainedCmp :: SProgram
progRetainedCmp =
    let boolTy = STCon nmBool
        proZ = STPro nmZ [] []
        proS x = STPro nmS [] (x : [])
        cmpOneTy = sTConApp nmCmp (proS proZ : [])
        ltVal =
            SECon
                nmMkLt
                (proS proZ : [])
                ( SArgTm (sCon nmZ [] [])
                    : SArgCo (SCoRefl (proS proZ))
                    : SArgTm (sCon nmTrue [] [])
                    : []
                )
        entry =
            SECase
                STMultMany
                ltVal
                cmpOneTy
                boolTy
                (SAlt nmMkLt (nmZVar : nmC : nmB : []) (SEVar nmB) : [])
     in SProgram (declNat : declBool : declCmp : []) [] entry

-- | Impredicative System F self-application: @id \@(forall a. a -> a) id@.
progSysFId :: SProgram
progSysFId =
    let idTy = STAll nmA SKType (STArr (STVar nmA) (STVar nmA))
        idBody = SETLam nmA SKType (SELam STMultMany nmX (STVar nmA) (SEVar nmX))
        entry = SEApp (SETApp (SEVar nmId) idTy) (SEVar nmId)
     in SProgram [] (SDefOpaque nmId idTy idBody : []) entry

-- | Surface module containing an explicit assumed declaration (for 'elaborateModuleWithAssumptions').
modWithAssumed :: SModule
modWithAssumed =
    let boolTy = STCon nmBool
     in SModule
            (declBool : [])
            ( SDefAssumed nmAssumed boolTy
                : SDefOpaque nmNot boolTy (SEVar nmAssumed)
                : []
            )

--------------------------------------------------------------------------------
-- Negative controls
--------------------------------------------------------------------------------

-- | Negative control: ill-typed application @/\\a. \\(x :: a). x x@.
progBadIllTyped :: SProgram
progBadIllTyped =
    SProgram [] [] (SETLam nmA SKType (SELam STMultMany nmX (STVar nmA) (SEApp (SEVar nmX) (SEVar nmX))))

-- | Negative control: unbound variable.
progBadUnknownVar :: SProgram
progBadUnknownVar = SProgram (declBool : []) [] (SEVar nmUnbound)

-- | Negative control: case missing the @True@ constructor arm.
progBadMissingAlt :: SProgram
progBadMissingAlt =
    let boolTy = STCon nmBool
     in SProgram
            (declBool : [])
            []
            ( SECase
                STMultMany
                (sCon nmFalse [] [])
                boolTy
                boolTy
                (SAlt nmFalse [] (sCon nmTrue [] []) : [])
            )

-- | Negative control: complete program containing an assumed declaration.
progBadAssumed :: SProgram
progBadAssumed =
    SProgram
        (declBool : [])
        (SDefAssumed nmAssumed (STCon nmBool) : [])
        (SEVar nmAssumed)
