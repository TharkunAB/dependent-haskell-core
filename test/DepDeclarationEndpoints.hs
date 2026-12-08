-- | Signature validation must follow the actual endpoint selected by its coercion.
module DepDeclarationEndpoints (declarationEndpointTests) where

import DHCore.Dep.Check (checkClosed, wfSig)
import DHCore.Dep.Family.Equation (FamilyRule (..))
import DHCore.Dep.Family.Pattern (FamilyMode (..), FamilyPat (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Con (..), Decl (..), Slot (..))
import Data.Maybe (isJust)
import Data.Nat.Dependent (Nat (..))

formed :: [Decl] -> Bool
formed sg = isJust (wfSig sg)

fixAt :: Ty -> Expr
fixAt a = EFix a (EVar Zero)

con :: Nat -> [Ty] -> Ty
con d = foldl TApp (TCon d)

family :: [Kind] -> Ty -> Decl
family ks rhs = MkFamilyDecl ks ClosedEquations [MkFamilyRule ks (map (const Capture) ks) rhs]

tag, box :: Nat
tag = Succ Zero
box = Succ tag

-- | Returning to the family head avoids a demand for its equation body.
projected :: (Co -> Co) -> Decl -> Bool -> [Decl]
projected select parent cyclic = [family [] rhs, MkDecl [KTy domain] [], parent]
  where
    f = TFam Zero []
    ax = CoFamily Zero Zero [] []
    selected = if cyclic then ax else CoTrans ax (CoSym ax)
    rhs = con tag [TTm (ECast (fixAt f) (select selected))]
    domain = if cyclic then rhs else f

-- | The projected application checks the variable head. The constructor head is rigid.
projectHead :: (Co -> Co) -> Bool -> [Decl]
projectHead select cyclic = [family [fn] rhs, MkDecl [KTy TMatchability, KType] []]
  where
    fn = KFun matchableTy (KTy TMatchability) (KFun matchableTy KType KType)
    h = if cyclic then TVar Zero else TCon tag
    ax = CoFamily Zero Zero [TVar Zero] [TVar Zero]
    keep = CoNth Zero (CoCon tag [CoRefl TMatchability, select (CoTrans (CoSym ax) ax)])
    rhs = TApp (TApp h (TTm (ECast (EMatch Matchable) keep))) TMatchability

caseResult :: Bool -> [Decl]
caseResult cyclic = [family [] rhs, MkDecl [KTy TMatchability] [], MkDecl [] []]
  where
    ax = CoFamily Zero Zero [] []
    r = if cyclic then ax else CoTrans ax (CoSym ax)
    scrut = CoRefl (TTm (fixAt (TCon box)))
    select = CoNth Zero (CoCon box [CoRefl TMatchability, CoCase TMultMany r scrut []])
    rhs = con tag [TTm (ECast (EMatch Matchable) select)]

newtypeResult :: Bool -> [Decl]
newtypeResult cyclic = [MkNewDecl [] rep, MkDecl [KTy TMatchability] []]
  where
    ax = RCoNew Zero []
    roundTrip = RCoTrans (RCoSym ax) ax
    sel = if cyclic then RCoApp (RCoCod roundTrip) (CoRefl TMatchability) else RCoDom roundTrip
    rep = TArr ModeP unmatchableTy TMultMany TMatchability (con tag [TTm (ECastR (EMatch Matchable) sel)])

-- | Each equation use replaces a variable head by the next rigid argument.
specialized :: Int -> Int -> [Decl]
specialized arity padding =
    [ family kinds (rhs formals)
    , MkDecl [KTy TMatchability] []
    , MkDecl (kinds ++ [KTy (rhs (next formals))]) []
    , MkDecl (replicate (2 + padding) KType) []
    ]
  where
    rigid = con (Succ box) (replicate padding TMatchability)
    kinds = replicate arity (KFun matchableTy KType (KFun matchableTy KType KType))
    formals = map (TVar . fromIntegral) (reverse [0 .. arity - 1])
    next fs = drop 1 fs ++ [rigid]
    rhs [] = TMatchability
    rhs fs@(first : _) =
        let args = next fs
            use = ECast (fixAt (TFam Zero (reverse args))) (CoFamily Zero Zero args (reverse args))
            arg = con box (fs ++ [TTm use])
            sel = CoAppR (CoRefl (TApp (TApp first arg) TMatchability))
         in con tag [TTm (ECast (EMatch Matchable) sel)]

-- | Validation of a family application checks each original argument, including let expressions.
closedArgument :: (Co -> Co) -> Ty -> Bool
closedArgument wrap arg =
    let f = TFam Zero [arg]
        ax = CoFamily Zero Zero [arg] [arg]
        e = ECast (fixAt f) (wrap (CoTrans ax (CoSym ax)))
        sig = [family [KTy TMatchability] (con tag [TTm e]), MkDecl [KTy f] [], MkDecl [KType] []]
     in isJust (checkClosed sig e)

-- | Exercise terminating and self-dependent uses of each selector during declaration formation.
declarationEndpointTests :: [(String, Bool)]
declarationEndpointTests =
    let tc = MkDecl [KType] []
        promoted = MkDecl [] [MkCon [SField TMultMany TMatchability]]
        cases =
            [ ("nominal constructor argument", projected (\c -> CoNth Zero (CoCon box [c])) tc)
            , ("promoted constructor field", projected (\c -> CoNth Zero (CoPro box Zero [] [c])) promoted)
            , ("last constructor argument", projected (\c -> CoAppR (CoCon box [c])) tc)
            , ("application function", projectHead CoAppL)
            , ("application argument", projectHead CoAppR)
            , ("case result", caseResult)
            , ("newtype result", newtypeResult)
            ]
        group (name, sg) =
            [ ("signature formation accepts the independent " ++ name, formed (sg False))
            , ("signature formation rejects the cyclic " ++ name, not (formed (sg True)))
            ]
     in concatMap group cases
            ++ [ ("signature specializes " ++ show n ++ " parameters with " ++ show k ++ " rigid arguments", formed (specialized n k))
               | (n, k) <- [(1, 0), (1, 3), (1, 9), (2, 0), (3, 0), (4, 0)]
               ]
            ++ [ ("closed checking validates a family argument containing a let", closedArgument id (TTm (ELet TMultMany TMatchability (EMatch Matchable) (EVar Zero))))
               , ("a projected family application retains its computed argument", closedArgument (\c -> CoNth Zero (CoCon box [c])) (TTm (ELet TMultMany TMatchability (EMatch Matchable) (EVar Zero))))
               , ("the last constructor argument retains its computed family input", closedArgument (\c -> CoAppR (CoCon box [c])) (TTm (ELet TMultMany TMatchability (EMatch Matchable) (EVar Zero))))
               , ("closed checking rejects a family argument with the wrong sort", not (closedArgument id (TTm (ETLam ModeP KType (EMatch Matchable)))))
               ]
