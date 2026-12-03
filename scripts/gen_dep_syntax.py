"""Syntax fields for the structural proof generators.

Each constructor field names its sort and the number of binders in scope.
Static fields contain no de Bruijn variables.
"""

STATIC_FIELDS = ('RetVis', 'N', 'Tags', 'ExistsFlag', 'MatchFlag', 'UnliftedRep', 'PrimTy', 'PrimLit', 'PrimKeys')

CTORS = {
    'K': [('KType', []), ('KUnboxed', [('UnliftedRep', 0)]), ('KTy', [('Ty', 0)]), ('KFun', [('Ty', 0), ('K', 0), ('K', 1)])],
    'Ty': [('TMatchability', []), ('THidden', [('E', 0)]),
        ('TArr', [('Ty', 0), ('Ty', 0), ('Ty', 0)]), ('TAll', [('Ty', 0), ('K', 0), ('Ty', 1)]), ('TExists', [('ExistsFlag', 0), ('K', 0), ('Ty', 1)]), ('TPi', [('RetVis', 0), ('Ty', 0), ('Ty', 1)]),
        ('TCoArr', [('Ty', 0), ('Ty', 0), ('Ty', 1)]), ('TCoArrR', [('Ty', 0), ('Ty', 0), ('Ty', 1)]), ('TCon', [('N', 0)]), ('TFam', [('N', 0), ('Tys', 0)]), ('TPrim', [('PrimTy', 0)]), ('TApp', [('Ty', 0), ('Ty', 0)]),
        ('TCast', [('Ty', 0), ('RCo', 0)]), ('TPro', [('N', 0), ('N', 0), ('Tys', 0), ('Tys', 0)]), ('TTm', [('E', 0)]),
    ],
    'Co': [
        ('CoRefl', [('Ty', 0)]), ('CoSym', [('Co', 0)]), ('CoTrans', [('Co', 0), ('Co', 0)]), ('CoCon', [('N', 0), ('Cos', 0)]), ('CoFamily', [('N', 0), ('N', 0), ('Tys', 0), ('Tys', 0)]), ('CoFamilyCong', [('N', 0), ('Cos', 0)]),
        ('CoApp', [('Co', 0), ('Co', 0)]), ('CoAppL', [('Co', 0)]), ('CoAppR', [('Co', 0)]),
        ('CoPro', [('N', 0), ('N', 0), ('Tys', 0), ('Cos', 0)]), ('CoStep', [('E', 0), ('E', 0)]), ('CoNth', [('N', 0), ('Co', 0)]),
        ('CoField', [('N', 0), ('N', 0), ('Tys', 0), ('RArgs', 0), ('Es', 0), ('Co', 0)]), ('CoCall', [('E', 0), ('Cos', 0)]),
        ('CoCase', [('Co', 0), ('Co', 0), ('Cos', 0)]),
        ('CoCaseR', [('Co', 0), ('Co', 0), ('Co', 0), ('Co', 0), ('Co', 0), ('Cos', 0)]),
        ('CoFieldR', [('N', 0), ('N', 0), ('Tys', 0), ('RArgs', 0), ('Es', 0), ('RCo', 0)]), ('CoCoArrL', [('RCo', 0)]), ('CoCoArrR', [('RCo', 0)]), ('CoAllDom', [('RCo', 0)]),
        ('CoArr', [('Ty', 0), ('Co', 0), ('Co', 0)]), ('CoAllIndexDom', [('Ty', 0), ('Ty', 0), ('Co', 0), ('Ty', 0)]), ('CoAllFunFlag', [('Ty', 0), ('Co', 0), ('K', 0), ('K', 1), ('Ty', 0)]), ('CoAllFunBody', [('Ty', 0), ('Co', 0), ('K', 0), ('K', 1), ('Ty', 1)]), ('CoAll', [('Ty', 0), ('K', 0), ('Co', 1)]), ('CoExists', [('ExistsFlag', 0), ('Co', 0)]), ('CoPi', [('RetVis', 0), ('RetVis', 0), ('Ty', 0), ('Co', 1)]),
        ('CoPiD', [('RetVis', 0), ('RetVis', 0), ('Co', 0), ('Co', 1)]), ('CoPiDom', [('Co', 0)]),
        ('CoDom', [('Co', 0)]), ('CoCod', [('Co', 0)]), ('CoInst', [('Co', 0), ('Ty', 0)]), ('CoGRefl', [('Ty', 0), ('Co', 0)]), ('CoGReflFun', [('Ty', 0), ('RCo', 0)]),
    ],
    'RCo': [
        ('RCoRefl', [('Ty', 0)]), ('RCoReplay', [('Ty', 0), ('Ty', 0), ('E', 0), ('E', 0)]), ('RCoPackPush', [('Ty', 0), ('Ty', 0), ('E', 0), ('RCo', 0)]), ('RCoSym', [('RCo', 0)]), ('RCoTrans', [('RCo', 0), ('RCo', 0)]),
        ('RCoSub', [('Co', 0)]), ('RCoNew', [('N', 0), ('Tys', 0)]), ('RCoArr', [('Ty', 0), ('RCo', 0), ('RCo', 0)]),
        ('RCoAll', [('Ty', 0), ('K', 0), ('RCo', 1)]), ('RCoExists', [('ExistsFlag', 0), ('RCo', 0)]), ('RCoPi', [('RetVis', 0), ('RetVis', 0), ('Ty', 0), ('RCo', 1)]), ('RCoPiD', [('RetVis', 0), ('RetVis', 0), ('Co', 0), ('RCo', 1)]), ('RCoCon', [('N', 0), ('RArgs', 0)]),
        ('RCoApp', [('RCo', 0), ('Co', 0)]), ('RCoDom', [('RCo', 0)]), ('RCoCod', [('RCo', 0)]),
        ('RCoInst', [('RCo', 0), ('Ty', 0)]), ('RCoInstK', [('RCo', 0), ('Ty', 0)]), ('RCoInstArr', [('RCo', 0), ('Ty', 0)]),
        ('RCoFunDom', [('RCo', 0)]), ('RCoFunInst', [('RCo', 0), ('E', 0)]), ('RCoPiDom', [('RCo', 0)]), ('RCoInstR', [('RCo', 0), ('E', 0)]), ('RCoCoInst', [('RCo', 0), ('Co', 0)]), ('RCoRCoArrL', [('RCo', 0)]), ('RCoRCoArrR', [('RCo', 0)]), ('RCoRCoInst', [('RCo', 0), ('RCo', 0)]),
        ('RCoField', [('N', 0), ('N', 0), ('Tys', 0), ('RArgs', 0), ('Es', 0), ('RCo', 0)]),
    ],
    'RArg': [('RANom', [('Co', 0)]), ('RARep', [('RCo', 0)]), ('RAPhant', [('Ty', 0), ('Ty', 0)])],
    'E': [('EMatch', [('MatchFlag', 0)]),
        ('ELam', [('Ty', 0), ('E', 1)]), ('ELamR', [('RetVis', 0), ('Ty', 0), ('E', 1)]), ('EApp', [('E', 0), ('E', 0)]), ('ETLam', [('K', 0), ('E', 1)]),
        ('ETApp', [('E', 0), ('Ty', 0)]), ('ECoLam', [('Ty', 0), ('Ty', 0), ('E', 1)]), ('ECoLamR', [('Ty', 0), ('Ty', 0), ('E', 1)]), ('EPack', [('Ty', 0), ('Ty', 0), ('E', 0)]), ('EUnpack', [('Ty', 0), ('E', 0), ('Ty', 0), ('E', 2)]), ('EObservedCase', [('Ty', 0), ('E', 0), ('E', 0), ('Ty', 0), ('Es', 2)]), ('EObservedField', [('Ty', 0), ('E', 0), ('E', 0)]), ('EPrivateField', [('Ty', 0), ('E', 0), ('E', 0)]), ('EUnpackNested', [('Ty', 0), ('E', 0), ('Ty', 0), ('Es', 2)]), ('EUnpackCase', [('Ty', 0), ('E', 0), ('Ty', 0), ('Es', 1)]), ('EUnpackPack', [('Ty', 0), ('Ty', 0), ('E', 0), ('E', 2)]), ('ECoApp', [('E', 0), ('Co', 0)]), ('ECoAppR', [('E', 0), ('RCo', 0)]),
        ('ECast', [('E', 0), ('Co', 0)]), ('ECastR', [('E', 0), ('RCo', 0)]),
        ('ECon', [('N', 0), ('N', 0), ('Tys', 0), ('Tags', 0), ('Tys', 0), ('RArgs', 0), ('Es', 0)]),
        ('ECaseLit', [('E', 0), ('Ty', 0), ('PrimKeys', 0), ('Es', 1), ('E', 1)]),
        ('ECase', [('E', 0), ('Ty', 0), ('Es', 0)]),
        ('ECaseMatch', [('E', 0), ('Ty', 0), ('E', 0), ('E', 0)]),
        ('ECaseR', [('Ty', 0), ('E', 0), ('Co', 0), ('Ty', 0), ('Es', 0)]),
        ('ELet', [('Ty', 0), ('E', 0), ('E', 1)]), ('EFix', [('Ty', 0), ('E', 1)]), ('ELit', [('PrimLit', 0)]),
        ('ETy', [('Ty', 0)]), ('EAbsurd', [('Ty', 0), ('Co', 0)]),
    ],
}
