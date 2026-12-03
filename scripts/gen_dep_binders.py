"""Render proof arguments under the binders of one syntax field."""

def under_binders(depth):
    args = {name: name for name in (
        'c', 'd', 'i', 'j', 'x', 'n', 'lt', 'le', 'fr', 's', 't',
        'k0', 'e0', 'ur', 'ts', 'us', 'u', 'ins', 'si',
    )}
    args.update(sp="s'", ts2="ts'")
    # Parameter substitutions extend their environment with the bound variable.
    # Their insertion proof shifts at d + c, with c fixed as d increases.
    lift = {
        **{v: '(Succ {' + v + '})' for v in ('c', 'd', 'i', 'j', 'x', 'n')},
        'lt': '(LESucc {lt})', 'le': '(LESucc {le})', 'fr': '(freshShiftRepl {fr})',
        **{v: '(shiftRepl Zero {' + v + '})' for v in ('s', 'sp', 't')},
        'k0': '(shiftRArg Zero {k0})', 'e0': '(shiftE Zero {e0})',
        'ur': '(shiftUR Zero {e0} {ur})', 'u': '(shiftTy Zero {u})',
        **{v: '(TVar Zero : shiftTys Zero {' + v + '})' for v in ('ts', 'ts2', 'us')},
        'ins': '(InsLS (insertListShift (addNat {d} c) {u} {ts} {ts2} {ins}))',
        'si': "(SIS (IsList {ts}) (IsList {ts2}) {si})",
    }
    for _ in range(depth):
        args = {name: template.format_map(args) for name, template in lift.items()}
    return args
