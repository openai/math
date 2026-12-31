"""Ground one of the nine parity-circuit queries on the triangular grid."""

import sys

import fan_ground as fan
import finite_model
from fan_ground import d, key


def vertices(row, h):
    yield key()
    if row == 1:
        return
    for a in fan.dirs(h):
        yield key(a)
        if row == 0:
            yield key(a, fan.rot(a))

    if row == 4:  # pattern crossing, three phases
        yield key(d(3, 1), d(2, 0))
        yield key(d(3, 1), d(4, 2))

    if row in (6, 8):  # extra phase
        yield key(d(3, 0), d(2, 0))
        yield key(d(3, 0), d(4, 0))


def ground(s, row):
    mesh = fan.Mesh(s.lot, vertices(row, s.lot % 8))
    C, K, T, J = fan.C, range(6), range(2), range(mesh.h)
    pal, pair = mesh.pal, fan.PAIR

    def add(names, *args):
        for name in names.split():
            s.add(name, *args)

    if row == 1:
        mesh.vertex_rules(s)
    else:
        mesh.build(s)

    if row == 0:
        add("four_center four_flip")
        add("four_empty", mesh.multi)
        return

    add("four_blocker", mesh.vertices)
    add("five_center")
    add("five_path", *([range(5)] * 5))

    if row == 1:
        add("no_layout", *([range(5)] * 5))
        return

    if row <= 4:
        add("laid_out")
        if row == 2:
            add("no_uniform", T)
            add("no_pattern", K, T)
        else:
            add("cross_first cross_last cross_rotate")
            if row == 4:
                add("cross_middle")
        return

    add("sample_unif", J, T)
    add("anchor_unif", T)
    add("anchor_rot anchor_full test_split")
    add("columns", range(5), range(5), T, K)

    add("mark_cover", J, T, K, pal)
    add("mark_adj", J, T, range(8), K, pal, T)
    add("mark_opp", J, T, range(8), K, pal)

    def firm(j, t, b):
        add("firm_off firm_on", j, t, b, K)
        add("firm_storm", j, t, b, K, K, pal)

    add("firm_anchor")
    firm(0, 0, 0)
    if row <= 6:
        add("firm_isolated")
        firm(0, 1, 1)
    else:
        add("mate_easy mate_extra recurring_anchor recurring_mate firm_mate")
        firm(1, 0, 1)
        add("mate_A", K, T, C)
        add("mate_B", K, pal)
        add("mate_M", K, C)
        add("mate_E mate_G", K, pair)
        add("recB", J, K, pal)
        add("rec_rim", J, K, C)
        add("ordProbe", mesh.dirs, pair)
        add("ordY ordH", mesh.dirs, T, C)

    if row in (6, 8):
        add("bridge_out bridge_in", K, C)
        add("zoom_goal zoom_left", T, K, C)
        add("zoom_right", T)
        add("zoom_B", T, T, K, pal)
        add("zoom_M", T, K, C)
        add("zoom_E zoom_G", T, K, pair)


def solve(schema, row, stem):
    with finite_model.Schema(schema) as db:
        lot, ix = list(db.keys())[row]
        assert row == ix
        with db.session(lot, trace=stem) as s:
            ground(s, row)
            print(f"parity row {row}: {s.stats()}", flush=True)
            ans = s.ask()
            if ans is not False:
                raise RuntimeError(f"parity row {row} search failed")


if __name__ == "__main__":
    solve(sys.argv[1], int(sys.argv[2]), sys.argv[3])
