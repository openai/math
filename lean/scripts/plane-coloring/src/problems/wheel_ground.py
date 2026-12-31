"""Instantiate sixfold wheel rules along a cyclic sequence of phases."""

from itertools import combinations

import fan_ground as fan
from finite_model import Zip

NS = "OAI.Geometry.PlaneColoring.Sixfold.Wheel."
DATA = NS + "Data."


def mesh(lot, rim=True):
    """Wheel mesh; 'rim=False' for cheaper center-only queries."""
    vs = [fan.ROOT]
    if rim:
        vs.extend(fan.key(d) for d in fan.dirs(lot % 8))
    return fan.Mesh(lot, vs)


def build(s, lot, rim=True):
    mesh(lot, rim).build(s)
    add_wheel(s, lot, rim)


def add_wheel(s, lot, rim=True):
    """Extra rules for Wheel after grounding Fan.

    Query colors in 0..5, eligible/may/pick on multi masks (size 2–3),
    res on pairs, all directions and phases in the mesh. Priority on
    pick samples.
    """
    X, B = fan.C, fan.SIGNS
    P, L = fan.PAIR, fan.PAIR + fan.TRIP
    D = fan.dirs(lot % 8)
    rail = (D, B)

    def add(names, *domains):
        for n in names.split():
            s.add(NS + part + "Rules." + n, *domains)

    part = "Data"
    add("six")
    add("ord_Y ord_H", D, B, X)
    add("reg_rail", D, B, B, X)
    if rim:
        add("ord_R", D, P)
        add("reg_junction", D, B, X)

    part = "Sample"

    def options(p):
        return [q for q in L if p & q == q]

    paths = Zip(2, [(p, q) for p in L for q in options(p)])
    add("minimal target_total target_self", L)
    add("target_unique", Zip(3, [(p, q, r) for p in L for q, r in combinations(options(p), 2)]))
    add("target_eligible", paths)
    add("may_exact may_eligible", *rail, L)
    add("unanimous_def unanimous_core", *rail, X)
    add("sample_pick", *rail, paths)
    add("pick_may", *rail, L)
    add("pick_total", *rail)
    add("here_def here_neg here_sub", *rail, X)
    s.priority(DATA + "pick", 0)

    part = "Rim"
    if rim:
        add("rim_hard rim_two", D)
        add("seen_def seen_four seen_three", D, B)
        add("rim_core unseen rim_shared", D, B, X)

    part = ""
    add("band4", P, P, P)
    add("band_tame", X, X, X)
    half = tuple(d for d in D if d < 24)
    add("axis_def", half, B, X)
    add("axis_res", half, B, P)
    add("res_R", P)
    pairs = Zip(2, tuple(combinations(X, 2)))
    add("sep_some bin_some", pairs)
    add("sep_a sep_b sep_ya sep_yb", pairs, D)
    add("bin_a bin_b bin_ha bin_hb", pairs, D)
    add("bin_res", pairs, D, X)
