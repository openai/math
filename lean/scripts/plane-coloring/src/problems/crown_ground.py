"""Extend a triangular fan mesh with the crown and star rules."""

from itertools import combinations, permutations, product

import fan_ground as fan
from finite_model import Zip

C = fan.C
P = fan.PAIR
T = (0, 1)
PREFIX = "OAI.Geometry.PlaneColoring.Regal."
ORDERED = Zip(2, tuple(permutations(C, 2)))
UNORDERED = Zip(2, tuple(combinations(C, 2)))


def build(s, mesh, stars=()):
    assert mesh.cap == 5 and mesh.width == 2
    nodes(s, mesh.vertices)
    shade(s, mesh.vertices, mesh.dirs)
    light(s, mesh.vertices, mesh.dirs)
    pay(s, mesh.vertices, mesh.dirs)
    links(s, mesh)
    force(s, mesh)
    wave(s, mesh, stars)


def _adder(s, group):
    prefix = PREFIX + group + "Rules."

    def add(names, *domains):
        for name in names.split():
            s.add(prefix + name, *domains)

    return add


def nodes(s, v):
    add = _adder(s, "Nodes")
    add("four_blocker five_crown crown_four", v)
    add("seat_def seat_solid seat_tame seat_blocker", v, C)
    add("next_self next_succ next_pred", v, C)
    add("next_crown next_edge", v, ORDERED)
    add("next_anti next_orient", v, UNORDERED)
    add(
        "next_unique_succ next_unique_pred",
        v,
        Zip(3, tuple((a, b, c) for a, b, c in permutations(C, 3) if b < c)),
    )
    add("missing_def missing_five", v, P)
    add("missing_unique two_blockers", v, Zip(2, tuple(combinations(P, 2))))
    add("four_cross", v, P, ORDERED)


def shade(s, v, dirs):
    add = _adder(s, "Shade")
    half = dirs[: len(dirs) // 2]
    add("shine_seat", v, dirs, T, T, C)
    add("shine_some", v, dirs, T, T)
    add("shine_opp shine_either", v, half, T, T, C)
    add("shine_next shine_prev", v, dirs, T, ORDERED)

    # Circular convexity. Adjacent shifts i,i+1, with an anchor j;
    # two opposite anchors suffice by opp-complementarity.
    shifts = tuple(product(dirs, T))
    n = len(shifts)
    add(
        "shine_convex",
        v,
        Zip(
            6,
            (
                shifts[j - k] + shifts[j - k + 1] + shifts[j]
                for j in (0, n // 2)
                for k in range(2, n // 2)
            ),
        ),
        T,
        C,
    )

    add("tan_shine", v, dirs, T, C)
    add("tan_some", v, dirs, T)
    add("tan_unique", v, dirs, T, UNORDERED)
    add("tan_change", v, dirs, ORDERED)
    add("tan_then", v, Zip(4, (shifts[i - 1] + shifts[i] for i in range(n))), C)


def light(s, v, dirs):
    add = _adder(s, "Light")
    half = dirs[: len(dirs) // 2]
    add("shine_fuzzy", v, dirs, T, T, C)
    add("tan_not_rail tan_not_opp_rail rim_tan", v, dirs, T, C)
    add("rim_seat rim_y rim_inner rim_inner_opp", v, dirs, C)
    add("rim_opp rim_straddle", v, half, C)
    add("rim_apart", v, dirs, UNORDERED)


def pay(s, v, dirs):
    add = _adder(s, "Links")
    add("pay_read pay_g", v, dirs, P)


def links(s, mesh):
    add = _adder(s, "Links")
    edge = Zip(2, mesh.edges)
    add("sign_seat sign_shared sign_outer sign_inner", edge, T, C)
    add("sign_unique sign_some sign_agree", edge, C)
    add("sign_shine", edge, T, T, C)
    add(
        "near_opp",
        Zip(2, ((v, d) for v, d in mesh.edges if fan.opp(d) in mesh.neighbors[v])),
        ORDERED,
    )

    add("pin_left pin_right", edge, T, ORDERED)
    add("pin_pay", edge, ORDERED)

    add("pay_e coin_def", edge, P)
    add("coin_signs", edge, T, UNORDERED)
    add("coin_iff_back", edge, ORDERED)
    add(
        "coin_unique",
        Zip(3, ((v, d, e) for v, d in mesh.edges for e in mesh.neighbors[v] if e != d)),
        P,
    )


def force(s, mesh):
    add = _adder(s, "Force")
    edge = Zip(2, mesh.edges)
    cross = Zip(
        3,
        tuple(
            (v, d, e)
            for v, d in mesh.edges
            for e in mesh.neighbors[v]
            if e != d and e != fan.opp(d)
        ),
    )
    add("dodge_def", edge, P)
    add("transverse transverse_coin", cross, P)
    add("transverse_color", cross, C)
    add("no_interface", edge, Zip(3, permutations(C, 3)))


def wave(s, mesh, stars):
    v = tuple(stars)
    if not v or (mesh.lot >> 7) % 32 == 0:
        return

    add = _adder(s, "")
    add("exactA_def", v, mesh.dirs[1::2], T, mesh.pal)
    add("exactA_def", v, mesh.dirs[::2], 1, mesh.pal)
    add("rail_change", v, mesh.dirs[1::2], range(4), range(4), C, T)
    add("want_change", v, mesh.dirs[1::2], C, T)
    add("want_letter", v, mesh.pal)
