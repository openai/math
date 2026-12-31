"""Refute both ribbon queries using the same grounded knot windows."""

import sys

import finite_model
from finite_model import Zip


def ground(s, knots):
    """Add rule instances on knot indices in the chosen window(s)."""
    C, T = range(6), range(3)
    add = s.add
    add("normalize")
    add("lower", knots, T, C)
    add("upper", knots, T, C, C, C)
    le = Zip(2, [(i, j) for i in knots for j in knots if i <= j])
    for rule in ["edge", "skip", "triple", "stripe", "refl", "gray", "six", "alt"]:
        add(rule, knots)
    for rule in ["partition", "exclusive", "starP", "starR"]:
        add(rule, knots, C)
    add("meet", le, Zip(2, [(0, 0), (1, 1)]))
    add("meet", knots, knots, Zip(2, [(0, 1), (0, 2), (1, 2)]))
    for rule in ["shift", "coarser", "zero", "near", "far", "crossed"]:
        add(rule, le)
    for rule in ["single", "narrow", "crystal", "wide", "quiet", "backside", "pin", "prev"]:
        add(rule, knots, knots)
    add("congr", knots, knots, knots)
    add("triangle", knots, knots, knots)
    nbr = [(i, u) for i in knots for u in knots if abs(i - u) == 1]
    trio = Zip(3, [(i, j, u) for i, u in nbr for j in knots])
    add("front", trio)
    add("shaft_one", trio)
    add("shaft_two", Zip(4, [(i, j, u, v) for i, u in nbr for j, v in nbr]))


if __name__ == "__main__":
    knots = list(range(3, 15))
    J = list(range(19, 30))

    with finite_model.Schema(sys.argv[1]) as m, m.session(0, trace=sys.argv[2]) as s:
        s.priority("inPair", 0)
        s.priority("pos", 0)
        for row, zone in enumerate([knots, knots + J]):
            ground(s, zone)
            print(f"row {row}", s.stats())
            result = s.ask(*s.assumptions(row))
            assert result is False, result
