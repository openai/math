"""Instantiate the geometric constraints on two pipes around a square."""

from collections import defaultdict
from functools import cache
from itertools import combinations, permutations

import crown_ground as regal
import fan_ground as fan
import finite_model
from pipe_constraints import PEGS, TREE_STRIDE, C, bits, rules, table, wire


@cache
def rows():
    groups = defaultdict(list)
    for i, key in enumerate(ticket & 0x7FF for ticket in table("square-tickets")):
        groups[key % 16, key // 16].append(i)
    return groups


@cache
def domains():
    links, word = table("tree-links"), table("tree-facts")
    leaves = tuple(i for i in range(4096) if links[i] & 1)

    # Ground implications for pins where a fact is first learned.
    def known(n, k):
        i = k * TREE_STRIDE + n
        return word[i] + (word[i + 4 * TREE_STRIDE] << 64) + (word[i + 8 * TREE_STRIDE] << 128)

    pins = []
    peg_mask = sum(1 << p for p in PEGS)
    for n, x in enumerate(links):
        if x & 1:
            parent = (x >> 3) % TREE_STRIDE
            for k in range(4):
                new = known(n, k)
                if parent != n:
                    new &= ~known(parent, k)
                pins.extend((n, k % 2, p, k // 2) for p in bits(new & peg_mask))
    return leaves, finite_model.Zip(4, pins)


def mux(s):
    add = rules(s, "Mux")
    both = (None, None)
    edges = finite_model.Zip(2, tuple(combinations(C, 2)))
    add("unique", *both, C, edges)
    add("injective", *both, edges, C)
    add("total", *both, C)
    add("on_mux", *both, None)
    add("hot_mux", *both, None, None)
    add("mono_mux", *both, None, range(5), C, C, None)

    def pairs():
        ordered = tuple(permutations(C, 2))
        for a in C:
            for b in C:
                if a == b:
                    for x in C:
                        yield 0, a, b, x, x
                else:
                    for x, y in ordered:
                        yield 0, a, b, x, y
                        if a < b:
                            yield 1, a, b, x, y

    add("binary_mux", *both, None, finite_model.Zip(5, pairs()), None)


def case(s):
    add = rules(s, "Case")
    leaves, pins = domains()
    add("top_root", leaves, None)
    add("root_unique", None, None, finite_model.Zip(2, combinations(range(4), 2)))
    add("top_enable", None)
    add("fork", range(4096, TREE_STRIDE), None, None)
    add("fix", pins, None, None)
    add("top_hop", leaves, C, None)
    add("top_color", None, C, C, C)
    add("reach", None)
    add("lower", leaves, None)
    add("other_leg", None)
    add("top_off", None)


def anchor(s, sp):
    add = rules(s, "Case")
    add("leg_root", sp, None)
    add("leg_color", sp, None, C)
    if sp >= 90:
        add("quiet", sp, None)
    else:
        add("earlier_def", sp, range(sp))


def geometry(d):
    lot = fan.lot(2 if d % 2 else 1, cap=5, no3=True)
    j = fan.d(d // 2, d % 2)
    vertices = fan.key(), fan.key(0), fan.key(j), fan.key(0, j)
    extra = []
    for i, v in enumerate(vertices):
        for a in (24 if i % 2 else 0, fan.opp(j) if i >= 2 else j):
            for delta in (1, -1) if d % 2 else range(6):
                extra.append(fan.step(v, fan.rot(a, delta)))
    v, w, x, _ = vertices
    return fan.Mesh(lot, (*vertices, *extra)), ((v, 0), (v, j), (w, j), (x, 0))


def setup(s, geo):
    mesh, ends = geo
    mesh.build(s)
    regal.build(s, mesh)
    wire(s, ends)
    mux(s)
    case(s)


def region(s, d, active):
    add = rules(s, "Raw")
    if active:
        add("hub_wire", None, PEGS)
    add("probe_wire", d, active, None, None if active else 0, None, PEGS)


def target(s, d, sp):
    add = rules(s, "Raw")
    add("anchor_unit", d, sp)
    anchor(s, sp)
    if sp < 90:
        add("pivot_pin", sp, None, PEGS, None)
    add("excluded", rows()[d, sp])
