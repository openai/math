"""Derive the exclusions that reduce the raw list of square tickets."""

import sys

import crown_ground as regal
import fan_ground as fan
import finite_model
from pipe_constraints import C, rules, wire


def ports():
    # (port, a, b).
    yield 0, 0, 0
    for t in range(2):
        yield 1 + 4 * t, 0, 0
    for a in C:
        for k in range(5):
            yield 2 + 8 * k, a, 0
        for b in C:
            yield 3, a, b
            if a < b:
                yield 7, a, b


def solve(schema, gap, stem):
    h = 4 if gap % 2 else 2
    lot = fan.lot(h, cap=5, moving=range(1, h, 2), no3=True)
    d = fan.d(gap // 2, 2 * (gap % 2))
    # Cover the triangle and all its neighbors.
    stars = list(dict.fromkeys((fan.key(), fan.key(0), fan.key(d))))
    mesh = fan.Mesh(lot, stars + [fan.step(v, a) for v in stars for a in fan.dirs(h)])

    rows = [i for i, k in enumerate(schema.keys()) if k == (lot, gap)]
    with schema.session(lot, trace=stem) as s:
        mesh.build(s)
        regal.build(s, mesh, stars)
        wire(s, ((fan.key(), 0), (fan.key(), d), (fan.key(0), d)))

        queries = list(dict.fromkeys(s.assumptions(i) for i in rows))
        atoms = {v: s.info(v)[2] for q in queries for v in q}
        add = rules(s, "Polish")
        add("pin", finite_model.Zip(4, atoms.values()), None, finite_model.Zip(3, ports()), None)

        # Focus solver's initial priorities on palette variables
        # at moving vertices rather than fixed ones.
        fixed = list(dict.fromkeys(fan.step(v, a) for v in stars for a in fan.dirs(h)[::2]))
        s.set_priority(s.vars(fan.VIEW + "M", fixed, C), -1)

        # Group by the pipes in the assumptions for solver locality.
        for _, query in sorted(([atoms[v][-1] for v in q], q) for q in queries):
            assert s.ask(*query, budget=20000, view=[1], few=1000) is False


if __name__ == "__main__":
    _, filename, gap, stem = sys.argv
    with finite_model.Schema(filename) as schema:
        solve(schema, int(gap), stem)
