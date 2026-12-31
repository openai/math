"""Enumerate the pipe labels compatible with the fan constraints."""

import sys

import crown_ground as regal
import fan_ground as fan
import finite_model
from pipe_constraints import TREE_STRIDE, rules, table, wire


def problem(s):
    mesh = fan.Mesh(105, [fan.step(v, d) for v in (fan.ROOT, fan.key(0)) for d in fan.dirs(1)])
    mesh.build(s)
    regal.build(s, mesh)
    wire(s, [(fan.ROOT, 0)], full=True)

    add = rules(s, "CensusTest")
    add("next", None, fan.C, fan.C)
    add("pal", None, fan.C)
    add("mark", None, fan.C)

    pins = table("tree-facts")
    words = {
        (f, k, pins[(4 * k + 2 + f) * TREE_STRIDE + q])
        for q in range(4096)
        for f in (0, 1)
        for k in range(3)
    }
    octets = {(f, 8 * k + j, (w >> (8 * j)) & 255) for f, k, w in words for j in range(8)}
    add("byte", finite_model.Zip(3, sorted(octets)))
    add("word", finite_model.Zip(3, sorted(words)))
    add("exclude", None)


def main(schema, stem):
    with finite_model.Schema(schema) as m, m.session(105, trace=stem) as s:
        problem(s)
        print(s.stats(), flush=True)
        for t in range(m.rows):
            result = s.ask(*s.assumptions(t))
            assert result is False


if __name__ == "__main__":
    main(*sys.argv[1:])
