"""Check the sixfold tile queries grouped by number of phases."""

import sys
from itertools import groupby

import fan_ground as fan
import finite_model
import wheel_ground as wheel
from tile_columns import read


def bits(values, mask):
    return (x for k, x in values.items() if (mask >> k) & 1)


def questions(s, h):
    wheel.build(s, s.lot)

    # Cache solver literals. Half order = phase then left/right.
    letters = fan.PAIR + fan.TRIP
    ordinary = dict(enumerate(s.vars("Data.ord", range(h))))
    regular = dict(enumerate(s.vars("Data.reg", range(h))))
    pos = dict(zip(letters, s.vars("Data.eligible", letters), strict=True))
    pos.update(zip((p ^ 63 for p in fan.PAIR), s.vars("Data.res", fan.PAIR), strict=True))
    neg = {k: -x for k, x in pos.items()}
    rail = [(fan.d(k, j), t) for j in range(h) for t in range(2) for k in range(6)]
    pick = [dict(zip(letters, s.vars("Data.pick", d, t, letters), strict=True)) for d, t in rail]
    unanimous = [
        dict(zip(fan.SINGLE, s.vars("Data.unanimous", d, t, fan.C), strict=True)) for d, t in rail
    ]
    may = [dict(zip(letters, s.vars("Data.may", d, t, letters), strict=True)) for d, t in rail]

    def literals(tile):
        for i, side in enumerate(tile.halves):
            for k in range(6):
                p = (side.word >> (6 * k)) & 63
                if p:
                    yield pick[6 * i + k][p]
        for i, side in enumerate(tile.halves):
            for k in range(6):
                yield from bits(unanimous[6 * i + k], side.bans[k])
        yield from bits(pos, tile.pos)
        yield from bits(ordinary, tile.ordinary)
        yield from bits(regular, tile.regular)
        yield from bits(neg, tile.neg)
        for i, side in enumerate(tile.halves):
            for k in range(6):
                # Skip bans on already ineligible letters
                for x in bits(may[6 * i + k], side.bans[k] & ~tile.neg):
                    yield -x

    return literals


def solve(s, batch):
    # Skip queries subsumed by cores already found in this batch.
    table = {}
    for i, a in enumerate(batch):
        for x in a:
            table[x] = table.get(x, 0) | (1 << i)
    todo = (1 << len(batch)) - 1
    for i, a in enumerate(batch):
        if (todo >> i) & 1:
            assert s.ask(*a, view=[1]) is False, i
            covered = todo
            for x in s.core:
                covered &= table[x]
            todo ^= covered
    assert todo == 0


def key(tile):
    return tile.h, (tile.halves[0].word if tile.h == 1 else 0)


def main(source, schema_path, trace_dir, list_path):
    tiles = sorted(read(source), key=key)
    stems = []
    with finite_model.Schema(schema_path) as schema:
        for h, rows in groupby(tiles, lambda t: t.h):
            with schema.session(fan.lot(h)) as s:
                literals = questions(s, h)
                for _, group in groupby(rows, key):
                    stem = f"{trace_dir}/{len(stems)}"
                    with s.clone(trace=stem) as t:
                        solve(t, sorted(tuple(literals(tile)) for tile in group))
                    stems.append(stem)
    with open(list_path, "w") as f:
        print(*stems, sep="\n", file=f)


if __name__ == "__main__":
    main(*sys.argv[1:])
