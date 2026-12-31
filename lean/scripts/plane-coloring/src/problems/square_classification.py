"""Classify the square tickets for a fixed gap."""

import sys
from pathlib import Path

import finite_model
import square_constraints as raw


def solve(schema, stems, d):
    geo = raw.geometry(d)
    emitted = []
    with finite_model.Schema(schema) as m, m.session(geo[0].lot) as s:
        raw.setup(s, geo)
        for sp in range(94 if d <= 6 else 90):
            stem = str(stems.parent / str(sp))
            print("solve", d, sp, flush=True)
            with s.clone(trace=stem) as t:
                raw.region(t, d, sp < 90)
                raw.target(t, d, sp)
                result = t.ask(budget=100_000)
                assert result is False
            emitted.append(stem)
    stems.write_text("".join(stem + "\n" for stem in emitted))


if __name__ == "__main__":
    solve(sys.argv[1], Path(sys.argv[2]), int(sys.argv[3]))
