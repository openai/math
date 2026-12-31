"""Derive the exclusions for the palette crossing from crown and fan rules."""

import sys

import cable_ground
import crown_ground
import fan_ground as fan
import finite_model


def solve(schema, lot, rows, trace):
    stars = [fan.ROOT, fan.key(0)]
    dirs = fan.dirs(lot % 8)
    vertices = stars + [fan.step(v, d) for v in stars for d in dirs]
    mesh = fan.Mesh(lot, vertices)
    with schema.session(lot, trace=trace) as s:
        mesh.build(s)
        crown_ground.build(s, mesh, stars=stars)
        if max(rows) >= 5:
            cable_ground.trigger(s, [(fan.ROOT, 0)])
            s.add("remaining", mesh.vertices, fan.PAIR, fan.PAIR)
            edges = [(v, d) for v, d in mesh.edges if d < 24]
            s.add("PaletteCrossing.Rules.exclusive", finite_model.Zip(2, edges), fan.PAIR)
        for row in rows:
            q = s.assumptions(row)
            assert q is not None
            assert s.ask(*q, view=[1]) is False, row


def main(path, directory, listfile):
    with finite_model.Schema(path) as schema:
        groups = {}
        for row, key in enumerate(schema.keys()):
            if key is not None:
                groups.setdefault(key[0], []).append(row)

        stems = []
        for lot, rows in groups.items():
            stem = f"{directory}/{lot}"
            solve(schema, lot, rows, stem)
            stems.append(stem)

    with open(listfile, "w") as f:
        for stem in stems:
            print(stem, file=f)


if __name__ == "__main__":
    main(*sys.argv[1:])
