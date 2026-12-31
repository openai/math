"""Generate resolution proofs, match their clauses to the Lean schema, and batch the checks."""

import json
import lzma
from dataclasses import replace

from .common import INPUTS, write_lines

# Order in the square certificate. Each gap has its own clause filter.
GAPS = (1, 5, 7, 11, 3, 9, 0, 2, 4, 6, 8, 10)


def clause_filters():
    """One bit per grounded clause, in introduction order. Set bits are premises."""
    with lzma.open(INPUTS / "square-clauses.txt.xz", "rt") as stream:
        for section in stream.read().split("gap ")[1:]:
            header, rows = section.split("\n", 1)
            gap, count = map(int, header.split(" clauses "))
            bits = "".join(rows.split())
            if len(bits) != count or count % 8:
                raise ValueError(f"invalid clause count for gap {gap}")
            skip = int(bits[::-1], 2) ^ ((1 << count) - 1)
            yield gap, skip.to_bytes(count // 8, "little")


def traces(task, family, schema):
    stems = task.directory / "stems"
    if family == "tiles":
        task.unpack("sixfold-tiles.txt.xz", "tiles")
        (task.directory / "traces").mkdir()
        task.solve("tile_checks", "tiles", schema, "traces", stems, profile="directed")
    elif family == "palette-crossing":
        (task.directory / "traces").mkdir()
        task.solve("palette_crossing", schema, "traces", stems, profile="short-4")
    elif family == "pipe-squares":
        for gap, skip in clause_filters():
            (task.directory / str(gap)).mkdir()
            (task.directory / str(gap) / "omit").write_bytes(skip)
        for gap in GAPS:
            task.solve(
                "square_classification",
                schema,
                f"{gap}/stems",
                gap,
                profile="directed",
                drop=task.directory / str(gap) / "omit",
            )
        stems.write_bytes(b"".join((task.directory / str(i) / "stems").read_bytes() for i in GAPS))
    elif family in ("parity", "ticket-reduction"):
        module, jobs = (
            ("parity_constraints", range(9))
            if family == "parity"
            else ("ticket_reduction", (2, 3, 5, 1, 4, 0))
        )
        for i in jobs:
            profile = "directed-1" if family == "parity" and i in (4, 7) else "short"
            task.solve(module, schema, i, f"trace{i}", profile=profile)
        write_lines(stems, (f"trace{i}" for i in jobs))
    elif family in ("ribbon", "pipe-census"):
        module = "ribbon_grid" if family == "ribbon" else "pipe_census"
        task.solve(module, schema, "trace", profile="directed-2")
        write_lines(stems, ["trace"])
    else:
        raise ValueError(f"unknown rule system {family}")


def resolution(root, family):
    group = {
        "tiles": "Tile",
        "palette-crossing": "PaletteCrossing",
        "parity": "Parity",
        "pipe-squares": "PipeRaw",
        "pipe-census": "PipeCensus",
        "ticket-reduction": "PipePolish",
        "ribbon": "Ribbon",
    }[family]
    task = replace(root, output=root.output / "FiniteModel" / group)
    schema = task.schemas / family
    traces(task, family, schema)
    task.rule("ground", "match", schema, "stems", "clauses")

    # Partition the square checks by gap, maintaining trace order within each gap.
    groups = ["clauses/list"]
    if family == "pipe-squares":
        lines = (task.directory / groups[0]).read_text().splitlines()
        groups = [f"{i}/group" for i in GAPS]
        for i, group in zip(GAPS, groups, strict=True):
            write_lines(task.directory / group, (s for s in lines if s.startswith(f"{i}/")))
    proofs = [f"{j}.proof" for j in range(len(groups))]
    for group, proof in zip(groups, proofs, strict=True):
        task.rule("trim", group, proof)
    (task.directory / "indexed").mkdir()
    task.rule("ground", "rekey", schema, "clauses/bridge", "indexed", *proofs)

    counts = task.rule(
        "compile",
        "interface",
        "chunks",
        task.output / "sat",
        "indexed/order",
        *(f"indexed/{p}" for p in proofs),
        capture=True,
    )
    task.rule("ground", "tables", "interface", "chunks", task.output / "tables.bin")
    task.rule(
        "ground",
        "witness",
        schema,
        "clauses/bridge",
        "indexed",
        "interface",
        "count",
        task.output,
    )
    shape = json.loads(counts)
    shape["groundingJobs"] = int((task.directory / "count").read_text())
    (task.output / "manifest.json").write_text(json.dumps(shape, indent=2, sort_keys=True) + "\n")
