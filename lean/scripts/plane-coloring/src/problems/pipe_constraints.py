"""Decode frame relations and constrain the pipes in a solver session."""

import json
import os
from pathlib import Path

import cable_ground as cable
import fan_ground as fan
import finite_model

TREE_STRIDE = 8192


def table(name):
    file = Path(os.environ["PIPE_TABLE_DIR"]) / f"{name}.json"
    return json.loads(file.read_text(encoding="utf-8"))


def bits(x):
    while x:
        low = x & -x
        yield low.bit_length() - 1
        x ^= low


# Peg indices for the data-carrying fields (six colors, pair masks).
C = fan.C
PEGS = (
    [8 * a + b for a in C for b in C]
    + [64 + p for p in fan.PAIR]
    + [128 + 8 * k + a for k in range(5) for a in C]
    + [168, 169, 170]
)


def rules(s, group):
    def add(name, *domains):
        s.add(f"OAI.Geometry.PlaneColoring.Pipes.{group}.Rules.{name}", *domains)

    return add


def wire(s, ends, full=False):
    ends = finite_model.Zip(2, cable.cable(s, ends))
    add = rules(s, "Wire")
    colors = None if full else C
    add("next_def", ends, colors, colors)
    add("recv_def", ends, None if full else fan.PAIR)
    add("mono_def", ends, range(5), colors)
    add("hot_def", ends, None)
    add("on_def", ends)
