"""Derive lookup tables from four local pipe systems and their square tickets.

A frame is a permutation of the six colors together with an orientation. Frame
indices list color permutations in lexicographic order, with the orientation
in the low bit. Palette masks use the low six bits, one per color.

See Book.Core for the Lean definitions using these tables.
"""

import json
import lzma
from functools import cache
from itertools import islice, permutations
from typing import NamedTuple

from .common import INPUTS

COLORS = range(6)
PERMUTATIONS = tuple(permutations(COLORS))
RANK = {p: i for i, p in enumerate(PERMUTATIONS)}
PAIR_MASKS = [m for m in range(32) if m.bit_count() == 2]


class Continuation(NamedTuple):
    target: int
    frame: int
    back: int
    spine: int
    spent: int


class Pipe(NamedTuple):
    left: int
    right: int
    near: int
    hot: int
    continuation: Continuation | None


@cache
def witnesses():
    with lzma.open(INPUTS / "local-witnesses.json.xz", "rt") as f:
        return json.load(f)


@cache
def pipe_systems():
    return [
        [Pipe(*fields, Continuation(*c) if c is not None else None) for *fields, c in t["pipes"]]
        for t in witnesses()["types"]
    ]


@cache
def indexed_pipes():
    """Map the global pipe indices to valid pipes."""
    return {1024 * t + i: p for t, ps in enumerate(pipe_systems()) for i, p in enumerate(ps)}


@cache
def spines():
    """For each spine, give its two pivots and the frame taking one end to the other."""
    result = []
    for t, j in witnesses()["spines"]:
        c = pipe_systems()[t][j].continuation
        result.append((1024 * t + j, 1024 * c.target + c.back, c.frame))
    return result


def act(g, mask):
    """Transport a palette by frame g."""
    p = PERMUTATIONS[g // 2]
    return sum(1 << p[i] for i in COLORS if mask & (1 << i))


def inverse(p):
    return tuple(p.index(i) for i in COLORS)


def compose(p, q):
    return tuple(p[i] for i in q)


def token_code(g, tokens):
    """Transport tokens by g and encode membership for each pair of colors 0–4."""
    g_inv = 2 * RANK[inverse(PERMUTATIONS[g // 2])]
    return sum(1 << i for i, m in enumerate(PAIR_MASKS) if tokens & (1 << act(g_inv, m)))


@cache
def received(p):
    """Encode the tokens contributed by the return pipe."""
    c = p.continuation
    if c is None:
        return 0
    other = pipe_systems()[c.target][c.back].continuation
    return token_code(c.frame, other.spent)


def dense(entries):
    """Fill unused indices with zeros."""
    return [entries.get(i, 0) for i in range(max(entries) + 1)]


def composition_table(left):
    # The index packs the right rank followed by a five-bit left factor.
    return dense(
        {
            32 * j + i: RANK[compose(p, q)]
            for j, q in enumerate(PERMUTATIONS)
            for i, p in enumerate(left)
        }
    )


def frame_columns():
    """Yield (label, rows, bit width) for each computed lookup table."""
    action = [act(2 * j, m) for j in range(len(PERMUTATIONS)) for m in range(64)]
    yield "color-action", action, 6
    yield "inverse", [RANK[inverse(p)] for p in PERMUTATIONS], 10
    # Factor the left permutation using the subgroup fixing the first two colors.
    yield "compose-low", composition_table(PERMUTATIONS[:24]), 10
    yield "compose-high", composition_table(PERMUTATIONS[::24]), 10

    pipe_systems()
    types = witnesses()["types"]
    pipes = indexed_pipes()
    links = {i: p.continuation for i, p in pipes.items() if p.continuation is not None}

    def column(entries, f):
        return dense({i: f(x) for i, x in entries.items()})

    yield "left-palette", column(pipes, lambda p: p.left), 6
    yield "right-palette", column(pipes, lambda p: p.right), 6
    yield "near-palette", column(pipes, lambda p: p.near), 6
    yield "hot-sides", column(pipes, lambda p: p.hot), 2
    yield "received-tokens", column(pipes, received), 10
    yield "spent-tokens", column(links, lambda c: token_code(0, c.spent)), 10
    yield "return-pipe", column(links, lambda c: 1024 * c.target + c.back), 12
    yield "next-frame", column(links, lambda c: c.frame), 11
    palettes = column(links, lambda c: act(c.frame, types[c.target]["palette"]))
    yield "target-palette", palettes, 6
    yield "pipe-spine", column(links, lambda c: c.spine), 7

    pivots, frames = {}, []
    for i, (left, right, frame) in enumerate(spines()):
        pivots[i], pivots[128 + i] = left, right
        frames.append(frame)
    yield "pivot-pipe", dense(pivots), 12
    yield "spine-frame", frames, 11

    # Offsets count 16-row blocks. 4095 denotes a frame outside the stabilizer.
    offsets = [4095] * (len(PERMUTATIONS) * 2 * 4)
    actions = []
    for t, typ in enumerate(types):
        for g, row in typ["stabilizer"]:
            actions.extend([0] * (-len(actions) % 16))
            offsets[4 * g + t] = len(actions) // 16
            actions.extend(row)
    yield "stabilizer-offset", offsets, 12
    yield "stabilizer-action", actions, 10


def query_tables():
    data = witnesses()
    return {
        "tree-links": data["treeLinks"],
        "tree-facts": data["treeFacts"],
        "square-tickets": data["squareTickets"],
    }


def table_values(table):
    """Pack the fields of each witness row with the first field in the low bits."""
    for row in table["rows"]:
        if isinstance(row, int):
            row = [row]
        offset, value = 0, 0
        for (field, width), part in zip(table["columns"], row, strict=True):
            if not 0 <= part < 1 << width:
                raise ValueError(f"{field} does not fit in {width} bits")
            value |= part << offset
            offset += width
        yield value


def write_configurations(file):
    """Supply the local pipe systems, spines, and retained tickets to the relational solver."""
    data = witnesses()
    with file.open("w") as f:
        for g in range(2 * len(PERMUTATIONS)):
            print(*(act(g, m) for m in range(64)), file=f)
        for t in data["types"]:
            print(len(t["pipes"]), len(t["stabilizer"]), file=f)
            for *fields, continuation in t["pipes"]:
                print(*fields, *(continuation if continuation is not None else [4]), file=f)
            for g, row in t["stabilizer"]:
                print(g, *row, file=f)
        print(len(data["spines"]), file=f)
        for row in data["spines"]:
            print(*row, file=f)
        tickets = data["squareTickets"]
        print(tickets["retained"], file=f)
        for row in islice(tickets["rows"], tickets["retained"]):
            print(*row, file=f)
