"""Encode tile rows as vertical bit columns for the sixfold wheel checks."""

from typing import NamedTuple


class Half(NamedTuple):
    word: int
    bans: tuple[int, ...]


class Tile(NamedTuple):
    pos: int
    neg: int
    ordinary: int
    regular: int
    halves: tuple[Half, ...]

    @property
    def h(self):
        return len(self.halves) // 2


def read(path):
    with open(path, encoding="ascii") as file:
        for line in file:
            pos, neg, ordinary, regular, *body = (int(x, 16) for x in line.split())
            assert 0 < len(body) <= 70 and len(body) % 14 == 0
            assert pos >= 0 and neg >= 0 and (pos | neg) < 2**64
            assert ordinary >= 0 and regular >= 0 and (ordinary | regular) < 1 << (len(body) // 14)
            halves = []
            for i in range(0, len(body), 7):
                word, *m = body[i : i + 7]
                assert 0 <= word < 2**36 and all(0 <= x < 2**64 for x in m)
                halves.append(Half(word, tuple(m)))
            yield Tile(pos, neg, ordinary, regular, tuple(halves))


def columns(tiles):
    yield "flags", [t.h + (t.ordinary << 3) + (t.regular << 8) for t in tiles], 13
    yield "required", [t.pos for t in tiles], 64
    yield "absent", [t.neg for t in tiles], 64

    multi = max((i + 1 for i, t in enumerate(tiles) if t.h > 1), default=0)
    half_size = 2 * (len(tiles) + 4 * multi)
    picks = [0] * half_size
    keys = [0] * half_size
    zero = (0,) * 6
    ban_dict = {zero: 0}
    for i, tile in enumerate(tiles):
        for j, (pick, bans) in enumerate(tile.halves):
            k = 2 * i + j if j < 2 else 2 * len(tiles) + 8 * i + j - 2
            picks[k] = pick
            keys[k] = ban_dict.setdefault(bans, len(ban_dict))

    yield "words", picks, 36
    yield "banKey", keys, 18
    yield "bans", [x for v in ban_dict for x in (*v, 0, 0)], 64


def pack(values, width):
    n = len(values)
    assert n * width <= 2**27 and all(0 <= x < 1 << width for x in values)
    vertical = 0
    for k in range(width - 1, -1, -1):
        bs = bytes(48 + ((x >> k) & 1) for x in reversed(values))
        vertical = (vertical << n) + int(bs, 2)
    return vertical.to_bytes((n * width + 7) // 8, "little")
