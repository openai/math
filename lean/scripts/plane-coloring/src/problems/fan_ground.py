"""Instantiate the fan rules at the mesh vertices used by a query."""

from itertools import combinations, product

# Colors and palettes
C = tuple(range(6))
SINGLE = tuple(1 << a for a in C)
MASK = tuple(range(64))
PAIR = tuple(p for p in MASK if p.bit_count() == 2)
TRIP = tuple(p for p in MASK if p.bit_count() == 3)

# Senses and signs
SIGNS = (0, 1)

# Patch tags (internal)
_THIN, _WHOLE = 6, 7


def _half(t, u):
    return t * 2 + u


def _test(t):
    return 4 + t


def sector(d):
    return d // 8


def phase(d):
    return d % 8


def d(k, j):
    return k * 8 + j


def dirs(h):
    return tuple(d(k, j) for k in range(6) for j in range(h))


def rot(d, n=1):
    return (d + 8 * n) % 48


def opp(d):
    return rot(d, 3)


def _flip(d, t):
    return opp(d) if t else d


def even(d):
    return d * 2


def gap(d):
    return d * 2 + 1


ROOT = 0x8888888888


def safe(v):
    return 0 <= v < 2**40 and all(((v >> j) & 15) not in (0, 15) for j in range(0, 40, 4))


def step(v, d):
    return v + ((1, 16, 15, -1, -16, -15)[sector(d)] << (8 * phase(d)))


def key(*ds):
    v = ROOT
    for d in ds:
        v = step(v, d)
    return v


def lot(h, cap=6, moving=(), mono=False, no3=False, extra=0):
    """moving: iterable of moving phase indices; nonempty implies mono.
    extra goes into bits 12–30 (right-justified input)."""
    moving = set(moving)
    assert moving <= set(range(h))
    assert 1 <= h <= 5 and 4 <= cap <= 6 and 0 <= extra < 2**19
    return (
        h
        + 8 * cap
        + 64 * bool(no3)
        + sum(1 << (7 + j) for j in moving)
        + (extra << 12)
        + (bool(mono or moving) << 31)
    )


_NS = "OAI.Geometry.PlaneColoring.Fan."
VIEW = _NS + "View."  # sym prefix; e.g. VIEW + 'M'


def _zip(n, tuples):
    from finite_model import Zip

    return Zip(n, tuple(tuples))


def _addr(s, group=None):
    prefix = _NS + (("Schema." + group) if group is not None else "") + "Rules."

    def add(names, *domains):
        for name in names.split():
            s.add(prefix + name, *domains)

    return add


class Mesh:
    def __init__(self, lot, vertices):
        self.lot = int(lot)
        self.h = lot % 8
        self.cap = (lot >> 3) % 8
        self.no3 = bool(lot & 64)
        assert 1 <= self.h <= 5 and 4 <= self.cap <= 6
        self.width = 2 if self.cap == 4 or self.no3 else 3
        self.multi = PAIR if self.width == 2 else PAIR + TRIP
        self.pal = SINGLE + self.multi
        self.vertices = tuple(dict.fromkeys(vertices))
        self.dirs = dirs(self.h)
        self.bins = tuple(2 * d + i for d in self.dirs for i in range(2))
        self._pos = {v: [] for v in self.vertices}
        for v in self.vertices:
            for d in self.dirs:
                self._pos.setdefault(step(v, d), []).append(opp(d))
        assert all(safe(v) for v in self._pos)
        self.edges = tuple((v, d) for v in self.vertices for d in self._pos[v])
        self.neighbors = {v: tuple(self._pos[v]) for v in self.vertices}

    def next(self, d):
        return self.dirs[(self.dirs.index(d) + 1) % len(self.dirs)]

    def prev(self, d):
        return self.dirs[self.dirs.index(d) - 1]

    def build(self, s):
        self.vertex_rules(s)
        self.neighbor_rules(s)
        self.cell_rules(s)
        self.test_rules(s)
        self.side_rules(s)
        self.bond_rules(s)
        self.priority(s)

    def priority(self, s):
        s.priority(VIEW + "M", 0)

    def vertex_rules(self, s):
        add = _addr(s, "Vertex")
        v, multi = self.vertices, self.multi
        add("m_one m_cap nonhard five_hard five_blocker", v)
        add("m_mono", v, range(7))
        add("m_lower m_upper", v, MASK)
        add("thru_mem solid_thru tame_mem contact_mem big_mem hard_contact", v, C)
        add("E_mem O_mem R_mem", v, C, C)
        add("G_single E_partner zigzag_solid zigzag_tame", v, C)
        add("G_big G_mem", v, multi, C)
        add("G_hard G_extra", v, multi)
        add("G_pal", v, MASK)
        if self.width == 3:
            add("G_complement", v, tuple(p for p in TRIP if p < 32))
        add("G_nonedge G_other", v, PAIR)
        add("G_opposite", v, _zip(2, ((p, q) for p in multi for q in PAIR if not p & q)))
        add("E_second G_tame O_tame R_solid R_nonedge", v, C, C)

        def cuts(n):
            return _zip(
                2,
                (
                    (p, q)
                    for p in SINGLE + PAIR
                    for q in MASK
                    if not p & q
                    and (p | q).bit_count() == n - 1
                    and (p.bit_count(), p) < (q.bit_count(), q)
                ),
            )

        for n in range(4, self.cap + 1):
            add("forbid_G", v, cuts(n))
        if self.cap == 6:
            add("forbid_R", v, cuts(6))
        add("zigzag_of", v, C, C, C)
        add(
            "zigzag_more",
            v,
            _zip(3, ((a, b, c) for a, b, c in product(C, repeat=3) if a != b and b != c)),
        )

    def neighbor_rules(self, s):
        add = _addr(s, "Neighbor")
        v, ds = self.vertices, self.dirs
        rail = (v, ds, SIGNS)
        add("cluster_letter", *rail, self.pal)
        add("railY_def railH_def", *rail, C)
        add("railE_def", *rail, PAIR)
        add("miss_def", *rail, range(1, 63))
        self.miss_shortcuts(s)
        add("sample_some", *rail)
        add("sample_width", *rail, MASK)
        add("sample_exact", *rail, self.pal)
        add("sample_railY sample_railH sample_rot", *rail, C)
        add("many_of_pair", *rail, _zip(2, combinations(C, 2)))
        add("many_further many_present single_absent", *rail, C)
        add("many_four", *rail)

        add(
            "sample_step",
            _zip(3, ((v, d, e) for v, e in self.edges if e < 24 for d in ds)),
            SIGNS,
            C,
        )

        edge = _zip(2, self.edges)
        add("omits_blocker omits_choice", v, self.multi)
        add("omits_edge", v, PAIR)
        add("omits_blocker_at", edge, self.multi)
        add("omits_edge_at", edge, PAIR)

        add("shared_contact", edge, C)
        add(
            "R_unique",
            _zip(3, ((v, d, e) for v, d in self.edges for e in self.neighbors[v] if d < e)),
            PAIR,
        )
        add("R_other R_rail", edge, PAIR)
        add("R_of_rail", edge, SIGNS, PAIR)
        if self.width == 3:
            add("triple_dust", edge, SIGNS, TRIP)

        pairs = tuple(
            (v, d, e) for v, d in self.edges for e in self.neighbors[v] if e not in (d, opp(d))
        )
        turn = _zip(2, dict.fromkeys((v, d) for v, d, _ in pairs))
        add("transM_step", _zip(3, pairs), C)
        add("transE_step", _zip(3, pairs), PAIR)
        add("trans_degree", turn, C)
        add("eitherB_def eitherB_letter", turn, PAIR)
        add("cross_single", turn, _zip(2, ((p, a) for p in PAIR for a in C if not ((p >> a) & 1))))
        add("cross_pair", turn, _zip(2, ((p, q) for p, q in product(PAIR, repeat=2) if not p & q)))

    def miss_shortcuts(self, s):
        # Optional propagation shortcuts.
        add = _addr(s, "Neighbor")
        rail = (self.vertices, self.dirs, SIGNS)
        add("miss_hits", *rail, self.multi)
        add(
            "miss_step", *rail, _zip(2, ((p, a) for p in self.pal for a in C if not ((p >> a) & 1)))
        )

    def _cuts(self, v, d):
        ns = self.neighbors[v]
        return tuple(t for t in SIGNS if _flip(d, t) in ns)

    def _both(self):
        return tuple((v, d) for v, d in self.edges if opp(d) in self.neighbors[v])

    def _patches(self):
        # Frontier cells (maximal refinement in the grounded cuts),
        # plus both beam tests.
        for v in self.vertices:
            for d in self.dirs:
                yield (v, gap(d), _WHOLE)
                cuts = self._cuts(v, d)
                for t in SIGNS:
                    yield (v, even(d), _test(t))
                if not cuts:
                    yield (v, even(d), _WHOLE)

                elif len(cuts) == 1:
                    for u in SIGNS:
                        yield (v, even(d), _half(cuts[0], u))
                else:
                    for t in SIGNS:
                        yield (v, even(d), _half(t, 0))
                    yield (v, even(d), _THIN)

    def cell_rules(self, s):
        add = _addr(s, "Cell")
        patch = _zip(3, self._patches())
        add("patch_nonempty", patch)
        add("patch_through_color patch_color_mem patch_thru", patch, C)
        add("patch_incident", patch, C, C)
        add("patch_subedge", patch, PAIR)
        add("patch_multi", patch, _zip(2, combinations(C, 2)))
        add("patch_partner patch_single patch_solid", patch, C)

        cut = _zip(3, ((v, _flip(d, t), t) for v, d in self.edges for t in SIGNS))
        add("split_Y split_H", cut, C)
        add("split_E", cut, PAIR)
        both = _zip(2, self._both())
        add("resplit_Y resplit_H", both, SIGNS, C)
        add("resplit_E", both, SIGNS, PAIR)

        v, ds = self.vertices, self.dirs
        add("edge_recovered", v, PAIR)
        add("innerY_def innerH_def", v, self.bins, C)
        add("fuzzyY_def fuzzyH_def", v, ds, SIGNS, C)
        canon = tuple(d for d in ds if d < 24)
        add("fuzzyY_cover fuzzyH_cover", v, canon, SIGNS, C)
        add("tame_missing contact_missing", v, C)
        add("tame_of_missing", v, ds, C)
        add("solid_inner", v, self.bins, C)
        add("solid_cover", v, canon, C)

    def test_rules(self, s):
        add = _addr(s, "Test")
        v, ds = self.vertices, self.dirs
        rail = (v, ds, SIGNS)

        def receive():
            for v in self.vertices:
                for d, t in product(ds, SIGNS):
                    yield (v, d, t, gap(d if t else self.prev(d)), _WHOLE)
                    cuts = self._cuts(v, d)
                    if t in cuts:
                        h = _half(t, 0)
                    elif 1 - t in cuts:
                        h = _half(1 - t, 1)
                    else:
                        h = _WHOLE
                    yield (v, d, t, even(d), h)

        recp = _zip(5, receive())
        add("test_transferY test_transferH", recp, C)
        add("test_transferE", recp, PAIR)
        add("test_no_O", *rail, PAIR)
        canon = (v, tuple(d for d in ds if d < 24), SIGNS)
        add("test_tame", *canon, C)
        add("U_def residual_def U_residual U_multi residual_multi", *canon, C)
        add("U_exact residual_pair", *canon, PAIR)

        add("free_obstruction", *rail, SIGNS, C)
        add("free_coverage", *rail, C)
        add("free_hits", *rail, SIGNS, self.pal)
        add(
            "free_again",
            *rail,
            SIGNS,
            _zip(2, ((p, a) for p in self.multi for a in C if (p >> a) & 1)),
        )

        def banks():
            for v, d in self.edges:
                both = d in self.neighbors[step(v, d)]
                for t in SIGNS:
                    yield (v, d, t, both)

        add(
            "free_bank",
            _zip(
                5,
                (
                    (v, d, t, u, _THIN if u and b else _half(t, u))
                    for v, d, t, b in banks()
                    for u in SIGNS
                ),
            ),
            C,
        )
        add(
            "bank_union",
            _zip(4, ((v, d, t, _half(1 - t, 1) if b else _WHOLE) for v, d, t, b in banks())),
            TRIP,
        )
        edge = _zip(2, self.edges)
        add("four_of", edge, SIGNS, PAIR)
        add("rail_at_end rail_thru", edge, SIGNS, C)
        add("rail_edge", edge, SIGNS, PAIR)

    def side_rules(self, s):
        add = _addr(s)
        edge = _zip(2, self.edges)
        v, ds = self.vertices, self.dirs
        # Side definitions always; unsupported axial terms allowed
        # when facing a receiver without a full vertex model.
        add("sideY_def sideH_def", v, ds, SIGNS, C)
        add("sideY_cover sideH_cover", edge, C)
        add("side_sub side_thru", edge, SIGNS, C)

        # Opposite-sign twists within mesh and across its boundary.
        boundary = [(w, d) for w in self._pos if w not in self.neighbors for d in self._pos[w]]
        add("side_twist", v, ds, SIGNS, C)
        add("side_twist", _zip(2, boundary), SIGNS, C)
        add(
            "sideY_rail sideH_rail",
            _zip(3, ((w, d, e) for w, d in boundary for e in self._pos[w] if d != e)),
            SIGNS,
            C,
        )

        add(
            "sideY_rail sideH_rail",
            _zip(
                3, ((step(w, d), opp(d), d) for w, d in boundary if d in self.neighbors[step(w, d)])
            ),
            SIGNS,
            C,
        )

        add("axial_Y axial_H", edge, SIGNS, SIGNS, C)
        add("sideE_inner", edge, SIGNS, self.bins, PAIR)
        add("sideE_half", edge, SIGNS, SIGNS, PAIR)
        add("side_probe", edge, SIGNS, PAIR)

        add(
            "side_thin",
            _zip(
                4, ((v, d, u, e) for v, e in self._both() for d in self.neighbors[v] for u in SIGNS)
            ),
            PAIR,
        )
        add("side_test", edge, SIGNS, ds, SIGNS, PAIR)

    def _bonds(self, color):
        # bond_multi needed everywhere-twist.
        # bond_color needed only when not covered by side_rules.
        # In particular always needed between two outer positions.
        for v in self._pos:
            for d in self.dirs:
                w = step(v, d)
                if w not in self._pos:
                    continue
                if not color or (v not in self.neighbors and w not in self.neighbors):
                    for e in self._pos[v]:
                        for f in self._pos[w]:
                            for t, u in product(SIGNS, repeat=2):
                                yield (v, d, e, t, f, u)  # superset; guard filters
                elif v not in self.neighbors:
                    if d in self._pos[w]:
                        for t in SIGNS:
                            yield (v, d, d, t, d, t)
                elif w not in self.neighbors:
                    e = opp(d)
                    if e in self._pos[v]:
                        for t in SIGNS:
                            yield (v, d, e, t, e, t)

    def bond_rules(self, s):
        add = _addr(s)
        add("bond_color", _zip(6, self._bonds(True)), C)
        add("bond_multi", _zip(6, self._bonds(False)), self.multi)
