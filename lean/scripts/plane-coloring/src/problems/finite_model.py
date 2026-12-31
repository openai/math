"""Select finite rule instances and request resolution traces.

A schema supplies the rule names, argument types, and query rows.
Each session checks one query thread. Child sessions inherit the
ground clauses of their parent. The binary stream returns literals,
clause IDs, and solver responses used to choose further instances."""

import os
import struct
import subprocess
from collections import defaultdict
from contextlib import contextmanager, suppress
from operator import index
from pathlib import Path
from typing import NamedTuple


def _check(cond, msg):
    if not cond:
        raise ValueError(msg)


_NONE = 2**32 - 1
_u = struct.Struct("<I").pack
_i = struct.Struct("<i").pack
_start = struct.Struct("<II").pack


class Signature(NamedTuple):
    id: int
    name: str | None
    params: tuple[str, ...]
    widths: tuple[int, ...]


def _name(x):
    return None if x == "-" else bytes.fromhex(x[1:]).decode()


class Signatures:
    """Iterable of all signatures. Index by id or unambiguous name suffix."""

    def __init__(self):
        self._all = []
        self._exact = {}
        self._short = defaultdict(list)

    def _add(self, words):
        i = int(next(words))
        _check(i == len(self), f"bad id: {i}")
        name = _name(next(words))
        ps, ws = [], []
        for _ in range(int(next(words))):
            ps.append(_name(next(words)))
            ws.append(int(next(words)))
        s = Signature(i, name, tuple(ps), tuple(ws))
        self._all.append(s)
        if name is not None:
            _check(name not in self._exact, f"duplicate name: {name}")
            self._exact[name] = s
            parts = name.split(".")
            for i in range(1, len(parts)):
                self._short[".".join(parts[i:])].append(s)

    def __getitem__(self, key):
        if isinstance(key, str):
            s = self._exact.get(key)
            if s is not None:
                return s
            hits = self._short.get(key)
            if not hits:
                raise KeyError(key)
            if len(hits) != 1:
                raise KeyError(f"{key} ambiguous: {[s.name for s in hits]}")
            return hits[0]
        if isinstance(key, Signature):
            key = key.id
        return self._all[key]

    def __len__(self):
        return len(self._all)

    def __iter__(self):
        return iter(self._all)


def _meta(f):
    if not any(line == "finite-model-schema 1\n" for line in f):
        raise ValueError("missing finite_model schema (check Lean stdout)")
    syms = Signatures()
    rules = Signatures()
    rows = None
    for line in f:
        if line.startswith(("node ", "table ")):
            continue
        words = iter(line.split())
        tag = next(words)
        if tag == "sym":
            syms._add(words)
        elif tag == "rule":
            rules._add(words)
        elif tag == "query":
            rows = int(next(words))
        elif tag == "end-schema":
            return syms, rules, rows
        else:
            raise ValueError(f"bad schema tag: {tag}")
    raise ValueError("missing end-schema")


def _bits(x, w):
    x = index(x)
    if x < 0 or x.bit_length() > w:
        raise ValueError(f"{x} not an unsigned {w}-bit value")
    return x


def pack(widths, values):
    """Pack integer fields, first in low bits (SIMD.Codec convention)."""
    offset = acc = 0
    for w, x in zip(widths, values, strict=True):
        acc |= _bits(x, w) << offset
        offset += w
    return acc


def unpack(widths, x):
    out = []
    for w in widths:
        out.append(x & ((1 << w) - 1))
        x >>= w
    return tuple(out)


class Zip(NamedTuple):
    """A domain supplying tuples of values for n consecutive parameters."""

    n: int
    values: object  # iterable of tuples


def _single(w, d):
    size = (w + 7) // 8
    if d is None:
        return _start(1, 0)
    if isinstance(d, range) and d.step == 1 and d.start < d.stop:
        a, b = _bits(d.start, w), _bits(d.stop - 1, w)
        return _start(1, 1) + a.to_bytes(size, "little") + b.to_bytes(size, "little")
    try:
        x = index(d)
    except TypeError:
        # iterable
        data = bytearray()
        n = 0
        for v in d:
            data += _bits(v, w).to_bytes(size, "little")
            n += 1
        return _start(1, 2) + _u(n) + data
    return _start(1, 2) + _u(1) + _bits(x, w).to_bytes(size, "little")


def _domains(sig, domains):
    w = sig.widths
    i = 0
    out = []
    for d in domains:
        if isinstance(d, Zip):
            j = i + index(d.n)
            if not i < j <= len(w):
                raise ValueError(f"bad Zip arity for {sig}")
            widths = w[i:j]
            size = (sum(widths) + 7) // 8
            data = bytearray()
            n = 0
            for row in d.values:
                data += pack(widths, row).to_bytes(size, "little")
                n += 1
            out.extend((_start(j - i, 2), _u(n), data))
            i = j
        else:
            if i >= len(w):
                raise ValueError(f"too many domains for {sig}")
            out.append(_single(w[i], d))
            i += 1
    if i != len(w):
        raise ValueError(f"too few domains for {sig}")
    return b"".join(out)


def _list(values):
    words = tuple(values)
    return struct.pack(f"<I{len(words)}i", len(words), *words)


def _signed_words(data):
    return struct.unpack(f"<{len(data) // 4}i", data)


def _trace(path):
    if path is None:
        return _u(0)
    b = os.fspath(path).encode()
    _check(b and b"\x00" not in b, "invalid trace path")
    return _u(len(b)) + b


def _read(f, n):
    b = f.read(n)
    if len(b) != n:
        raise RuntimeError("unexpected EOF from grounder")
    return b


def _word(f):
    return int.from_bytes(_read(f, 4), "little")


def _done(f):
    _check(_word(f) == 0, "bad response")


def _nums(f):
    n = _word(f)
    return None if n == _NONE else _signed_words(_read(f, 4 * n))


class Stats(NamedTuple):
    vars: int
    clauses: int
    literals: int
    goals: int
    lo: int
    hi: int


def _stats(f):
    return Stats(*struct.unpack("<6I", _read(f, 24)))


def _answer(f):
    n, b, size = struct.unpack("<3I", _read(f, 12))
    return n, b, _read(f, size)


class Schema:
    """One schema file and (inside a with block) one grounder process.

    May hold multiple sessions. Not thread-safe. Do not share or inherit
    across processes.
    """

    def __init__(self, path, *, ground=None, solver=None):
        self.path = Path(path).absolute()
        with self.path.open(encoding="utf8") as f:
            self.syms, self.rules, self.rows = _meta(f)
        self.ground = ground or os.getenv("FINITE_MODEL_GROUND", "./ground")
        self.solver = solver or os.getenv("FINITE_MODEL_SOLVER", "./solver")
        self._p = None
        self._ok = False
        self._entered = False
        self._seq = 0

    def __enter__(self):
        _check(not self._entered, "Schema context may only be entered once")
        self._entered = True
        p = subprocess.Popen(
            [self.ground, "ground", "ipc", self.path, self.solver],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
        )
        self._p = p
        try:
            _check(_word(p.stdout) == 1, "grounder IPC version")
            self._ok = True
            return self
        except BaseException:
            self._abort()
            raise

    def _abort(self):
        self._ok = False
        p = self._p
        p.kill()
        p.wait()
        p.stdout.close()
        with suppress(BrokenPipeError):
            p.stdin.close()

    def __exit__(self, typ, _exc, _tb):
        if not self._ok:
            self._abort()
            if typ is None:
                raise RuntimeError("incomplete grounder IPC")
            return
        self._ok = False
        p = self._p
        try:
            p.stdin.write(_u(0))
            p.stdin.close()
            p.stdout.close()
            code = p.wait()
            if code:
                raise RuntimeError(f"grounder exit {code}")
        except BaseException:
            self._abort()
            raise

    def _call(self, tag, arg, body=b"", read=None):
        message = _start(tag, arg) + body
        if not self._ok:
            raise RuntimeError("not in active Schema context")
        self._ok = False
        self._p.stdin.write(message)
        result = None
        if read is not None:
            self._p.stdin.flush()
            result = read(self._p.stdout)
        self._ok = True
        return result

    def _row(self, row):
        i = index(row)
        if self.rows is None or not 0 <= i < self.rows:
            raise IndexError(i)
        return i

    def keys(self, start=0, stop=None):
        """Iterate query metadata in row range: None for filtered-out,
        else (lot, ix)."""
        if stop is None:
            stop = self.rows
        start, stop = index(start), index(stop)
        _check(0 <= start <= stop <= self.rows, "invalid row range")
        for i in range(start, stop, 65536):
            n = min(stop - i, 65536)
            data = self._call(4, i, _u(n), lambda f, n=n: _read(f, 8 * n))
            for lot, ix in struct.iter_unpack("<II", data):
                yield None if ix == _NONE else (lot, ix)

    @contextmanager
    def _session(self, lot, trace, options, parent=None):
        sid = self._seq
        self._seq += 1
        s = Session(self, lot, sid, options)
        if parent is None:
            self._call(1, sid, _u(lot) + _trace(trace))
        else:
            self._call(2, sid, _u(parent._id) + _trace(trace))
        try:
            yield s
        finally:
            s._id = None
            if self._ok:
                self._call(3, sid, read=_done)

    def session(self, lot, trace=None, **options):
        """Context manager. lot selects parameters, trace is an optional
        fresh file stem, options as for Session.ask."""
        return self._session(index(lot), trace, options)


class Session:
    """One formula (fixed lot), one incremental solver.

    Create via Schema.session or Session.clone.
    Literals are signed integers; literal 1 is always true.
    """

    def __init__(self, schema, lot, sid, options):
        self.schema = schema
        self.lot = lot
        self._id = sid
        self.options = options
        self._sticky = None

    def clone(self, trace=None, **options):
        """New session inheriting current formula (incl. var numbering and
        priorities) and options, but with fresh solver. Does not inherit trace."""
        return self.schema._session(self.lot, trace, self.options | options, self)

    def _call(self, tag, body=b"", read=None):
        return self.schema._call(tag, self._id, body, read)

    def add(self, rule, *domains, ix=None):
        """Bulk instantiate one rule. One domain per parameter, or
        Zip(n,...) in place of n consecutive domains.

        Each single domain can be an unsigned integer, iterable of them
        (range optimized), or None for the whole word domain. Takes Cartesian
        product across domains. Filters by rule guard and nonempty stage range;
        pass ix to additionally filter to ranges covering that ix.
        """
        sig = self.schema.rules[rule]
        ix = _bits(ix, 24) if ix is not None else _NONE
        self._call(10, _start(sig.id, ix) + _domains(sig, domains))

    def vars(self, sym, *domains):
        """Return tuple of positive literals in product order. Domains as
        for add. Activates defining clauses of auto-gates, if any."""
        sig = self.schema.syms[sym]
        return self._call(11, _u(sig.id) + _domains(sig, domains), _nums)

    def info(self, lit):
        """Return (global, symbol signature, args tuple); sign ignored."""

        def read(f):
            g, i, n = struct.unpack("<III", _read(f, 12))
            return g, i, int.from_bytes(_read(f, 8 * n), "little")

        g, i, x = self._call(18, _i(lit), read)
        sig = self.schema.syms[i]
        return bool(g), sig, unpack(sig.widths, x)

    def priority(self, sym, p):
        """Default solver priority for symbol, initially -1. Before first ask."""
        self._call(12, _u(self.schema.syms[sym].id) + _i(p))

    def set_priority(self, literals, p):
        """Override priority per var. Before first ask."""
        self._call(13, _i(p) + _list(literals))

    def stats(self):
        """Formula statistics; lo/hi give common interval of applicability."""
        return self._call(15, read=_stats)

    def assumptions(self, row):
        """Return assumptions tuple for asking a query row; activates
        needed auto-gates. None if filtered out, different lot, or ix
        outside common interval."""
        return self._call(16, _u(self.schema._row(row)), _nums)

    def ask(self, *assumptions, **options):
        """False for UNSAT, True for candidate, None if inconclusive.

        These options can also be set at the session level. Negative freq
        selects sticky mode; if used, use on every call, no assumptions.
        Positive var IDs in view.
        """
        return self._ask(assumptions, **(self.options | options))

    def _ask(self, assumptions, *, budget=-1, freq=0, full=1, high=300, few=4, view=()):
        sticky = freq < 0
        if sticky and assumptions:
            raise ValueError("sticky with assumptions")
        if self._sticky is not None and sticky != self._sticky:
            raise ValueError("sticky mode changed")
        self._sticky = sticky

        view = tuple(view)
        opts = _list((budget, freq, full, high, few, *view))
        n, unsat, data = self._call(17, _list(assumptions) + opts, _answer)
        if unsat:
            self.core = tuple(-x for x in _signed_words(data))
            if not set(self.core) <= set(assumptions):
                raise RuntimeError("unexpected solver core")
            return False
        if not data:
            return None
        width = len(view) or n
        self.rows = [data[i : i + width] for i in range(0, len(data), width)]
        self.row = self.rows[-1]
        self._index = {x: i for i, x in enumerate(view)}
        return True
