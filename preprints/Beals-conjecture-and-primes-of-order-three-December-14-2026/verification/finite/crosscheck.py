"""Independent small-range tests for check.cpp, plus the full input counts."""
from itertools import combinations_with_replacement
from math import gcd, isqrt
from pathlib import Path
from subprocess import check_output
import sys


def sets(bits):
    limit = 1 << bits
    # Iterate by base, adding each consecutive exponent until the bound fails.
    max_base = isqrt(isqrt(limit - 1))
    fourth = {b**4 for b in range(1, max_base + 1)}
    values = fourth.copy()
    for b in range(2, max_base + 1):
        value = b**5
        while value < limit:
            values.add(value)
            value *= b
    return values, fourth, values - fourth


def unsieved(inputs, targets, differences):
    pairs = sums = diffs = primitive = 0
    for x, y in combinations_with_replacement(inputs, 2):
        pairs += 1
        if x + y in targets:
            sums += 1
            primitive += gcd(x, y) == 1
        if differences and abs(x - y) in targets:
            diffs += 1
            primitive += gcd(x, y) == 1
    return dict(pairs=pairs, equal_sum=sums, equal_diff=diffs, primitive=primitive)


def fields(line):
    return dict(token.split('=') for token in line.split())


def largest_exponents(bits):
    # Count nonunits by their largest exponent via downward subtraction.
    counts = [0]*bits
    for k in range(bits-1, 3, -1):
        lo, hi = 1, 1 << ((bits+k-1)//k)
        while lo+1 < hi:
            mid = (lo+hi)//2
            if mid**k < 1 << bits:
                lo = mid
            else:
                hi = mid
        counts[k] = lo - 1 - sum(counts[2*k::k])
    return 1+sum(counts), sum(v for k, v in enumerate(counts) if k % 4)


def check(bits, lines):
    limit = 1 << bits
    values, fourth, rest = sets(bits)
    expected = dict(limit_exclusive=str(limit), values=str(len(values)), residual=str(len(rest)))
    if fields(lines[0]) != expected:
        raise ValueError((bits, lines[0], expected))
    if largest_exponents(bits) != (len(values), len(rest)):
        raise ValueError(('exponent counts', bits))
    if bits == 74:
        print('Full input counts verified', expected)
        return

    cubes = {b**3 for b in range(1, 1 << ((bits+2)//3)) if b**3 < limit}
    case_data = [('3', values, cubes), ('4', values, fourth), ('residual', rest, rest)]
    for line, (name, inputs, targets) in zip(lines[1:4], case_data, strict=True):
        observed = fields(line)
        expected = unsieved(inputs, targets, name != 'residual')
        if observed['target'] != name or any(int(observed[k]) != v for k, v in expected.items()):
            raise ValueError((bits, name, observed, expected))
    if lines[4:] != ['PASS']:
        raise ValueError((bits, lines))
    print(f'bits={bits} values={len(values)} residual={len(rest)} direct counts agree')


if __name__ == '__main__':
    binary, full_log = sys.argv[1:]
    for bit in (1, 4, 5, 8, 9, 12, 16, 24, 31, 32, 33, 40, 41):
        check(bit, check_output([binary, str(bit)], text=True).splitlines())
    check(74, Path(full_log).read_text().splitlines())
    print('PASS')
