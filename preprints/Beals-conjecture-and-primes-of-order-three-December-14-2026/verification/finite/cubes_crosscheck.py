"""Cross-check cubes.cpp in the basis (t+d*sqrt(-3))/2 with direct cubing."""
from math import gcd, isqrt
from pathlib import Path
from subprocess import check_output
import sys


def multiply(x, y):
    t, d = x
    u, e = y
    return (t*u-3*d*e)//2, (t*e+d*u)//2


def kth_power(n, k):
    lo, hi = 1, 1 << ((n.bit_length()+k-1)//k)
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**k <= n:
            lo = mid
        else:
            hi = mid
    return lo**k == n


def count_roots(m):
    # In doubled trace coordinates, t >= 3d >= 0 and t == d (mod 2).
    return sum(1+(isqrt(4*m-3*d*d)-3*d)//2
               for d in range(isqrt(m//3)+1)) - 1


def direct(m, k, j):
    units = [(2, 0), (-2, 0), (1, 1), (1, -1), (-1, 1), (-1, -1)]
    positive = exact = nonzero = primitive = 0
    for d in range(isqrt(m//3)+1):
        for t in range(max(2, 3*d), isqrt(4*m-3*d*d)+1, 2):
            power = (0, 2) if j else (2, 0)
            for _ in range(k):
                power = multiply(power, (t, d))
            for unit in units:
                u, e = multiply(power, unit)
                x, y = (e-u)//2, (-e-u)//2
                if x+y <= 0:
                    continue
                positive += 1
                if kth_power(x**3+y**3, k):
                    exact += 1
                    if x*y:
                        nonzero += 1
                        primitive += gcd(x, y) == 1
    return dict(positive=positive, exact=exact, nonzero=nonzero, primitive=primitive)


def check(bits, lines):
    if lines[0] != f'norm_power_exclusive=2^{bits}' or lines[-1] != 'PASS':
        raise ValueError((bits, lines))
    cases = [(k, j) for k in range(4, 41) for j in range(2)]
    direct_rows = 0
    for (k, j), line in zip(cases, lines[1:-1], strict=True):
        row = {key: int(val) for key, val in (kv.split('=') for kv in line.split())}
        m = row['max_norm']
        if (row['k'], row['j']) != (k, j) or not m**k < (1 << bits) <= (m+1)**k:
            raise ValueError((bits, line))
        if row['roots'] != count_roots(m):
            raise ValueError(('root count', bits, line))
        if bits < 112 or k >= 8:
            expected = direct(m, k, j)
            if any(row[key] != count for key, count in expected.items()):
                raise ValueError((bits, line, expected))
            direct_rows += 1
    print(f'bits={bits} norm limits and root counts agree in {len(cases)} rows'
          f', direct signed cube checks agree in {direct_rows} rows')


if __name__ == '__main__':
    binary, full_log = sys.argv[1:]
    for bits in (1, 8, 24, 40, 56):
        check(bits, check_output([binary, str(bits)], text=True).splitlines())
    check(112, Path(full_log).read_text().splitlines())
    print('PASS')
