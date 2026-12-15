"""Independent low-height check of the finite algorithm, using only Python and g++."""
from pathlib import Path
import hashlib, math, subprocess, tempfile

if not __debug__:
    raise RuntimeError('Assertions required')
bits = 42
M = 1 << bits
src = Path(__file__).with_name('check.cpp').read_text()
assert hashlib.sha256(src.encode()).hexdigest() == '7f24de33a7cf012dcf6102b7abb4f8d8c294f7b43b37acfdb84cc502c0fb454e'
src = src.replace('top=1<<19', f'top=1<<{bits // 6}')
src = src.replace('(H(1)<<114)', f'(H(1)<<{bits})')
src = src.replace('++count_hit;', r'++count_hit; printf("%lld %lld\n",b,(long long)n);')
src = src.replace('return narrow(dot(u,v)/scale);', 'assert(dot(u,v)%scale==0); return narrow(dot(u,v)/scale);')
src = src.replace('f[j]=narrow((c*power(u,d-j)*power(v,j)).x/den);',
                  '{H h=(c*power(u,d-j)*power(v,j)).x; assert(h%den==0); f[j]=narrow(h/den);}')
with tempfile.TemporaryDirectory() as tmp:
    exe = Path(tmp) / 'reduced'
    subprocess.run(['g++', '-std=gnu++17', '-O2', '-D_GLIBCXX_ASSERTIONS', '-fsanitize=undefined',
                    '-fno-sanitize-recover', '-x', 'c++', '-', '-o', str(exe)], input=src, text=True, check=True)
    out = subprocess.check_output([str(exe)], text=True).splitlines()
assert out[-1] == f'passed {len(out)-1}'
computed = {tuple(map(int, s.split())) for s in out[:-1]}

# Generate every powerful n satisfying 4|n and nb^3 <= M, b squarefree.
left = {}
b = 1
while b**6 <= M:
    if all(b % (p*p) for p in range(2, math.isqrt(b)+1)):
        for a in range(1, math.isqrt(M)//(b**3)+1):
            n = b**3 * a*a
            if n % 4 == 0:
                left[n] = b
    b += 1

# Find every overlap with all numbers y²z³ <= M+1. Non-squarefree z is harmless.
direct = set()
z = 1
while z**3 <= M+1:
    cube = z**3
    for y in range(1, math.isqrt((M+1)//cube)+1):
        n = cube*y*y-1
        if n in left:
            direct.add((left[n], n))
    z += 1
assert computed == direct, computed ^ direct
print(f'Bound 2^{bits}, {len(left)} potential centers, {out[-1]}, {len(direct)} distinct pairs')
for b, n in sorted(direct):
    print(b, n)
