"""Verify the partition of the completed jobs and all individual arithmetic witnesses."""
from pathlib import Path
from math import isqrt, prod
from collections import defaultdict
import hashlib, json
if not __debug__: raise RuntimeError("Assertions are required")
assert hashlib.sha256(Path('step2.cpp').read_bytes()).hexdigest()=='f2321ac94d2adc065c22fbfcc91c2befa415162f3d132680faa6d3cb96363ef9'
M=3<<126
data=json.loads(Path('pairs.json').read_text())
def prove_prime(p):
    assert p>=2
    if p<=1000000:
        assert all(p%j for j in range(2,isqrt(p)+1))
        return
    a,factors=data['primes'][str(p)]
    assert all(2<=q<p and k>=1 for q,k in factors)
    assert prod(q**k for q,k in factors)==p-1 and pow(a,p-1,p)==1
    for q,k in factors:
        prove_prime(q)
        assert pow(a,(p-1)//q,p)!=1
for b,n,y,d,p in data['pairs']:
    assert 1<=b and n>2 and n%2 and n*b**3<=M
    assert all(b%(j*j) for j in range(2,isqrt(b)+1))
    assert b**3 * isqrt(n//(b**3))**2==n
    assert y>0 and d>0
    assert all(d%(j*j) for j in range(2,isqrt(d)+1))
    assert y**2*d**3==n+2
    prove_prime(p)
    assert (n-2)%p==0 and (n-2)%(p*p)!=0
    print(b,n,y,d,p)

hits=Path('hits.txt').read_text().splitlines()
assert len({n for _,n,*_ in data['pairs']}) == len(data['pairs']) == 15
assert len(hits) == 43
assert {tuple(map(int,l.split()[1:])) for l in hits}=={(b,n) for b,n,y,d,p in data['pairs']}
print('Verified',len(data['pairs']),'pairs from',len(hits),'raw hits.')

jobs=defaultdict(set)
logs=[]
for file in Path('logs').glob('*.txt'):
    al,ah,bl,bh,j,u=map(int,file.stem.split('-'))
    assert 1<=al<=ah<=3400 and 1<=bl<=bh<=2**22 and 0<=j<u<=256
    jobs[bl,bh,al,ah,u].add(j)
    rows=file.read_text().splitlines()
    assert rows[-1]=='passed %d'%(len(rows)-1)
    for row in rows[:-1]:
        marker,b,n=row.split()
        assert marker=='hit' and bl<=int(b)<=bh
    logs.extend(rows[:-1])
assert sum(map(len,jobs.values())) == 2198
assert sorted(logs)==hits

# Verify exact partition in b, full a coverage where 3a²≤8b, and all j residue classes.
boxes=defaultdict(list)
for (bl,bh,al,ah,u),indices in jobs.items():
    assert indices==set(range(u))
    boxes[bl,bh].append((al,ah))
next_b=1
for (bl,bh),blocks in sorted(boxes.items()):
    assert bl==next_b
    next_b=bh+1
    next_a=1
    for al,ah in sorted(blocks):
        assert al==next_a
        next_a=ah+1
    assert 3*next_a**2>8*bh
assert next_b**6>M
print('Verified domain coverage and output of',sum(map(len,jobs.values())),'job logs.')
