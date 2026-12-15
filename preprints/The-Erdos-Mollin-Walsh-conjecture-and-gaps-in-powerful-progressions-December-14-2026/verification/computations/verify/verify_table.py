"""Independent verification of all logged hits. Use Python without -O."""
import json
from collections import Counter
from math import prod,isqrt
from pathlib import Path
from functools import lru_cache
if not __debug__:
    raise RuntimeError("Assertions required")
cert=json.loads(Path('primes.json').read_text())
@lru_cache(None)
def check_prime(p):
    if p==2:
        return
    assert p>2
    z,factors=cert[str(p)]
    assert prod(factors)==p-1 and pow(z,p-1,p)==1
    for q in set(factors):
        assert 1<q<p
        check_prime(q)
        # ord_p(z)=p-1 implies #units mod p >= p-1, proving primality.
        assert pow(z,(p-1)//q,p)!=1

expected=Counter()
for row in Path('pairs.tsv').read_text().splitlines()[1:]:
    n,a,b,c,d,p,hits=map(int,row.split())
    assert min(a,b,c,d,hits)>0 and n%4==0 and n*b**3<=2**114
    assert n==a**2*b**3 and n+1==c**2*d**3
    assert all(x%(i*i) for x in (b,d) for i in range(2,isqrt(x)+1))
    check_prime(p)
    assert (n-1)%p==0 and (n-1)%(p*p)!=0
    assert (n,b) not in expected
    expected[n,b]=hits
raw=Counter()
for row in Path("pairs-raw.txt").read_text().splitlines():
    label,b,n=row.split()
    assert label=='hit'
    raw[int(n),int(b)]+=1
assert expected==raw
assert len({n for n,b in raw}) == len(raw) == 46
assert sum(raw.values()) == 137
print(sum(raw.values()),"hits,",len(raw),"distinct even powerful pairs,",len(cert),"non-base Lucas certificates verified")
print("Distinct nonsquare successors",sum(isqrt(n+1)**2!=n+1 for n,b in raw))
print("Maximum center",max(raw)[0])
print("Maximum b",max(b for n,b in raw))
