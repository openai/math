"""Optional generation of certificates. verify.py checks them using standard Python alone."""
from pathlib import Path
from math import isqrt, prod
import json
from sympy import factorint

primes={}
def certify(p):
    if p<=1000000 or str(p) in primes:return
    factors={int(x):int(k) for x,k in factorint(p-1).items()}
    for q in factors:certify(q)
    for a in range(2,p):
        if pow(a,p-1,p)==1 and all(pow(a,(p-1)//q,p)!=1 for q in factors):
            primes[str(p)]=[a,list(factors.items())]
            return
    raise AssertionError(p)

pairs=[]
for b,n in sorted({tuple(map(int,l.split()[1:])) for l in Path('hits.txt').read_text().splitlines()},key=lambda t:t[1]):
    factors={int(x):int(k) for x,k in factorint(n+2).items()}
    d=prod(p for p,k in factors.items() if k%2)
    y=isqrt((n+2)//(d**3))
    assert y*y*d**3==n+2
    p=min(int(p) for p,v in factorint(n-2).items() if v==1)
    certify(p)
    pairs.append([b,n,y,d,p])
Path('pairs.json').write_text(json.dumps(dict(pairs=pairs,primes=primes),indent=2)+'\n')
