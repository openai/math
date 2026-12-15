"""Build witnesses using SymPy. Check the resulting file independently with verify_table.py."""
from collections import Counter
from sympy import factorint
from math import isqrt, prod
from pathlib import Path
hits = Counter()
for line in Path("pairs-raw.txt").read_text().splitlines():
    _,b,n = line.split()
    hits[int(n),int(b)] += 1
with Path("pairs.tsv").open("w") as f:
    print('n','a','b','c','d','prime_in_n_minus_one','hits',sep='\t',file=f)
    for (n,b),count in sorted(hits.items()):
        a=isqrt(n//b**3)
        d=prod(p for p,k in factorint(n+1).items() if k%2)
        c=isqrt((n+1)//d**3)
        witness=min(p for p,k in factorint(n-1).items() if k==1)
        print(n,a,b,c,d,witness,count,sep='\t',file=f)

# Short Lucas certificates to make prime witnesses independently checkable.
import json
cert = {}
def certify(p):
    if p == 2 or p in cert:
        return
    factors = [int(q) for q,k in factorint(p-1).items() for _ in range(k)]
    z=2
    while pow(z,p-1,p)!=1 or any(pow(z,(p-1)//q,p)==1 for q in set(factors)):
        z+=1
    cert[p]=[z,factors]
    for q in set(factors):
        certify(q)
for row in Path('pairs.tsv').read_text().splitlines()[1:]:
    certify(int(row.split()[5]))
Path('primes.json').write_text(json.dumps(cert,sort_keys=True)+'\n')
