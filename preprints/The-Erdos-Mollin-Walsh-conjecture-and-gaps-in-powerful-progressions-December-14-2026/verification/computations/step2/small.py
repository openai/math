if not __debug__:
    raise RuntimeError("Assertions are required")
"""Check a reduced enumeration against all integers of the form i²j³."""
from pathlib import Path
import math, subprocess as sp, tempfile, hashlib
source=Path('step2.cpp').read_bytes()
assert hashlib.sha256(source).hexdigest()=='f2321ac94d2adc065c22fbfcc91c2befa415162f3d132680faa6d3cb96363ef9'
source=source.replace(b'(U(3)<<126)',b'(U(1)<<42)')
source=source.replace(b'H z=(c*power(u,d-j)*power(v,j)).x/den;',b'H z=(c*power(u,d-j)*power(v,j)).x; assert(z%den==0); z/=den;')
source=source.replace(b'return narrow(dot(u,v)/scale);',b'assert(dot(u,v)%scale==0); return narrow(dot(u,v)/scale);')
with tempfile.TemporaryDirectory() as tmp:
    exe=Path(tmp)/'step'
    sp.run(['g++','-std=gnu++17','-O2','-fsanitize=undefined','-fno-sanitize-recover','-x','c++','-','-o',exe],input=source,check=True)
    lines=sp.check_output([exe,'1','3400','1','128','0','1'],text=True).splitlines()
assert lines[-1]=='passed %d'%(len(lines)-1)
computed={(int(b),int(n)) for _,b,n in (s.split() for s in lines[:-1])}
left={}
for b in range(1,129,2):
    if any(b%(i*i)==0 for i in range(3,math.isqrt(b)+1,2)):continue
    for i in range(1,(1<<21)//(b**3)+1,2):
        n=i*i*b**3
        if n>2: left[n]=b
direct=set()
for j in range(1,16385,2):
    cube=j**3
    for i in range(1,math.isqrt(((1<<42)+2)//cube)+1,2):
        n=i*i*cube-2
        if n in left: direct.add((left[n],n))
assert computed==direct, computed^direct
print('Bound 2^42, %d possible centers, %d raw hits, %d unique pairs'%(len(left),len(lines)-1,len(computed)))
for b,n in sorted(direct): print(b,n)
