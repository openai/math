"""Additional clean run of the unchanged source, without logging candidates."""
from pathlib import Path
from hashlib import sha256
from concurrent.futures import ThreadPoolExecutor
import subprocess as sp
if not __debug__: raise RuntimeError('Assertions required')
digest=sha256(Path('check.cpp').read_bytes()).hexdigest()
assert digest=='7f24de33a7cf012dcf6102b7abb4f8d8c294f7b43b37acfdb84cc502c0fb454e'
print(digest,flush=True)
print(sp.check_output(['clang++','--version'],text=True).splitlines()[0],flush=True)
sp.run('clang++ -O3 -std=gnu++17 check.cpp -o pristine'.split(),check=True)
def test(ab):
    a,b=ab
    line=sp.check_output(['./pristine',str(a),str(b)],text=True)
    v=int(line.split()[-1])
    assert line==f'passed {v}\n'
    return a,b,v
bounds=[(a,a) for a in range(1,11)]+[(a,a+9) for a in range(11,1001,10)]
with ThreadPoolExecutor(16) as pool:
    rows=list(pool.map(test,bounds))
total=0
start=1
for a,b,v in rows:
    assert a==start
    start=b+1
    total+=v
    print(a,b,'passed',v)
print('total',total)
assert start==1001 and total==137
