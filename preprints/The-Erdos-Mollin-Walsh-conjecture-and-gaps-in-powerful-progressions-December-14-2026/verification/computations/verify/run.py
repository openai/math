if not __debug__:
    raise RuntimeError("Assertions are required")
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import time, subprocess as sp
import hashlib
import sys
source = Path('check.cpp').read_bytes()
assert hashlib.sha256(source).hexdigest() == '7f24de33a7cf012dcf6102b7abb4f8d8c294f7b43b37acfdb84cc502c0fb454e'
Path('record.cpp').write_bytes(source.replace(b'++count_hit;',b'++count_hit; printf("hit %lld %lld%018lld\\n",b,(long long)(n/1000000000000000000LL),(long long)(n%1000000000000000000LL));'))
sp.run('g++ -O3 -std=gnu++17 -fsanitize=undefined -fno-sanitize-recover check.cpp -o check'.split(),check=True)
sp.run('clang++ -O3 -std=gnu++17 record.cpp -o record'.split(),check=True)
jobs = [(i,min(1000,i+9),which) for i in range(1,1001,10) for which in ('check','record')]
def run(t):
    lo,hi,which=t
    res=sp.run(['./'+which,str(lo),str(hi)],stdout=sp.PIPE,text=True,check=True)
    lines=res.stdout.splitlines()
    assert lines[-1].startswith('passed ')
    print(f'{which} {lo} {hi} {lines[-1]}',flush=True)
    return int(lines[-1].split()[-1]),lines[:-1]
with ThreadPoolExecutor(max_workers=int(sys.argv[1])) as pool:
    t0=time.monotonic()
    results=list(pool.map(run,jobs))
    print('Seconds',time.monotonic()-t0)
    assert all(i==j==len(b) and not a for (i,a),(j,b) in zip(results[::2],results[1::2]))
    print('Total per run',sum(i for i,_ in results[::2]))
    Path('pairs-raw.txt').write_text(''.join(l+'\n' for _,hits in results for l in hits))
