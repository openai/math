if not __debug__:
    raise RuntimeError("Assertions are required")
import hashlib, pathlib, concurrent.futures as cf, time, subprocess as sp, sys
P=pathlib.Path
source=P('step2.cpp').read_bytes()
assert hashlib.sha256(source).hexdigest() == 'f2321ac94d2adc065c22fbfcc91c2befa415162f3d132680faa6d3cb96363ef9'
print('SHA-256', hashlib.sha256(source).hexdigest(), flush=True)
sp.run('clang++ -O3 -std=gnu++17 -march=native step2.cpp -o step2'.split(),check=True)
P('logs').mkdir(exist_ok=True)
t0=time.monotonic()
jobs=[]
def part(al,ah,bl,bh,n=1):
    for i in range(n):
        jobs.append((al,ah,bl,bh,i,n))
ah=3400
part(1,ah,1,1,40)
part(1,ah,2,16,16)
part(1,ah,17,128,16)
part(1,ah,129,1024,16)
for lo,hi,r in [(1025,8192,4),(8193,65536,4),(65537,524288,4),(524289,1<<22,2)]:
    for al in range(1,ah+1,r):
        if 3*al**2>8*hi: break
        part(al,min(al+r-1,ah),lo,hi)
print(len(jobs),'jobs',flush=True)
def do(t):
    name='-'.join(map(str,t))
    log=P('logs')/(name+'.txt')
    if log.is_file():
        data=log.read_text()
        tm=0.
    else:
        start=time.monotonic()
        data=sp.check_output(['./step2',*map(str,t)],text=True)
        tm=time.monotonic()-start
    lines=data.splitlines()
    assert lines[-1]=='passed %d'%(len(lines)-1)
    if tm: log.write_text(data)
    return lines[:-1],tm
hits=[]
dt=0.
with cf.ThreadPoolExecutor(max_workers=int(sys.argv[1])) as pool:
    active={pool.submit(do,t):t for t in jobs}
    for i,j in enumerate(cf.as_completed(active)):
        rows,tm=j.result()
        dt+=tm
        hits.extend(rows)
        print(i+1,active[j],len(rows),round(tm,2),round(dt,2),round(time.monotonic()-t0,2),flush=True)
P('hits.txt').write_text(''.join(l+'\n' for l in sorted(hits)))
print('success',len(hits),len(set(hits)),round(dt,2),round(time.monotonic()-t0,2))
