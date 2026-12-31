from squares import *
from itertools import groupby

def bit(f,a,b,l,r):
    for t in pm:
        up=f.new()
        f.goal(up,f.conj(-t*l,t*r))
        for x,y in [(a,l),(l,r),(r,b),(a,b),(a,r),(l,b)]:
            f.add(up,t*x,-t*y)

def at(v,i):
    # moving i odd
    f=v.f
    return (v.out[i-1,1],v.out[(i+1)%f.n,-1],
            v.out[i,-1],v.out[i,1])
def wave(v):
    f=v.f
    for i in range(1,f.n,2):
        for c in C:
            bit(f,*(a.A[c] for a in at(v,i)))
    for p in f.pal:
        f.goal(v.G[p],f.dis(*(f.conj(*match(v.out[i,1].A,p)) for i in range(1,f.n,2))))

def idle(h,stars):
    f=regal(h,stars,moving=range(1,h,2))
    for p in stars:
        wave(f.at(*p))
    return f

def light(f,v,i,j):
    # gift flank
    a=End(v,i)
    def cross(X,Y):return f.dis(*(f.conj(X[c],Y[c]) for c in C))
    return -f.conj(v.m[5],a.hot[0],v.nb[j].m[4],
        cross(a.l,v.out[j,1].A),cross(a.r,v.out[j,-1].A))

def lighting():
    # prove enabled clause (at P with first-end heat, neither clockwise nor
    # counterclockwise neighbor can be high swapping)
    f=idle(2,[(),(0,),(2,)])
    v=f.at()
    f.imp(1,-light(f,v,0,2),*code(v,base[P]))
    # normalize an angle letter: differing so some diagonal
    f.add(*(f.conj(*on(v.out[0,t].A,5)) for t in pm))
    with f.solver() as s:
        assert s.ask(view=[1]) is False

# suggest contradiction queries as (mode,d,p,q,r)
# 0 adjacent (p,q only)
# 1 static credit
# 2 moving credit
# 3 axis
def dst(p):
    return typ(spin(p)) if p[-1] else 4
def hot(p):return any(p[0][-1])
def letters(p):return p[0][2]

@cache
def bill(p):
    if dst(p)>3:return {}
    (t,*z),_,(l,r),_=p[0]
    pal=sum(p[-1][0][1:])
    if any(p[1]&a and pal&b and not p[1]&b for i,a in enumerate(z) for b in (z[i-1],z[(i+1)%len(z)])):
        return {}
    diags={a|z[i-2] for i,a in enumerate(z)}
    def ok(x):
        if not pal&x==x:return False
        if dst(p)==S:return bool(p[-1][0][1]&~x)
        if dst(p)==T:return True
        if t==P:return hot(p) and bool((l|r)&~x)
        return sid(p)==30 or sid(p)==29 and not hot(p)
    return {x:({q for q in Pair if q&x==q and q not in diags}
               if t==P else Pair)
            for d in diags for c in C if c not in z
            for x in [d+c,63-d-c] if ok(x)}

def flank(p,q):
    l,r=letters(p)
    a,b=letters(q)
    return (dst(p)<T and dst(q) in (D,P,S) or
            l&b and a&r and (l not in C or r not in C)
            and (typ(p)==D or a==r and b==l or not T in (dst(p),dst(q))))

@cache
def normal(mode,d,p,q,r=()):
    h=inv(frames[p[0][0]])
    p,q,r=turn(h,p),turn(h,q),r and turn(h,r)
    return min(
        (mode,w*h[1]%12,turn(h,x),turn(h,y),r and turn(h,r))
        for h in stab[typ(p)]
        for w,x,y in [(d,p,q)]+([(-d,q,p)] if mode==0 else []))

def cases(d,shape):
    for i,row in enumerate(shape):
        g=d if i in (0,3) else (d+6)%12
        for j,p in enumerate(row):
            if typ(p)>=T or not p[-1]:continue
            q=row[1-j]
            gap=g if j==0 else (-g)%12
            if sid(p)==18:yield normal(3,0,p,p)
            if gap in (2,10) and flank(p,q):yield normal(0,gap,p,q)
            if sid(p)==18 or sid(q)==18:continue
            r=shape[i^(1<<j)][1-j]
            tokens=r[-1][1] if r[-1] else ()
            if any((63^x) in bill(q) and set(tokens).isdisjoint(goal)
                   for x,goal in bill(p).items()):
                if sid(p)==30 and sid(q)==29:
                    yield normal(2,gap,p,q)
                elif sid(q)==30 and sid(p)==29:
                    yield normal(2,(-gap)%12,q,p)
                else:
                    yield normal(1,gap,p,q,r)

def test(mode,d):
    if mode==1 and d!=4:
        f=sq(d)
        x,y=f.xy[0],f.ab[0]
    else:
        h=4 if d%2 else 2
        k=d*h//2
        stars=[(),(0,)]
        if mode in (0,1):stars.append((k,))
        if mode==1:stars.append((0,k))
        f=idle(h,stars)
        x=End(f.at(),0)
        y=End(f.at(),k)
    if mode==1:
        for e in (x,y):
            for t in pm:f.add(light(f,e.v,e.i,(e.i+t*f.h)%f.n))
        z=End(x.rev.v,y.i)
    return f, lambda p,q,r:x.lits(p)+y.lits(q)+(z.lits(r) if r else [])


def group_test(tasks):
    mode,d=tasks[0][:2]
    f,assume=test(mode,d)
    win=set()
    with f.solver(view=[1],full=0) as s:
        for key in tasks:
            assert key[:2]==(mode,d)
            if s.ask(*assume(*key[2:]),budget=500 if mode==0 else 10000) is False:
                win.add(key)
    return win

def polish(data,pool):
    lighting()
    tasks=sorted({q for d,r in data for q in cases(d,r)})
    jobs=[list(g) for _,g in groupby(tasks,key=lambda r:r[:2])]
    wins=set().union(*pool.map(group_test,jobs,chunksize=1))
    return [(d,r) for d,r in data if wins.isdisjoint(cases(d,r))]
