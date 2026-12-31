
from regal import *
from functools import cache

D,P,T,S=range(4)
base=[(D,1,2,4,8),(P,1,2,4,8,16),(T,7),(S,3,12)]
group=list(product(permutations(C),pm))
def crown_sig(t,r):
    j=r.index(min(r))
    return (t,*r[j:],*r[:j])

@cache
def mv(h,x):
    return sum(d for c,d in zip(C,h[0]) if x&c)

def sig(h,s):
    t,*r=s
    m=[mv(h,x) for x in r]
    return crown_sig(t,m[::h[1]]) if t<T else (t,*m)
stab=[[h for h in group if sig(h,s)==s] for s in base]
def half(h,w):
    s,pay,lr,hot=w
    return (sig(h,s),tuple(sorted(mv(h,x) for x in pay)),
            tuple(mv(h,x) for x in lr[::h[1]]),hot[::h[1]])
def turn(h,p):
    a,n,b=p
    return half(h,a),mv(h,n),half(h,b) if b else ()

# active if crown and raw switch and (uses blocker or uses 2 outside where y.G)
def openbit(v,i):
    f=v.f
    w=v.nb[i]
    l,r=[v.out[i,t].A for t in pm]
    diff=f.dis(*(f.conj(l[c],-r[c]) for c in C)) # palette incomparable!
    ok=[f.conj(v.M[c],f.dis(l[c],r[c])) for c in C]
    ok += [f.conj(w.G[c+d],l[c],r[d]) for c,d in permutations(C,2)]
    return f.conj(v.C,diff,f.dis(*ok))
def code(v,s):
    assert s in frames
    p,*r=s
    yield from match(v.M,sum(r))
    if p<T:
        for c,d in zip(r,r[1:]+r[:1]):yield v.next[c,d]
    if p==S:
        yield v.G[r[0]]
        yield -v.C


def read(s,v):
    cols=s.sel(v.M); m=sum(cols)
    r=dict(s.sel(v.next))
    if r:
        x=[min(r)]
        for i in range(len(r)-1):x.append(r[x[-1]])
        return (D if len(x)==4 else P,*x)
    if len(cols)==3:return T,m
    for a in Pair:
        if s.val(v.G[a]):return S,a,m^a
    raise ValueError

class End:
    def __init__(e,v,i,rev=None):
        e.v=v
        e.i=i
        f=v.f
        w=v.nb[i]; j=f.opp(i)
        if rev is None:
            e.active=f.dis(openbit(v,i),openbit(w,j))
            e.near=union(f,v.near[i],w.near[j])
            e.rev=End(w,j,e)
        else:
            e.rev=rev
            e.active,e.near=rev.active,rev.near
        e.l,e.r=[v.out[i,t].A for t in pm]
        e.calm={c:f.conj(v.near[i][c],f.dis(e.l[c],e.r[c])) for c in C}

        e.pay={p:f.conj(e.active,v.C,v.pay[i][p]) for p in Pair}
        ice=f.conj(e.active,v.m[4],w.m[4],-v.m[5],-w.m[5],
                   f.dis(*(f.conj(*on(v.M,p),*on(w.M,p),-v.E[p],-w.E[p]) for p in Pair)))
        e.hot=[]
        for a in pm:
            cap=union(f,*(v.out[(i+a*f.h)%f.n,t].E for t in pm),keys=Pair)
            e.hot.append(f.conj(ice,f.dis(*(
                f.conj(cap[p],*(-x for x in on(w.M,p))) for p in Pair))))

        def meet(x,y):return f.dis(*(f.conj(x[c],y[c]) for c in C))
        sw=[]
        for a in pm:
            l,r=[v.out[(i+a*f.h)%f.n,t].A for t in pm]
            sw.append(f.conj(meet(l,e.r),meet(r,e.l)))
        gift=f.conj(e.active,v.m[5],w.C,-w.m[5],
                    *(-meet(w.out[j,t].A,w.M) for t in pm),f.dis(*sw))
        e.hot=[f.dis(x,gift) for x in e.hot]

    def lits(e,p):
        a,n,b=p
        w=list(e.half(a))
        if b:
            w.extend(e.rev.half(b))
            w.extend(match(e.near,n))
            w.append(e.active)
        else:
            w.extend(match(e.calm,n))
            w.append(-e.active)
        return w
    def half(e,a):
        s,pay,(l,r),hot=a
        return (*code(e.v,s),*match(e.l,l),*match(e.r,r),
                *(x if p in pay else -x for p,x in e.pay.items()),
                *(x if y else -x for x,y in zip(e.hot,hot)))
    def here(e,s):
        sig=read(s,e.v); assert sig in frames
        return (sig,tuple(sorted(s.sel(e.pay))),
                (sum(s.sel(e.l)),sum(s.sel(e.r))),
                tuple(map(s.val,e.hot)))
    def get(e,s):
        if s.val(e.active):
            return (e.here(s),sum(s.sel(e.near)),e.rev.here(s))
        return (e.here(s),sum(s.sel(e.calm)),())


def spin(p):
    a,n,b=p
    return (b,n,a)

def idh():
    return tuple(C),1
def inv(h):
    return tuple(C[h[0].index(c)] for c in C),h[1]

frames={s:idh() for s in base}
for h in group:
    if h[1]==1:
        for s in base:
            frames.setdefault(sig(h,s),h)

def norm(p):
    return turn(inv(frames[p[0][0]]),p)


def parse(row):
    def colors(x):return sum(c for c in C if name(c) in x)
    def side(x):
        s,r=x.split(":")
        t="DPTS".index(s[0]);s=s[1:]
        sig=(t,*map(colors,s if t<T else s.split("_")))
        pair,*pay=r.split("+")
        hot=tuple(c=="*" for c in pair[-2:])
        assert len(hot)==2 and sig in frames
        lr=tuple(map(colors,pair.split(">")))
        assert len(lr)==2
        tok=set(map(colors,pay))
        if t<T:tok.update(x for x in lr if x in Pair)
        assert tok<=set(Pair)
        return (sig,tuple(sorted(tok)),lr,hot)
    a,n,b=row.split("-")
    return side(a),colors(n),side(b)

with open("spines") as f: spines=list(map(parse,f.read().split()))

def typ(p):return p[0][0][0]

Q=[{} for s in base]
for sid,p in enumerate(spines):
    assert p[0][0]==base[typ(p)]
    for r in p,spin(p):
        t=typ(r)
        for h in stab[t]:
            assert Q[t].setdefault(turn(h,norm(r)),sid)==sid

letters=[[5,10,16,32],[5,10,20,9,18,32],[8,16,32],[3,16,32]]
for t in range(4):
    for l,r in product(letters[t],repeat=2):
        a=(base[t],(),(l,r),(False,False))
        if t<T and (l not in C or r not in C):
            if l==r:
                for c in bits[l]: Q[t][a,c,()]=-1
        else:
            Q[t][a,0,()]=-1

def pipes(s):
    h=frames[s]
    return {turn(h,p):i for p,i in Q[s[0]].items()}



def census():
    for t,signature in enumerate(base):
        f=regal(1,[(),(0,)])
        e=End(f.at(),0)
        f.imp(1,*code(f.at(),signature))
        for p in Q[t]:
            f.add(*(-x for x in e.lits(p)))
        with f.solver() as s: assert s.ask() is False
