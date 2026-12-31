from fan import *
from functools import cache
from copy import copy
from contextlib import ExitStack, contextmanager

from dataclasses import dataclass, replace
from collections import Counter

# Wheel
P=Pair+Trip

def project(v):
    f=v.f
    eligible={p:v.G[p] for p in Pair}
    for p in Trip:
        eligible[p]=f.conj(v.G[p],*(-v.G[q] for q in Pair if p&q==q))

    # selected subpalette of each blocker
    to={}
    for p in P:
        options={p:eligible[p]}
        for q in Pair:
            if q!=p and p&q==q:
                t=f.new()
                f.imp(t,v.G[p],eligible[q])
                options[q]=t
        f.add(-v.G[p],*options.values())
        f.most(options.values(),1)
        to[p]=options

    for a in v.out.values():
        a.may=f.vec(P,True) # projected cluster
        a.pick=f.vec(P,True,p=0) # sample
        f.sub(a.pick,a.may)
        f.sub(a.may,eligible)
        f.add(*a.pick.values())
        for p in P:
            notthis=match(a.A,ALL^p)
            for q,t in to[p].items():
                f.add(-t,-a.B[p],a.may[q])
                f.add(-t,*notthis,a.pick[q])
            f.add(-a.may[p],*(a.B[q] for q in P if p&q==p))
            f.imp(a.pick[p],*on(a.A,p))
        f.most(a.pick.values(),1)
        a.here={c:f.dis(*(a.pick[p] for p in P if p&c)) for c in C}

        # may unanimous ⇒ actual core
        for c in C:f.add(a.H[c],*(a.may[p] for p in P if not p&c))
    return eligible

def diff(f,l,r):
    f.add(*(f.conj(a.here[c],-b.here[c]) for a,b in zip(l,r) for c in C))

def sel(row,w):return tuple(a.pick[p] for a,p in zip(row,w))
def view(side):return tuple(x for a in side for x in a.pick.values())
def read(s,side):
    result=[]
    for a in side:
        p,=s.sel(a.pick)
        result.append(p)
    return bytes(result)

def firm(f,side):
    for a in side:f.sub(a.may,a.pick)

def ordinary(v,ass=1,ph=0):
    f=v.f
    for i in range(ph,f.n,f.h):
        for seq,inner in v.ins:
            for j in (i,f.opp(i)):f.sub(seq[2*i],inner[2*j],ass)

def ring(f):
    for i in f.dirs:
        v=f.at(i)
        for j,h in ((i+f.h,i+2*f.h),(i-f.h,i-2*f.h)):
            w=f.at(j%f.n)
            a,b=(v.out[h%f.n,t] for t in pm)
            seen=f.dis(*(a.B[p] for p in P),*(b.B[p] for p in P))
            f.imp(seen,v.m[4],w.m[3])
            f.apart(a.H,b.H)
            f.apart(w.M,v.M,-w.m[3])
            f.least([f.conj(w.M[c],-v.M[c]) for c in C],2,-seen)
        f.add(v.hard)
        f.add(v.m[2])

def extras(v):
    f=v.f;n=f.n
    (_,I),(_,J)=v.ins
    for p in Pair:
        rem=bits[ALL^p]
        for S in combinations(rem,2):
            f.add(-v.E[p],*(-v.R[c+d] for c in S for d in rem if d not in S))
        for c in rem:
            for a in bits[p]:
                f.add(-v.E[p],-v.G[a+c],v.tame[c],*(-v.R[c+d] for d in rem if d!=c))

    v.res=f.vec(Pair)
    f.sub(v.res,v.R)
    for i,t in product(range(n//2),pm):
        U=union(f,v.out[i,t].here,v.out[f.opp(i),t].here)
        for p in Pair:
            f.add(v.res[p],*(-x for x in on(U,ALL^p)))
    for p in Pair:
        a,b=bits[p]
        S=[];B=[]
        for i in range(1,2*n,2):
            j=(i+n)%(2*n)
            s=f.new(True);S.append(s)
            f.imp(s,-J[j][a],-J[i][b])
            f.add(-s,-v.thru[a],-I[i][b])
            f.add(-s,-v.thru[b],-I[j][a])
            t=f.new(True);B.append(t)
            f.imp(t,v.Y[i][a],v.Y[j][b])
            f.add(-t,-v.tame[a],v.H[j][b])
            f.add(-t,-v.tame[b],v.H[i][a])
            for c in bits[ALL^p]:
                f.add(-t,-v.res[p],-J[i][c],-J[j][c])
        f.add(-v.G[p],*S)
        f.add(-v.R[p],*B)

def wheel(h=1, jumps=True, rim=True):
    f=Fan(h)
    if rim:
        f.build()
        ring(f)
    else:
        f.build([], [()])
    f.x=v=f.at()
    f.add(v.m[6])
    v.used=project(v)
    extras(v)
    f.jumps=[(row(v,-1,i), row(v,1,i)) for i in range(h)]
    if jumps:
        for l,r in f.jumps:diff(f,l,r)
    f.ordinary=f.new()
    ordinary(v,f.ordinary)
    if rim:
        # At ordinary jumps every neighbor's R misses E(x)
        for i in range(0,f.n,h): f.apart(v.E,f.at(i).R,f.ordinary)
    return f

def clone(f):
    g=copy(f)
    for k in ("var","goals","cnf","memo"):setattr(g,k,copy(getattr(f,k)))
    return g

@contextmanager
def library(f, side, **kw):
    # One solver for each word requested; add variables or definitions on
    # the solver's formula (not on f).
    with ExitStack() as stack:
        @cache
        def get(w):
            g=clone(f)
            for x in sel(side,w):g.add(x)
            return stack.enter_context(g.solver(**kw))
        yield get

def target(f,side,U): # sampled word belongs to U
    return f.dis(*sorted(f.conj(*sel(side,q)) for q in sorted(U)))

def support(f,side,U,strong=True):
    # query assumptions if cluster bounded by U
    cols={(i,p):[] for i in range(6) for p in P}
    for q in sorted(U):
        t=f.conj(*(a.may[p] for a,p in zip(side,q))) if strong else 1
        for i,p in enumerate(q):
            cols[i,p].append(t)
    for (i,p),xs in cols.items():
        b=-side[i].may[p]
        if not xs:yield b
        elif strong:yield f.dis(b,*sorted(xs))

# Symmetries and catalog
def rotate(p,j=1):
    j%=6
    return p[j:]+p[:j]
def orbit(p):return [rotate(p,j) for j in range(6)]
@cache
def rep(p):return min(orbit(p))
def flip(p):return rep(p[::-1])
def expand(U):return frozenset(q for p in U for q in orbit(p))

def lut(cols): # lookup permutation on palettes (pad for bytes.translate)
    return bytes(sum(t for c,t in zip(C,cols) if c&p) for p in range(64))+bytes(192)
PERMS=list(map(lut,permutations(C)))
@cache
def inverse(t):return lut([t.index(c) for c in C])

def candidates(path=b''):
    i=len(path)
    for p in P:
        if (i and p&path[-1]) or (i==5 and p&path[0]):continue
        if i>=3 and (p|path[i-3]).bit_count()>4:continue
        if any((p!=q and p&q in (p,q)) or p|q==ALL for q in path):continue
        new=path+bytes([p])
        if i==5:yield new
        else:yield from candidates(new)

@dataclass
class Chart:
    model:bytes
    t:bytes
    shift:int
    def there(c,q):return rotate(q.translate(c.t),c.shift)
    def here(c,w):return rotate(w,-c.shift).translate(inverse(c.t))

@cache
def charts():
    d={}
    for p in candidates():
        if p not in d:
            for t,j in product(PERMS,range(6)):
                c=Chart(p,t,j)
                d.setdefault(c.here(p),c)
    return d

def catalog():
    # firm-left exits at chart representatives
    D={}
    f=wheel()
    l,r=f.jumps[0]
    firm(f,l)
    for w in sorted({c.model for c in charts().values()}):
        g=clone(f)
        for x in sel(l,w):g.add(x)
        D[w]=Q=[]
        with g.solver(full=0,view=view(r)) as s:
            while s.ask() is not False:
                q=read(s,r)
                Q.append(q)
                g.add(*(-x for x in sel(r,q)))
        assert rotate(w) not in Q
    return D

class Book:
    def __init__(self,D):
        self.chart=charts()
        @cache
        def targets(p):
            c=self.chart[p]
            return [c.here(q) for q in D[c.model]]
        self.targets=targets
        self.dest=cache(lambda p:frozenset(map(rep,targets(p))))
    def rank(self,p):return len(self.targets(p)),p

@cache
def residue(p):
    return frozenset(x for i in range(3)
                     if (x:=ALL^(p[i]|p[i+3])) in Pair)


# Contexts
def preserves(t,S):return all(t[p] in S for p in S)
@cache
def group(g):return [t for t in PERMS if preserves(t,g)]

@dataclass(frozen=True)
class Context:
    g:frozenset
    yes:frozenset=frozenset()
    no:frozenset=frozenset()
    def ok(k,U):
        return (bool(U) and k.g <= set().union(*U)
                and k.yes <= set().union(*map(residue,U)))
    def perms(k):
        return [t for t in group(k.g) if preserves(t,k.yes) and preserves(t,k.no)]
    def moves(k):
        # (sense, word transformation)
        for t,j,d in product(k.perms(),range(6),pm):
            yield d, lambda p,t=t,j=j,d=d: rotate(p[::d].translate(t),j)
    def query(k,f,U,t=PERMS[0]):
        # under context and word bound U up to rotation; color-permute by t
        g={t[p] for p in k.g}
        pal=set().union(*U)
        v=f.x
        return [
            *(v.G[p] if p in g else -v.G[p] for p in Pair),
            *(v.res[t[p]] for p in sorted(k.yes)),
            *(-v.res[t[p]] for p in sorted(k.no)),
            *(-v.used[t[p]] for p in Trip if p not in pal)
        ]


def graphs():
    seen=set()
    for n in range(10):
        for a in combinations(Pair,n):
            g=frozenset(a)
            if g in seen or any(sum(c&p>0 for p in a)>3 for c in C):continue
            yield g
            seen.update(frozenset(t[p] for p in a) for t in PERMS)

# Unary pruning

def prune(book,k,U,test,both=False):
    # one pass; test(k,U,p) must pass for p occurring
    T=k.perms()
    done=set()
    for p in sorted(U,key=book.rank):
        if p not in U or p in done:continue
        plus={rep(p.translate(t)) for t in T}
        same=plus | set(map(flip,plus))
        if book.dest(p).isdisjoint(U) or not test(k,U,p):
            U=U-same
            if not k.ok(U): break
        else: done.update(same if both else plus)
    return U if k.ok(U) else frozenset()


def split_cases(book):
    f=wheel(jumps=False,rim=False)
    l,r=f.jumps[0]
    for a,b in zip(l,r):
        f.most(a.B.values(),1)
        f.sub(b.B,a.B)
    f.add(f.ordinary)
    pool=sorted({rep(p) for p in book.chart})
    leaves=[]
    with library(f,l,view=[1]) as get:
        def regular(k,U,p):
            c=book.chart[p]
            return get(c.model).ask(*k.query(f,U,c.t)) is not False
        def split(k,U):
            if not k.ok(U):return
            U=prune(book,k,U,regular,both=True)
            if not U:return
            freq=Counter(p for w in U for p in residue(w) if p not in k.yes)
            k=replace(k,no=frozenset(Pair)-set(freq)-k.yes)
            if not freq or early(k):
                leaves.append((k,U))
                return
            p=max(freq,key=lambda p:(p in k.g,freq[p],p))
            orb={t[p] for t in k.perms()}
            split(replace(k,yes=k.yes|{p}), U)
            split(replace(k,no=k.no|orb),
                  frozenset(w for w in U if orb.isdisjoint(residue(w))))

        for g in graphs():
            a=g|{p for p in Trip if all(p&q!=q for q in g)}
            split(Context(g),frozenset(w for w in pool if a.issuperset(w)))
    return leaves

def early(k):
    # alternating cycle heuristic
    S=set(C)
    while S:
        for a in (k.g,k.yes):
            T={c for p in a if S.issuperset(bits[p]) for c in bits[p]}
            if S!=T:
                S=T
                break
        else:return True
    return False


def endpoints(book,cases,twin=False,high=10):
    f=wheel(1+int(twin))
    pivot,right=f.jumps[-1]
    firm(f,pivot)
    if twin:
        left,end=f.jumps[0]
        firm(f,end)
        for a,b in zip(pivot,end): f.sub(a.pick,b.pick)

    result=[]
    with library(f,pivot,full=-1,high=high,view=[1]) as get:
        def test(k,U,p):
            c=book.chart[p]
            s=get(c.model)
            assumptions=k.query(f,U,c.t)
            def other(side,Q):
                Q=[c.there(q) for q in Q if rep(q) in U]
                assumptions.append(target(s.f,side,Q))
                assumptions.extend(support(s.f,side,Q+[c.model]))
            other(right,book.targets(p))
            if twin:
                other(left,(q[::-1] for q in book.targets(p[::-1])))
            return s.ask(*assumptions) is not False

        for k,U in cases:
            if (U:=prune(book,k,U,test,both=twin)):
                result.append((k,U))
    return result


# Cluster blocks and jumps

def flood(seed, exits, limit=None, success=None):
    queue=[seed]
    prefix=set()
    if success and success(queue):return
    for p in queue:
        prefix.add(p)
        for q in exits(p,prefix,set(queue)):
            assert q not in queue
            queue.append(q)
            if success and success(queue):return
            if limit and len(queue)>limit:return
    return set(queue)

class Bounds:
    def __init__(b,k,U):
        b.k=k
        # Symmetrize the word bound
        Y=expand(U)
        X=set(Y)
        # color permutations and reversal; already rotation invariant
        for t,d in product(k.perms(),pm):
            X.intersection_update(p[::d].translate(t) for p in Y)
        b.E={p:set(X) for p in X}  # jump bound (successors incl self)
        b.B=dict.fromkeys(X,frozenset(X)) # cluster block

    def cut(b,S):
        for A in {b.B[p] for p in S}:
            if not A<=S:
                for Z in A&S,A-S:b.B.update(dict.fromkeys(Z,Z))

    def trim(b):
        E=b.E
        reaches={p:X.copy() for p,X in E.items()}
        for q in E:
            for X in reaches.values():
                if q in X:X.update(reaches[q])
        todo=set(E)
        while todo:
            p=next(iter(todo))
            A={q for q in reaches[p] if p in reaches[q]}
            todo.difference_update(A)
            b.cut(A)
            if b.k.ok([q for q in A if A.issuperset(orbit(q))]):
                for q in A:E[q].intersection_update(A)
            else:
                for q in A:
                    del E[q]
                    del b.B[q]

    def order(b,book):
        return sorted(set(map(rep,b.E)),key=book.rank)

    def exits(b,get,book,p,L,R,skip,ordinary=False):
        # Ask for exits p -> q, left cluster in L, right cluster in R;
        # interested only in q outside skip.
        if R<=skip:return
        c=book.chart[p]
        s=get(c.model)
        f=s.f
        l,r=f.jumps[0]
        a=b.k.query(f,b.E,c.t)
        a.extend(support(f,l,map(c.there,L)))
        a.extend(support(f,r,map(c.there,R)))
        a.append(target(f,r,map(c.there,R-skip)))
        if ordinary:a.append(f.ordinary)
        while s.ask(*a) is not False:
            w=read(s,r)
            q=c.here(w)
            assert q in R and q not in skip
            yield q
            a.append(-f.conj(*sel(r,w)))

    def blocks(b,get,book,limit=None):
        def step(p,prefix,seen):
            return b.exits(get,book,p,prefix,b.B[p]&b.E[p],seen,ordinary=True)
        done=set()
        moves=list(b.k.moves())
        for p in b.order(book):
            if p in done or len(b.B[p])==1:continue
            S=flood(p,step,limit)
            for d,F in moves:
                if S:
                    A=set(map(F,S))
                    b.cut(A)
                    done.update(A)
                elif d>0:
                    done.add(F(p))


    def scan(b,get,book,internal=False,maxblock=None):
        moves=list(b.k.moves())
        done=set()
        E=b.E
        for p in sorted(b.order(book),key=lambda p:len(b.B[p])):
            if p in done or (maxblock and len(b.B[p])>maxblock):continue
            # query only inter-block or only internal jumps
            R=(E[p]&b.B[p]) if internal else (E[p]-b.B[p])
            skip={p}
            Q=R-skip
            L={q for q in b.B[p] if E[q]&Q}
            bad=Q-set(b.exits(get,book,p,L,R,skip))
            for d,F in moves:
                u=F(p)
                if d>0:
                    E[u].difference_update(map(F,bad))
                    done.add(u)
                else:
                    for q in bad:E[F(q)].discard(u)
        b.trim()

@contextmanager
def charts_solver(high=10):
    f=wheel()
    l,r=f.jumps[0]
    with library(f,l,full=-1,high=high,view=view(r)) as get: yield get

def pair_stage(b,get,book):
    b.blocks(get,book,6)
    b.blocks(get,book)
    b.scan(get,book)
    if b.E:
        b.scan(get,book,True,20)
        b.scan(get,book)


# Anchor test: forward from a jump to its rotate

def anchor(s,b,u,v):
    f=s.f
    goal=rotate(u)
    B,E=b.B,b.E

    def edge(i,p,q,prefix):
        l,r=f.jumps[i]
        L={w for w in prefix & B[p] if q in E[w]}
        R=B[q]&E[p]
        return (*sel(l,p),*sel(r,q),
                *support(f,l,L,False),*support(f,r,R,False))

    def path(seed,a,i):
        def step(p,prefix,seen):
            for q in sorted(E[p]-seen):
                h=a+edge(i,p,q,prefix)
                if s.ask(*h) is not False:
                    if i+1==f.h or path(q,h,i+1):
                        yield q
        def success(words):
            return goal in words and (i>1 or b.k.ok(words))
        return flood(seed,step,success=success) is None

    return path(v,(*b.k.query(f,E), *edge(0,u,v,B[u])),1)

def anchor_pass(s,b,only_cross=False):
    sy=list(b.k.moves())
    while b.E:
        todo={(p,q) for p in b.E for q in b.E[p] if p!=q}
        changed=False
        for p,q in sorted(todo,key=lambda e:(e[1] in b.B[e[0]],e)):
            if only_cross and q in b.B[p]:break
            if (p,q) in todo:
                orbit={(F(p),F(q))[::d] for d,F in sy}
                todo.difference_update(orbit)
                if not anchor(s,b,p,q):
                    for u,v in orbit:b.E[u].discard(v)
                    changed=True
        if not changed:return
        b.trim()


def anchors(bounds,h,budget,high,cross=False):
    f=wheel(h,jumps=False)
    with f.solver(full=-1,high=high,budget=budget,view=[1]) as s:
        for b in bounds: anchor_pass(s,b,cross)
    return [b for b in bounds if b.E]

def worker(args):
    D,cases=args
    book=Book(D)
    result=[]
    with charts_solver(0) as get:
        for k,U in cases:
            b=Bounds(k,U)
            pair_stage(b,get,book)
            if b.E:result.append(b)
    return result

def verify():
    from concurrent.futures import ProcessPoolExecutor

    def count(data):
        print(len(data),flush=True)
        return data

    D=count(catalog())
    book=Book(D)
    cases=count(split_cases(book))
    cases=count(endpoints(book,cases))
    cases=count(endpoints(book,cases,True))
    with ProcessPoolExecutor(4) as pool:
        shards=((D,cases[j::8]) for j in range(8))
        todo=count([b for part in pool.map(worker,shards) for b in part])
    todo=count(anchors(todo,2,12,10,cross=True))
    todo=count(anchors(todo,2,-1,0))
    todo=count(anchors(todo,3,12,10))
    assert not todo

if __name__=="__main__":verify()
