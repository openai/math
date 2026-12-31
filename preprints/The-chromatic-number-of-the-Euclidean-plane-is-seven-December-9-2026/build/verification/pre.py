# Parity chapter
from fan import *

C5=C[:5]
F=32

def refute(f):
    with f.solver() as s:
        assert s.ask() is False

def four():
    f=Fan(1,5)
    f.build(plus=[(i,(i+1)%6) for i in range(6)])
    x=f.at()
    f.imp(1,*match(x.M,15),*(-x.G[p] for p in Pair))
    for k,(a,b) in enumerate(zip(row(x,-1),row(x,1))):
        f.add(a.H[(16,32)[k%2]])
        f.add(b.A[(32,16)[k%2]])
    refute(f)

def mesh(h=1,plus=(),moving=()):
    f=Fan(h,5,moving)
    f.build(plus=plus)
    for v in f.V.values():
        f.add(-v.m[4],*(v.G[p] for p in f.multi))
    x=f.at()
    f.imp(1,*match(x.M,31))

    for a,b,c,d,e in permutations(C5):
        f.add(*(-x.G[p] for p in (a+b,b+c,c+d,d+e,e+a)))
        f.add(*(-x.G[p] for p in (a+b,b+c,c+d,d+e)),
              *(-x.solid[c] for c in C5),x.E[e+a])
    return f

# X branch
D=8
path={3,6,12,24}
tri={3,6,5,24}

def nonf():
    return [p for p in Pair+Trip if p<32]

def check_words():
    for g in (path,tri):
        A=g | {p for p in Trip if p<32} | {F}
        def rec(w=()):
            if len(w)==6:
                if w[5]&w[0]:return
                assert w.count(F)>=2
                if w[0]==w[3]==F:
                    assert bool(w[1]&D)!=bool(w[2]&D)
                    assert all(bool(a&D)==bool(b&D)
                               for a,b in zip(w,w[3:]))
                return
            for p in A:
                if w and p&w[-1]:continue
                if len(w)>=3 and p!=F and w[-3]!=F and (p|w[-3]).bit_count()>3:continue
                rec((*w,p))
        rec()


def cross_ends(h):
    f=mesh(h,plus=[(10,6),(10,14)] if h==3 else [])
    x=f.at()
    f.add(*(f.conj(*(-x.G[p] for p in Pair if p not in g)) for g in (path,tri)))

    for j,t,start in ((0,-1,0),(h-1,1,2)):
        fail=[]
        for k,(a,b) in enumerate(zip(row(x,t,j),row(x,-t,j))):
            i=(k-start)%3
            for m,c in enumerate((F,D)):
                f.add(a.H[c] if i==m else -a.Y[c])
                if i==m:fail.append(-b.A[c])
        f.add(*fail)

    R=row(x,1)+row(x,-1,h-1)
    f.imp(R[3].A[F],R[0].A[F])
    if h==3:
        a=R[3].A
        u=x.out[10,-1]
        f.sub(a,u.H)
        f.sub(u.Y,a)
        b=x.out[10,1].A
        f.add(*(f.conj(t*a[c],-t*b[c]) for c in C for t in pm))

    f.rows=R
    return f

def X():
    refute(cross_ends(1))
    f=cross_ends(2)
    z=cross_ends(3)
    with f.solver() as s,z.solver() as q:
        n=0
        while s.ask() is not False:
            w=word(s,f.rows)
            assert w[3]!=w[9]
            assert q.ask(*fix(z.rows,w)) is False
            f.add(*(-l for l in fix(f.rows,w)))
            n+=1
    return n

# U branch
def lex(f,r):
    for c,d in zip(C5,C5[1:]):
        eq=1
        for a in r:
            f.add(-eq,a.A[c],-a.A[d])
            eq=f.conj(eq,f.dis(-a.A[c],a.A[d]))

def left(f,r,i,full,g=1):
    # F parity i; full bit implies all F on that parity
    for a in r[1-i::2]:
        f.add(-g,-a.Y[F])
    for a in r[i::2]:
        f.add(-g,-full,a.H[F])
    # storm constraints
    for a in r:
        s=row(f.at(a.i),a.t,a.i%f.h)
        for k in range(1-i,6,2):
            for p in f.pal:
                f.add(-g,-s[k].B[p],*(s[m].B[q] for m in (k-1,(k+1)%6)
                                      for q in f.pal if not q&(F|p)))

def mask(f,r):
    f.least([a.A[F] for a in r],2)
    for a,b in zip(r,r[3:]):
        f.add(-a.A[F],-b.A[F])

    # F grouping
    pp=[F]+[p for p in f.multi if p<32]
    cover=[{p:[] for p in pp} for a in r]
    for m in (0,1):
        K=set(range(m,6,2))
        for j in [*sorted(K),None]:
            cols=[]
            for i in range(6):
                y=f.vec([F] if i in K and i!=j else pp[1:],True)
                for p in y:
                    f.imp(y[p],r[i].B[p])
                    cover[i][p].append(y[p])
                cols.append(y)
            for i,y in enumerate(cols):
                for p in y:
                    for d in (-1,1,3):
                        z=cols[(i+d)%6]
                        f.add(-y[p],*(z[q] for q in z if
                           (((p|q)&31).bit_count()<=3 if d==3 else not p&q)))
    for i,d in enumerate(cover):
        for p,lst in d.items():f.add(-r[i].B[p],*lst)

def perfect(f,l,r,g,f3):
    x=f.at()
    def rec(neg,pos,guard):
        for a,b in zip(neg,pos):
            f.sub(a.B,b.B,guard)
            y=f.at(a.i)
            f.sub(y.M,y.Y[b.k],guard)
            f.apart(x.E,y.R,guard)
            for bins,half in x.ins:
                for k in (b.i,f.opp(b.i)):
                    f.sub(bins[2*b.i],half[2*k],guard)
    s,t=row(x,-1,1),row(x,1,1)
    rec(l,r,1)
    rec(s,t,g)
    left(f,s,1,f3,g)
    def equ(p,q):
        f.sub(p,q,g)
        f.sub(q,p,g)
    pairs=lambda v:{p:v.G[p] for p in Pair}
    for a,b,c,d in zip(l,r,s,t):

        equ(a.A,d.A)
        equ(b.A,c.A)
        equ(b.B,d.B)
        y,z=f.at(a.i),f.at(c.i)
        equ(y.M,z.M)
        equ(y.E,z.E)
        equ(pairs(y),pairs(z))

def goals(f,l,r):
    x=f.at()
    s,t=row(x,-1,1),row(x,1,1)
    # bridge
    for a,b,d,e in zip(r,l[1:]+l[:1],s,t):
        for c in C:
            f.goal(f.conj(a.A[c],-b.A[c]),f.conj(d.H[c],-e.A[c]))
            f.goal(f.conj(-a.A[c],b.A[c]),f.conj(-d.Y[c],e.A[c]))

    # zoom
    for shift,u in ((1,l),(0,r)):
        near=f.new(True)
        half=f.new(True)
        f.imp(half,near)
        change=[]; exit=[]

        for j,a in enumerate(u):
            p,q=s[j-shift],t[j-shift]
            if j%2==shift:
                change.extend(f.conj(a.A[c],-a.H[c]) for c in C)
                f.sub(a.A,p.H,half)
                exit.extend(f.conj(a.A[c],-q.A[c]) for c in C)
            f.sub(p.B,a.B,near)
            f.sub(q.B,a.B,near)
            y,z=f.at(a.i),f.at(p.i)
            f.sub(z.M,y.M,near)
            f.sub(z.E,y.E,near)
            for h in Pair:
                f.add(-near,-y.G[h],z.G[h],*(-v for v in on(z.M,h)))

        f.goal(f.dis(*change), half)
        f.add(-half,*exit)

def model(perf,extra):
    plus=[(6,8),(6,4)] if extra else []
    f=mesh(2 if perf or extra else 1,
           plus=plus,moving=(1,) if extra else ())
    x=f.at()
    for j,t in product(range(f.h),pm):
        mask(f,row(x,t,j))
    l,r=row(x,-1),row(x,1)
    f.keyrows=l+r

    full=l[0].A[F]
    f.add(l[2].A[F])
    f.add(l[4].A[F])
    f.imp(1,*(-a.A[F] for a in r[::2]))
    f3=f.conj(*(a.A[F] for a in r[1::2]))
    f.imp(full,f3)
    left(f,l,0,full)

    lex(f,l+r)

    if perf:
        g=1
        if extra:
            g=f.new(True)
            f.goal(1,g)
        perfect(f,l,r,g,f3)
    else:
        left(f,r,1,f3)
    if extra:
        goals(f,l,r)
    return f

def anchors(full):
    for w in product(nonf(),repeat=3 if full else 4):
        cols=[tuple(bool(x&p) for p in w) for x in C5]
        if cols!=sorted(cols,reverse=True):continue
        if full:
            a,b,c=w
            if a.bit_count()==max(p.bit_count() for p in w):
                yield F,a,F,b,F,c
        else:
            a,b,c,d=w
            if not (a&b or a&d) and (a|c).bit_count()<=3:
                yield a,b,F,c,F,d

def U(perf,full):
    from contextlib import ExitStack
    f=model(perf,False)
    a=f.keyrows
    q=None
    n=0
    with f.solver() as s, ExitStack() as st:
        for p in anchors(full):
            while s.ask(*fix(a[:6],p)) is not False:
                w=word(s,a)
                if q is None:
                    k=model(perf,True)
                    q=st.enter_context(k.solver())
                assert q.ask(*fix(k.keyrows,w)) is False
                f.add(*(-b for b in fix(a,w)))
                n+=1
    return n

def start(task):
    return X() if task is None else U(*task)

if __name__=='__main__':
    import multiprocessing
    four()
    check_words()
    with multiprocessing.Pool(4) as pool:
        print(pool.map(start,[None,(1,1),(1,0),(0,0),(0,1)]))
