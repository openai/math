from logic import Logic
from itertools import combinations, permutations, product

C=[1<<i for i in range(6)]
ALL=sum(C)
Pair=[sum(p) for p in combinations(C,2)]
Trip=[sum(p) for p in combinations(C,3)]
pm=(-1,1)
bits=[[c for c in C if c&p] for p in range(64)]
def on(X,p):return [X[c] for c in bits[p]]
def match(X,p):return tuple(X[c] if c&p else -X[c] for c in C)

def union(f,*xs,keys=C):return {c:f.dis(*(x[c] for x in xs)) for c in keys}

class Fan(Logic):
    def __init__(f,h,cap=6,moving=(),mono=False,no3=False):
        f.moving=set(moving)
        super().__init__(mono or bool(f.moving))
        f.h,f.n=h,6*h
        f.cap=cap
        assert h>=1 and cap in (4,5,6) and f.moving<=set(range(h))
        f.width=2 if no3 or cap<5 else 3
        f.multi=Pair+(Trip if f.width==3 else [])
        f.pal=C+f.multi
        f.origin=(0,)*(2*h)
        f.dirs=range(f.n)

    def opp(f,i): return (i+f.n//2)%f.n
    def turn(f,i,s):return i if s==1 else f.opp(i)
    def local_dir(f,i):return i%f.h in f.moving
    def mobile(f,key):return any(key[2*j] or key[2*j+1] for j in f.moving)
    def step(f,key,i):
        p,j=divmod(i,f.h)
        d=(1,0,-1,-1,0,1)
        k=list(key)
        k[2*j]+=d[p]; k[2*j+1]+=d[p-2] # d[-2]=0, d[-1]=1, d[0]=1
        return tuple(k)
    def key(f,*dirs):
        k=f.origin
        for i in dirs:k=f.step(k,i)
        return k
    def at(f,*dirs):return f.V[f.key(*dirs)]

    def build(f,stars=((),),plus=()):
        stars=list(stars)
        words=stars+list(plus)+[(*s,i) for s in stars for i in f.dirs]
        f.V={k:Vertex(f,k) for k in dict.fromkeys(f.key(*s) for s in words)}
        f.arrive={k:[] for k in f.V}
        for k,v in f.V.items():
            for (i,t),a in v.out.items():
                # shortcut gate: some palette avoiding p
                a.ok={}
                for p in f.multi:
                    # positive relaxation gate rather than exact
                    x=f.new(True)
                    f.add(-x,*(a.B[q] for q in f.pal if not p&q))
                    a.ok[p]=x
                f.arrive.setdefault(f.step(k,i),[]).append(a)
        for v in f.V.values():
            make_cells(v)
            semicircles(v)
            beams(v)
        for v in f.V.values():laws(v)
        for k in f.arrive:
            for i in range(f.n//2):
                l=f.step(k,i)
                if l in f.arrive:edge(f,k,l,i)

    def atoms(f,k):return f.V[k].atoms if k in f.V else f.arrive[k]

class Vertex:
    def __init__(v,f,key):
        v.f,v.key=f,key
        v.local=local=f.mobile(key)
        v.M=M=f.vec(C,local,0)
        f.add(*M.values())
        f.most(M.values(),f.cap)
        v.m=[1,1,*[f.ge(M.values(),n) for n in range(2,f.cap+1)],-1]
        for x,y in zip(v.m,v.m[1:]): f.add(x,-y)

        v.hard=f.new(local)
        def flags(keys=C):
            X=f.vec(keys,local)
            for p in keys:f.imp(X[p],*on(M,p))
            return X
        v.thru,v.solid,v.tame,v.contact=[flags() for _ in range(4)]
        f.sub(v.solid,v.thru)
        f.sub(M,v.contact,v.hard)

        v.E,v.R,v.O=[flags(Pair) for _ in range(3)]
        v.G=flags(f.multi)
        v.G.update(f.vec(C,local))
        f.apart(M,v.G)
        for p in f.multi:
            f.imp(v.G[p],v.hard,v.m[2+len(bits[p])])
        for p in Pair:f.imp(v.G[p],-v.E[p],v.O[p])

        f.add(-v.m[5],v.hard)
        f.add(v.hard,*(f.conj(M[c],-v.contact[c]) for c in C))
        v.big=flags()
        for c in C:
            ee=[p for p in Pair if p&c]
            f.add(-M[c],-v.m[2],*(v.E[p] for p in ee))
            f.least([v.E[p] for p in ee],2,v.big[c])
            for p in f.multi:
                if p&c:f.add(-v.G[p],v.big[c])
            for n in range(4,f.cap+1):
                f.most([v.G[p] for p in ee],n-3,-v.m[n+1])
        # no cut vertex live graph -> no big K2,2 / K2,3
        for n in range(5,f.cap+1):
            for xs in combinations(C,2):
                for ys in combinations([y for y in C if y not in xs],n-3):
                    f.add(v.m[n+1],*(-v.G[x+y] for x in xs for y in ys))

        if f.cap==6:
            for xs in combinations(C,2):
                for ys in combinations([y for y in C if y not in xs],3):
                    f.add(-v.m[6],*(-v.R[x+y] for x in xs for y in ys))
            for c in C:
                f.most([v.R[p] for p in Pair if p&c],3,v.m[6])
        if f.width==3:
            for p in Trip:f.add(-v.G[p],-v.G[ALL^p])
        for p in Pair:
            for q in f.multi:
                if not p&q:f.add(-v.G[q],v.R[p],*on(M,ALL^p^q))
            for c in bits[p]:f.add(-v.R[p],v.E[p],v.solid[c])

        r=f.vec(product(C,C),local)
        for c,d,e in product(C,repeat=3):
            if c!=d and d!=e:
                f.add(-v.O[c+d],-v.R[d+e],r[c,e])
                f.add(-r[c,d],-r[d,e],r[c,e])
        for c,d in permutations(C,2):
            f.add(-v.G[c+d],-v.thru[c],v.tame[d])
            f.add(-v.O[c+d],-v.solid[c],v.tame[d])
            f.add(-v.R[c+d],-v.tame[c],v.solid[d])
        for c in C:f.imp(r[c,c],v.solid[c],v.tame[c])

        v.out={(i,t):Arc(v,i,t) for i,t in product(f.dirs,pm)}

class Atom:
    # Y (used colors), H (through), E (interfaces).
    rail=False
    def sign(a,i):
        # nonaxial or unknown
        d=(a.k-2*i)%(2*a.f.n)
        if d in (0,a.f.n):return None
        return 1 if d<a.f.n else -1

class Arc(Atom):
    rail=True
    def __init__(a,v,i,t):
        # Outgoing at v
        f=v.f
        a.f,a.v,a.i,a.t=f,v,i,t
        a.k=2*f.turn(i,t)
        a.bank={} # s -> cell on that side at endpoint
        local=v.local or f.local_dir(i)
        a.B=B=f.vec(f.pal,local)
        f.sub(B,v.G)
        f.add(*B.values())
        a.Y={c:f.dis(*(B[p] for p in B if p&c)) for c in C}
        a.H={c:-f.dis(*(B[p] for p in B if not p&c)) for c in C}
        a.E={p:f.dis(*(B[q] for q in f.multi if q&p==p)) for p in Pair}
        a.A=A=f.vec(C,local)

        f.add(*A.values())
        f.most(A.values(),f.width)
        for p in B:f.add(B[p],*match(A,ALL^p))
        multi=f.ge(A.values(),2)
        f.sub(A,v.M,multi)
        f.apart(A,v.M,-multi)
        f.add(-multi,v.m[4])
        f.sub(a.H,A)
        f.sub(A,a.Y)
    def sign(a,i):
        return super().sign(i) or int(i==a.i)

def laws(v):
    f=v.f
    nbr={i:f.V[k] for i in f.dirs if (k:=f.step(v.key,i)) in f.V}
    cross(v,nbr)

    for p in f.multi: # transversal
        d=f.dis(*(v.G[q] for q in f.pal if not q&p))
        for w in (v,*nbr.values()):
            f.imp(w.G[p],d)
            if p in Pair:f.imp(w.E[p],d)

    for (i,w),(j,z) in combinations(nbr.items(),2):
        if f.opp(i)!=j:
            for c in C:
                f.add(-v.m[3],-v.M[c],-w.M[c],-z.M[c],v.big[c])
    for p in Pair:
        f.most([w.R[p] for w in nbr.values()],1,v.E[p])
    for i,w in nbr.items():
        back=[w.out[f.opp(i),t] for t in pm]
        for c in C:f.add(-v.M[c],-w.M[c],v.contact[c])
        for p in Pair:
            f.add(v.O[p],-w.R[p],*(-v.M[c] for c in bits[p]))
            f.add(-v.E[p],-w.R[p],*(a.E[p] for a in back))
            for a in back:f.add(-a.E[p],-v.O[p],w.R[p])
        if f.width==3:
            for a in back:
                for p in Trip:f.add(-a.B[p],-v.G[p])

    for (i,t),a in v.out.items():
        arc_law(a)
        f.apart(a.A,v.out[(i+f.h)%f.n,t].A)
        for w in nbr.values():
            if v.key<w.key:f.apart(a.A,w.out[i,t].A)

def cross(v,nbr):
    f=v.f
    for i,w in nbr.items():
        xs=[z for j,z in nbr.items() if j not in (i,f.opp(i))]
        if not xs:continue
        M=union(f,*(z.M for z in xs))
        E=union(f,*(z.E for z in xs),keys=Pair)
        for p in Pair:
            # Crossing lemma
            event=f.new(True)
            f.imp(event,v.G[p],f.dis(*(v.out[i,t].B[p] for t in pm)))
            for c in bits[ALL^p]:
                f.add(-w.E[p],-M[c],*on(v.M,ALL^p^c))
            for q in Pair:
                if not p&q:
                    f.add(-w.E[p],-E[q],event,*on(v.M,ALL^p^q))

class Patch(Atom):
    def __init__(a,v,k,beam=False):
        f=v.f
        a.f,a.k=f,k
        a.axial={}
        a.Y,a.H,a.E=f.vec(C,True),f.vec(C,True),f.vec(Pair,True)
        f.sub(a.H,a.Y)
        f.sub(a.Y,v.M)
        f.sub(a.H,v.thru)
        f.add(*a.Y.values())
        for p in Pair:f.imp(a.E[p],*on(a.Y,p))
        f.sub(a.E,v.E)

        multi=f.new(True)
        f.most(a.Y.values(),1,-multi)
        for c in C:
            f.add(-multi,-a.Y[c],*(a.E[p] for p in Pair if p&c))
            f.add(a.H[c],*on(a.Y,ALL^c))
            if beam:f.add(v.solid[c],*on(a.Y,ALL^c))
    def sign(a,i):
        if i in a.axial:return a.axial[i]
        return super().sign(i)

def make_cells(v):
    f=v.f
    atoms=[]
    v.tests=[] # beams or thin cells needed
    v.cells=[]
    arcs=f.arrive.get(v.key,())
    for k in range(2*f.n):
        row=sorted((a for a in arcs if a.k==k),key=lambda a:a.t)
        cells=[Patch(v,k) for _ in range(1+len(row))]
        for j,a in enumerate(row):
            # sign before rail (in angular sweep) = t, after = -t
            for h,b in enumerate(cells):b.axial[f.opp(a.i)]=a.t if h<=j else -a.t
            a.bank={a.t:cells[j], -a.t:cells[j+1]}
            banks=union(f,*(b.Y for b in a.bank.values()))
            f.sub(a.Y,banks); f.sub(a.Y,v.M)
            four=f.ge(banks.values(),4)
            for p in Pair:
                f.add(-v.G[p],four,a.ok[p],*(-x for x in on(a.Y,p)))
        v.cells.append(cells)
        if len(cells)==3:v.tests.append(cells[1])
        atoms+=cells+row
    v.atoms=atoms
    v.Y=[union(f,*(b.Y for b in cells)) for cells in v.cells]
    v.H=[union(f,*(a.H for a in atoms if a.k==k)) for k in range(2*f.n)]

    for seq,flag in [(v.Y,v.M),(v.H,v.thru)]:
        for b in seq:f.sub(b,flag)
        for c in C:f.add(-flag[c],*(b[c] for b in seq))
    for a in arcs:f.sub(a.E,v.E)
    for p in Pair:f.add(-v.E[p],*(a.E[p] for a in atoms))

def semicircles(v):
    f=v.f
    def halves(bs,present,tight,tang):
        def u(a,m):
            if m<=5:return union(f,*((bs*2)[a:a+m]))
            return union(f,u(a,m//2),u((a+m//2)%(2*f.n),m-m//2))
        inner=[u((k+1)%(2*f.n),f.n-1) for k in range(2*f.n)]
        for c in C:f.add(-tight[c],*(-b[c] for b in inner))
        if not tang:
            for b,cross in zip(bs,inner):
                for c in C:f.add(-b[c],-cross[c],v.solid[c])
        half={(i,t):union(f,inner[2*i],bs[2*f.turn(i,-t)])
              for i in f.dirs for t in pm}
        for (i,t),b in half.items():
            for c in C:
                f.add(-present[c],b[c],half[f.opp(i),t][c])
                if tang:f.add(-present[c],b[c],tight[c])
        return half,inner
    y,I=halves(v.Y,v.M,v.tame,True)
    h,J=halves(v.H,v.thru,v.contact,False)
    v.ins=((v.Y,I),(v.H,J))
    v.fuzzy={p:(y[p],h[p]) for p in y}

def beams(v):
    f=v.f
    for i,t in product(range(f.n//2),pm):
        j=f.opp(i)
        Z=[]
        for k in (2*i,2*j):
            z=Patch(v,(k+t)%(2*f.n),True)
            v.tests.append(z); Z.append(z.Y)
            for b in (v.cells[z.k][0],v.cells[k][0 if t<0 else -1]):
                f.sub(z.Y,b.Y); f.sub(z.H,b.H); f.sub(z.E,b.E)
            f.apart(z.E,v.O)
        for c in C:f.add(-Z[0][c],-Z[1][c],-v.tame[c])
        U=union(f,*Z)
        left={c:f.conj(v.M[c],-v.out[i,t].A[c],-v.out[j,t].A[c]) for c in C}
        f.sub(U,left)
        for k in (i,j):f.apart(U,v.out[k,t].A)
        for b in (U,left):f.least(b.values(),2,v.hard)
        for p in Pair:
            f.add(v.R[p],*match(U,ALL^p))
            f.add(-v.hard,v.R[p],*on(left,ALL^p))

def arc_law(a):
    # stroke and through constraints on each side of arc
    f=a.f
    opts=[]
    for s in pm:
        i=f.turn(a.i,-s) # -s at v, fuzzy
        Y,H=a.v.fuzzy[i,a.t]
        free={c:-H[c] for c in C}
        if a.bank:
            free={c:f.conj(free[c],a.bank[s].Y[c]) for c in C}
        for p in a.B:
            f.add(-a.B[p],*on(free,p))
            if p in f.multi:
                for c in bits[p]:
                    f.add(-a.B[p],-Y[c],*on(free,p^c))
        opts.append(free)
    f.sub(a.Y,union(f,*opts))

def bond(f,a,b):
    for l,r in ((a,b),(b,a)):
        for p in f.multi: f.add(-l.B[p],r.ok[p])

def twist(f,A,B):
    if A and B:
        for s,t in ((A,B),(B,A)):
            f.apart(union(f,*(a.H for a in s)), union(f,*(b.Y for b in t)))
        for a in A:
            if a.rail:
                for b in B:
                    if b.rail:bond(f,a,b)

def edge(f,k,l,i):
    j=f.opp(i)
    for s in pm:
        twist(f,[a for a in f.atoms(k) if a.sign(i)==s],
                [b for b in f.atoms(l) if b.sign(j)==-s])

    for k,l,i,j in ((k,l,i,j),(l,k,j,i)):
        if k not in f.V:continue
        v=f.V[k]
        for t in pm:
            # v's ray twists back against v-axial atoms
            twist(f,[a for a in v.atoms if
                        (a.k==2*i and a.sign(i)==t or a.k==2*j and a.sign(i)==-t)],
                    [v.out[i,t]])

        if l not in f.V:continue
        w=f.V[l]
        side_hints(v,i,j,w)

def side_hints(v,i,j,w):
    f=v.f
    lists={}
    for s in pm:
        A=[a for a in v.atoms if a.sign(i)==s]
        L=union(f,*(a.Y for a in A))
        H=union(f,*(a.H for a in A))
        lists[s]=(L,H)
        for c in C:f.add(-v.M[c],L[c],v.tame[c])
        # oriented probe
        ce=f.vec(Pair,True)
        for a in A:f.sub(a.E,ce)
        f.apart(ce,w.R)
        for z in w.tests:
            if z.sign(j)==-s:
                for p in Pair:f.add(-ce[p],*on(z.Y,ALL^p))
    for idx,bound in enumerate((v.M,v.solid)):
        for c in C:f.add(-bound[c],*(lists[s][idx][c] for s in pm))

def name(p):return ''.join(c for c,b in zip("ABCDEF",C) if p&b) or "-"
def row(v,t,phase=0):return tuple(v.out[i,t] for i in range(phase,v.f.n,v.f.h))
def fix(r,p):return tuple(l for a,m in zip(r,p) for l in match(a.A,m))
def word(s,r):return tuple(sum(s.sel(a.A)) for a in r)
def show(s,v,detail=0,phase=0):
    def lab(X):return name(sum(s.sel(X)))
    def labels(X):return '.'.join(map(name,s.sel(X)))
    print("M",lab(v.M),"G",labels(v.G),"E",labels(v.E))
    print("through",lab(v.thru),"solid",lab(v.solid),"tame",lab(v.tame),"R",labels(v.R))
    for t in pm:
        r=row(v,t,phase)
        print(t,*map(name,word(s,r)))
        if detail:print(*(labels(a.B) for a in r))

