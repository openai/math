from logic import Logic
from itertools import combinations,permutations

C='ABCDEF'

class Knot:
    def __init__(x,f,i):
        x.i=i
        x.p,x.r,x.j=x.parts=[f.vec(C) for _ in range(3)]
        x.m={c:-x.j[c] for c in C}
        for c in C:f.one(*(part[c] for part in x.parts))
        for part in x.parts:f.least(part.values(),2)
        x.double=f.new()
        x.nb=[]
        x.gray=f.new()

class Cell:
    def __init__(z,f):
        z.near=f.vec(C)
        z.lt,z.eq,z.gt=(f.new() for _ in range(3))
        f.one(z.lt,z.eq,z.gt)
        z.n,z.w,z.s=(f.new() for _ in range(3)) # n narrow edge, w wide, s their sign
        z.shaft={}
        z.back={}
        z.plus=f.new()
        z.same=f.new()

class Ribbon(Logic):
    def ban(f,*xs):f.add(*(-x for x in xs))
    def one(f,*xs):f.add(*xs);f.most(xs,1)
    def diff(f,x,y):return f.dis(f.conj(x,-y),f.conj(-x,y))
    def meet(f,p,q):return f.dis(*(f.conj(p[c],q[c]) for c in C))

    def __init__(f,N,cycle=False,cut=0):
        super().__init__()
        f.path=V=[Knot(f,i) for i in range(N)]

        def runs(k):
            if cycle:
                for i in range(N):yield (V*2)[i:i+k]
            else:
                for path in V[:cut],V[cut:]:
                    for i in range(len(path)-k+1):yield path[i:i+k]
        f.runs=runs
        for x,y in runs(2):
            x.nb.append(y);y.nb.append(x)

        i=(cut or N)//2
        x,y=V[i:i+2]
        f.imp(1,x.p['A'],x.p['B'],x.r['C'],x.r['D'],
                y.p['A'],y.p['C'],y.j['F'])

        pairs=list(combinations(V,2))
        f.cells=Z={}
        for a,b in pairs:
            Z[a,b]=Z[b,a]=z=Cell(f)
            even=f.new() # unanimous case

            for x,y in ((a,b),(b,a)):
                for p,q,r,g in [(x.p,y.p,y.r,z.n),(x.r,y.r,y.p,z.w)]:
                    f.imp(g,f.meet(p,q),f.meet(p,r))
                    for c in C:
                        d=f.diff(z.s,z.near[c])
                        f.ban(g,p[c],q[c],d)
                        f.ban(g,p[c],r[c],-d)
                f.imp(z.w,f.meet(x.p,y.j),-x.double)
                f.ban(z.n,x.double,-z.s)

                z.shaft[x]=h=f.new()
                f.sub(x.p,y.r,h)
                f.sub(y.p,x.j,h)
                f.imp(h,-x.double)

                z.back[x]=h=f.new()
                f.imp(h,z.n,x.double)

                f.imp(z.same,z.lt,x.double)
                for p,q in zip(x.parts,y.parts):f.sub(p,q,z.same)

                for p in x.p,x.r:
                    f.add(-even,-z.eq,f.meet(p,y.j))

            if b in a.nb:f.imp(1,z.n,-z.back[a],-z.back[b])
            else:f.add(-z.n,z.back[a],z.back[b])

            f.one(z.n,z.w,z.shaft[a],z.shaft[b],even)
            f.add(even,z.eq)
            f.imp(z.lt,z.plus)
            f.imp(z.gt,-z.plus)
            f.imp(z.w,f.diff(z.plus,z.s))
            for c in C:f.ban(even,f.diff(z.plus,z.near[c]))

        for u,x,v in runs(3):
            hair=f.diff(Z[u,x].s,Z[x,v].s)
            for c in C:
                d=f.diff(u.p[c],v.p[c])
                e=f.diff(hair,d)
                f.ban(x.p[c],e)
                f.ban(x.r[c],-e)
            f.add(Z[u,v].lt)
            for y in V:
                if y in (u,x,v):continue
                l=f.new()
                for p in u,v:
                    for c in C:
                        f.ban(-Z[x,y].same,x.p[c],y.m[c],
                              f.diff(l,Z[p,y].near[c]))
        for u,x,y,v in runs(4):
            f.imp(Z[x,y].s,Z[u,v].lt)
            f.imp(-Z[x,y].s,Z[u,v].gt)

        for u,p,x,q,v in runs(5):
            f.add(-Z[u,v].gt)

            def mix(a,b):
                return f.conj(f.meet(a.r,b.p),f.meet(a.j,b.p))
            f.ban(f.diff(Z[p,x].s,Z[x,q].s),mix(u,q),mix(v,p))

        for x,y in pairs:
            cross=f.conj(*(f.meet(x.parts[i],y.parts[j])
                           for i,j in permutations(range(3),2)))
            f.imp(cross,Z[x,y].gt)
            for u in V:
                if u not in (x,y):
                    f.ban(cross,Z[x,u].lt,-Z[y,u].gt)
                    f.ban(cross,Z[y,u].lt,-Z[x,u].gt)

        def gt(a,b):return Z[a,b].gt if a!=b else -1

        for x,y in permutations(V,2):
            if x in y.nb:continue
            z=Z[x,y]

            dir=f.new()
            for u in x.nb:
                f.ban(z.w,dir,-Z[u,y].lt)
                f.ban(z.w,-dir,-Z[u,y].gt)

            if len(x.nb)==2:
                a,b=x.nb
                exit=f.dis(*(f.conj(x.j[c],x.j[d],a.m[c],b.m[d])
                              for c,d in permutations(C,2)))
                e=Z[x,a].s
                g=f.conj(z.w,exit,-f.diff(e,Z[x,b].s))
                f.imp(g,-dir,f.diff(e,z.s))
            def visible(a,b):
                if len(a.nb)<2:return -a.double
                return f.dis(-a.double,f.conj(*(-gt(p,b) for p in a.nb)))
            pin=f.conj(-f.meet(y.p,x.m),-z.gt,
                       f.meet(x.r,y.r),visible(x,y),visible(y,x))
            for u in x.nb:
                f.imp(z.same,Z[u,y].back[y])
                f.imp(z.back[x],gt(u,y))

                f.imp(z.shaft[x],gt(u,y))
                for v in y.nb:
                    f.imp(z.shaft[x],gt(u,v))
                    f.imp(pin,gt(u,v))

    def sign(f,i):
        return f.cells[f.path[i],f.path[(i+1)%len(f.path)]].s

    def good(f,x,y):
        z=f.cells[x,y]
        return f.conj(-z.n,*(-l for l in z.shaft.values()),
                      f.diff(z.plus,f.conj(x.gray,-y.gray)))

    def pattern(f):
        for x,y in f.runs(2):
            f.add(f.diff(x.gray,y.gray))
            x.flip=f.diff(x.gray,f.cells[x,y].s)
        for k in range(3,6):
            for path in f.runs(k):f.ban(path[0].flip,path[-2].flip)

def local(n=16):
    f=Ribbon(n)
    def motif(s):
        return f.conj(*((1 if c=='+' else -1)*f.sign(n//2-len(s)//2+i)
                        for i,c in enumerate(s)))
    patterns=['-++-','-++++','++++-','+++---']
    f.add(*(motif(t) for s in patterns
            for t in [s,s.translate(str.maketrans('+-','-+'))]))
    return f

def short(n):
    f=Ribbon(n,True)
    f.imp(1,f.sign(0),-f.sign(1))
    return f

def step(d,r=4):
    f=Ribbon(2*r+d+1)
    f.pattern()
    for x,y in combinations(f.path,2):
        if 5<=y.i-x.i<d:f.add(f.good(x,y))
    f.add(-f.good(f.path[r],f.path[r+d]))
    return f

def outer(r=6):
    n=2*r+1
    f=Ribbon(2*n,cut=n)
    f.pattern()
    for x,y in combinations(f.path,2):
        if (y.i-x.i<n if x.i<n<=y.i else y.i-x.i>=5):
            f.add(f.good(x,y))
    f.add(-f.good(f.path[r],f.path[r+n]))
    return f

def no(f):
    for i in range(1,len(f.var),2):f.var[i]=0
    with f.solver() as s:
        assert s.ask() is False

if __name__=='__main__':
    for n in range(5,21):
        if n!=6:no(short(n))
    no(local())
    for d in range(5,17):no(step(d))
    no(outer())

