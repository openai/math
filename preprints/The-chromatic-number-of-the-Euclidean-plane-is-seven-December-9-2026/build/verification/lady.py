
from polish import *

def mesh(h,stars=((),(0,)),moving=False):
    f=(idle if moving else regal)(h,stars)
    return f
def contradict(f):
    with f.solver(view=[1]) as s:
        assert s.ask() is False

def K(v,p):
    f=v.f
    return f.conj(*on(v.M,p),-v.C,f.dis(*(v.G[q] for q in Pair if not p&q)))

# slot mask of AB readings on x
X,Y=(S,3,12),(S,48,12)
def mask(f,i,t,*ms):
    b=[f.at().out[(i+j*f.h)%f.n,t].A[1] for j in range(6)]
    return f.dis(*(f.conj(*(x if 1<<j&m else -x for j,x in enumerate(b)))
                    for m in ms))
def head(f,m):
    return f.conj(*code(f.at(),X),*code(f.at(0),Y),mask(f,0,-1,m),mask(f,0,1,m))

def split(h):
    f=mesh(h)
    f.bits=lambda i,t: (f.at().out[i,t].A[32],
                         f.at(0).out[f.opp(i),t].A[2])
    f.imp(1,head(f,36),*f.bits(0,-1))
    return f

def eq(f,r,s):
    return f.conj(*(-f.conj(z*x,-z*y) for x,y in zip(r,s) for z in pm))

def waves(f,b,a):
    f.imp(1,mask(f,b,-1,36),mask(f,b,1,0),
            mask(f,a,-1,0),mask(f,a,1,18),
            eq(f,f.bits(b,1),f.bits(a,-1)))

def kings():
    f=mesh(2,moving=True)
    f.imp(1,*code(f.at(),X),K(f.at(0),12),
            -head(f,36),-head(f,18))
    contradict(f)

    f=split(2)
    sink=(1,2,8,9,10,16,17)
    ok=eq(f,f.bits(1,-1),f.bits(1,1))
    def bad(src,dst):
        return f.conj(mask(f,1,-1,*src),-mask(f,1,1,*dst))
    f.add(bad([36],[36,0]),bad([0],[0,18,*sink]),
         bad([18],[18]),bad(sink,sink),
         f.conj(mask(f,1,-1,0),mask(f,1,1,0),-ok))
    contradict(f)

    def clash(f,b,a,j):
        return f.conj(-f.bits(0,1)[j],f.bits(b,-1)[j],
                      -f.bits((a-f.h)%f.n,1)[j])
    f=split(3)
    waves(f,1,2)
    for j in (0,1):f.add(-clash(f,1,2,j))
    contradict(f)
    f=split(5)
    waves(f,2,3)
    f.imp(1,clash(f,2,3,0),mask(f,1,-1,36),mask(f,1,1,36),
          mask(f,4,-1,18),mask(f,4,1,18))
    for i in (1,29):f.imp(1,-f.bits(i,-1)[0],f.bits(i,1)[0])
    contradict(f)

def live(v,c):
    return v.f.conj(*on(v.M,c),*(-v.G[p] for p in Pair if p&c==p))
def helm(f):
    for v in f.V.values():
        for w in v.nb.values():
            if w.key<v.key:
                for p in Pair:f.add(-K(v,p),-K(w,p))
def mark(d):
    h=2 if d%2 else 1
    j=d*h//2
    stars=[(),(0,),(0,j),(j,)]
    f=mesh(h,stars)
    helm(f)
    x,t,y,u=[f.at(*p) for p in stars]
    f.imp(1,live(t,21),live(u,42))
    f.add(-t.m[5]);f.add(-u.m[5])
    f.add(-x.C,-End(x,0).active)
    contradict(f)

if __name__=='__main__':
    kings()
    for d in range(1,6): mark(d)

