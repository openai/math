# Monadic SAT builder and client
import itertools
from array import array
from contextlib import contextmanager
from subprocess import Popen, PIPE

def pack(it=()): return array("i", it)
if not __debug__: raise RuntimeError("run with assertions enabled!")
assert pack().itemsize==4

class Logic:
    def __init__(f, mono=False):
        f.var, f.goals, f.cnf = pack(),pack(),pack()
        f.mono=mono
        f.memo={}
        f.add(f.new())
        if mono:f.goal(1,1)

    def add(f,*clause):
        # expects nonzero signed variable IDs
        assert 0 not in clause
        f.cnf.extend(clause); f.cnf.append(0)
    def goal(f,h,w): f.goals.extend((h,w))

    def new(f,local=False,p=-1):
        f.var.extend((not(f.mono and local), p))
        return len(f.var)//2
    def local(f,x): return not f.var[2*abs(x)-2]
    def vec(f,keys,local=False,p=-1): return {k:f.new(local,p) for k in keys}

    def imp(f,x,*ys):
        for y in ys: f.add(-x,y)
    def conj(f,*xs):
        if len(xs)<2:return xs[0] if xs else 1
        t=f.memo.get(xs)
        if not t:
            t=f.new(any(map(f.local,xs)))
            f.imp(t,*xs)
            f.add(t,*(-x for x in xs))
            f.memo[xs]=t
        return t
    def dis(f,*xs): return -f.conj(*(-x for x in xs))
    def sub(f,X,Y,*if_):
        pre=tuple(-x for x in if_)
        for k,x in X.items(): f.add(*pre,-x,Y[k])
    def apart(f,X,Y,*if_):
        pre=tuple(-x for x in if_)
        for k,x in X.items(): f.add(*pre,-x,-Y[k])

    def least(f,xs,n,cond=1):
        xs=tuple(xs)
        for q in itertools.combinations(xs,max(0,len(xs)-n+1)):
            f.add(-cond,*q)
    def most(f,xs,n,cond=1):
        xs=tuple(xs)
        f.least((-x for x in xs),len(xs)-n,cond)
    def ge(f,xs,n):
        xs=tuple(xs)
        t=f.new(any(map(f.local,xs)))
        f.least(xs,n,t)
        f.most(xs,n-1,-t)
        return t

    @contextmanager
    def solver(f,**kwargs):
        with Popen(["./solver"],stdin=PIPE,stdout=PIPE) as p:
            yield Session(f,p,kwargs)
            p.stdin.write(pack([0]))
        assert p.returncode==0

class Session:
    def __init__(s,f,p,opts):
        s.f,s.w,s.r=f,p.stdin,p.stdout
        s.ptr=(0,0,0)
        s.opts=opts
    def ask(s,*a,**kwargs):return s._ask(a,**(s.opts | kwargs))
    def _ask(s,a,*,budget=-1,freq=0,full=1,high=300,few=4,view=()):
        f=s.f
        data=(f.var,f.goals,f.cnf)
        end=tuple(map(len,data))
        if s.ptr!=end:
            s.w.write(pack([1]))
            for x,i,d in zip(data,s.ptr,(2,2,1)):
                s.w.write(pack([(len(x)-i)//d]))
                s.w.write(memoryview(x)[i:])
            s.ptr=end
        opts=(budget,freq,full,high,few,*view)
        s.w.write(pack([2,len(a),*a,len(opts),*opts]))
        s.w.flush()
        cert,n=pack(s.r.read(8))
        b=s.r.read(n); assert len(b)==n

        if cert:
            s.core=tuple(-x for x in pack(b))
            assert set(s.core)<=set(a)
            return False
        if not b: return None
        width=len(view) or len(f.var)//2
        s.index={x:i for i,x in enumerate(view)}
        s.rows=[b[i:i+width] for i in range(0,len(b),width)]
        s.row=s.rows[-1]
        return True
    def val(s,x):
        k=abs(x)
        return s.row[s.index[k] if s.index else k-1]==(2 if x>0 else 0)
    def sel(s,X):return tuple(c for c,x in X.items() if s.val(x))

