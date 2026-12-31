from parts import *

def sq(d):
    h=2 if d%2 else 1
    j=d*h//2; k=(j+3*h)%(6*h)
    pts=((),(0,),(j,),(0,j))
    extra=dict.fromkeys(pts)
    for p,q in zip(pts,[(0,j),(3*h,j),(0,k),(3*h,k)]):
        for a in q:
            for delta in ([h,-h] if d%2 else range(6)):
                extra[p+((a+delta)%(6*h),)]=None
    f=regal(h,(),extra)
    f.xy=End(f.at(),0),End(f.at(j),0)
    f.ab=End(f.at(),j),End(f.at(0),j)
    return f

def quiet(f):
    e,a=f.xy[0],f.ab[0]
    x=e.v
    f.add(-e.active)
    f.add(-a.active)
    f.add(*(f.conj(*code(x,s)) for s in base))
    with f.solver(freq=-1) as s:
        while s.ask() is not False:
            p,q=e.get(s),a.get(s)
            for h in stab[p[0][0][0]]:
                if h[1]!=1:continue
                f.add(*(-l for l in e.lits(turn(h,p))+a.lits(turn(h,q))))
            yield [(p,q),(),(),()]

def active(f,id):
    p=spines[id]
    axis,z=f.xy
    A,B=f.ab
    f.imp(1,*axis.lits(p))
    f.add(-A.active,-z.active,B.active)
    f.add(-B.active,-z.active,A.active)
    ids=[]
    for x,y,key in [(A,B,p),(B,A,spin(p))]:
        table=pipes(key[0][0])
        enc={r:f.conj(*x.lits(r)) for r in table}
        ids.append(enc)
        f.add(*enc.values())
        # if neighboring leg axis less, must length3
        for q,last in table.items():
            if 0<=last<id:f.imp(enc[q],y.active,-z.active)

    with f.solver(freq=-1,full=-1,high=650,view=tune(f)) as s:
        while s.ask() is not False:
            ab=tuple(e.get(s) for e in f.ab)
            ll=[d[x] for d,x in zip(ids,ab)]
            end=[]
            for x,e in zip(ab,(z,z.rev)):
                if x[-1]:
                    q=e.get(s)
                    ll.extend(e.lits(q))
                    end.append(q)
                else:
                    end.append(())
            f.add(*(-l for l in ll))
            a,b=ab
            c,r=end
            yield [(p,a),(spin(p),b),
                   (c,spin(a)) if c else (), (r,spin(b)) if r else ()]

def tune(f):
    A,B=f.ab; z=f.xy[1]
    view={}
    def high(cond,pri,ll):
        for t in ll:
            view[abs(t)]=1
            u=f.conj(cond,t) if cond!=1 else t
            f.var[2*abs(u)-1]=pri
    def want(cond,pri,e):
        v=e.v
        high(cond,pri,[*e.l.values(),*e.r.values(),*e.pay.values(),*e.hot,e.active])
        high(f.conj(cond,-e.active),pri,e.calm.values())
        high(f.conj(cond,e.active),pri,e.near.values())
        for g in (v.M,v.G,v.next):
            for l in g.values(): view[abs(l)]=1
        view[abs(v.C)]=1

    # disable default required
    for i,x in enumerate(f.var[1::2]):
        if x==0:f.var[2*i+1]=-1
    want(A.active,1,z)
    want(B.active,1,z.rev)
    for k,e in enumerate((A,B)):
        pri=3-k
        want(e.active,pri,e.rev)
        v=e.rev.v
        high(e.active,pri,v.next.values())
        high(e.active,pri,v.M.values())
        high(e.active,pri,[v.C])
        high(f.conj(e.active,-v.C),pri,[v.G[p] for p in Pair])
        want(1,pri,e)
    high(1,4,[A.active,B.active])
    return list(view)

@cache
def sid(p): return Q[typ(p)].get(norm(p))
def good(shape):
    for i,row in enumerate(shape):
        for j,p in enumerate(row):
            if sid(p)==None or p[0][0]!=row[1-j][0][0]:return False
            if p[-1]:
                other=shape[i^(1<<j)]
                if not other or spin(p)!=other[j]:return False
    return True

def task(key):
    i,d=key
    f=sq(d)
    candidates=quiet(f) if i<0 else active(f,i)
    return [(d,s) for s in candidates if good(s)]

def records(pool):
    census()
    keys=[(-1,d) for d in range(7)] + list(product(range(len(spines)),range(12)))
    return [r for out in pool.imap(task,keys) for r in out]
