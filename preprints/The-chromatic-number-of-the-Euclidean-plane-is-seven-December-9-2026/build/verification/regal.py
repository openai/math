from fan import *

def crown(v):
    f=v.f
    v.nb={i:f.V[k] for i in f.dirs if (k:=f.step(v.key,i)) in f.V}

    pairs=[v.G[p] for p in Pair]
    v.C=z=f.new(v.local)
    f.add(-v.m[4],*pairs)
    f.add(-v.m[5],z)
    f.most(pairs,1,-z)
    f.imp(z,v.m[4])
    f.sub(v.M,v.solid,z)
    f.sub(v.M,v.tame,z)
    v.next=a=f.vec(permutations(C,2),v.local)
    for (c,d),x in a.items():
        f.imp(x,z,v.E[c+d],-a[d,c])
    holes=[]
    for p in Pair:
        c,d=bits[p]
        f.add(-z,-v.E[p],a[c,d],a[d,c])
        e=f.conj(z,v.M[c],v.M[d],-v.E[p],-v.G[p])
        holes.append(e)
        f.imp(e,v.m[5])
    f.most(holes,1)

    v.seat={c:f.conj(z,v.M[c]) for c in C}
    for c in C:
        for xs in ([x for (i,j),x in a.items() if i==c],
                   [x for (i,j),x in a.items() if j==c]):
            f.add(-v.seat[c],*xs)
            f.most(xs,1)

    # signed projection of start/end of sector on slightly rotated radius
    v.ss=L={}
    v.es=H={}
    tan={}
    dirs=[(i,t) for i in f.dirs for t in pm]
    for i,t in dirs:
        loc=v.local or f.local_dir(i)
        for g in L,H:
            g[i,t]=b=f.vec(C,loc)
            f.sub(b,v.seat)
            f.add(-z,*b.values())
            f.sub(b,v.fuzzy[f.opp(i),t][1]) # through
            if i>=f.n//2:
                k=g[f.opp(i),t]
                f.apart(b,k)
                for c in C:f.add(-v.seat[c],b[c],k[c])
        l,r=L[i,t],H[i,t]
        for (c,d),x in a.items():
            f.add(-x,l[d],-r[c])
            f.add(-x,-l[d],r[c])
        tan[i,t]=tt={c:f.conj(l[c],-r[c]) for c in C}
        f.add(-z,*tt.values())
        f.most(tt.values(),1)
        f.apart(tt,v.out[i,t].Y)
        f.apart(tt,v.out[f.opp(i),t].Y)

    for c in C:
        f.most([f.conj(-L[i][c],L[j][c]) for i,j in zip(dirs,dirs[1:]+dirs[:1])],1)
        # l positive r neg now implies r enters before l leaves
        for i,j in zip(dirs,dirs[1:]+dirs[:1]):
            f.add(-tan[i][c],L[j][c],H[j][c])

    for i in f.dirs:
        x=v.Y[2*i];y=v.Y[2*f.opp(i)]
        f.apart(x,y,z)
        j=union(f,x,*(tan[i,t] for t in pm))
        for p in Pair:f.add(-z,-v.G[p],*(-l for l in on(j,p)))
        for t in pm:f.apart(tan[i,t],y)

    v.near={}
    v.far={}
    v.pay={}
    for i,w in v.nb.items():
        n=v.near[i]=f.vec(C,v.local or f.local_dir(i))
        d=v.far[i]=f.vec(C,v.local or f.local_dir(i))
        j=f.opp(i)
        f.apart(n,d)
        for c in C:f.add(-v.seat[c],-w.M[c],n[c],d[c])
        # near implies start has positive projection on i,left; end positive on i,right
        for s,k in [(n,i),(d,j)]:
            f.sub(s,w.M)
            f.sub(s,L[k,-1])
            f.sub(s,H[k,1])
            # through tangent giving opposite sign at x ruled out
            f.apart(s,v.ins[1][1][2*k])

        # pairs accumulated on rail towards w
        v.pay[i]=paid=union(f,*(v.out[i,t].E for t in pm),keys=Pair)
        for p in Pair:
            c,e=bits[p]
            f.add(-z,-paid[p],n[c],n[e])
            f.add(-z,-paid[p],d[c],d[e])
            f.add(-w.E[p],-n[c],-d[e],paid[p])
            f.add(-w.E[p],-d[c],-n[e],paid[p])

        # pinned seams
        for (c,e),x in a.items():
            for t,s,r in [(-1,n,d),(1,d,n)]:
                q=w.out[j,t]
                for b in (c,e):
                    f.add(-x,-s[c],-r[e],q.H[b])

def more(v):
    f=v.f
    for i,w in v.nb.items():
        if f.opp(i) in v.nb:
            k=v.near[f.opp(i)]
            for (c,d),x in v.next.items():
                f.add(-x,-v.near[i][c],-k[d])

    for p in Pair:
        f.most([f.conj(w.C,w.pay[f.opp(i)][p])
                for i,w in v.nb.items()],1)

    # force: transverse rails
    for j,z in v.nb.items():
        incoming=[z.out[f.opp(j),t] for t in pm]
        for p in Pair:
            free=[r.B[q] for r in incoming for q in f.pal if not p&q]
            g=f.dis(*free)
            for i,w in v.nb.items():
                if i not in (j,f.opp(j)):
                    f.add(-w.E[p],g,v.G[p])
                    f.add(-w.E[p],g,-v.C,v.pay[i][p])

    for w in v.nb.values():
        extra=f.dis(*(f.conj(v.M[c],-w.M[c]) for c in C))
        for p in Pair:
            f.add(-extra,v.m[4],v.E[p],
                *(-l for l in on(v.M,p)+on(w.M,p)))

def regal(h=1,stars=((),),plus=(),moving=()):
    f=Fan(h,cap=5,moving=moving,no3=True)
    f.build(stars,plus)
    for v in f.V.values(): crown(v)
    for v in f.V.values(): more(v)
    return f
