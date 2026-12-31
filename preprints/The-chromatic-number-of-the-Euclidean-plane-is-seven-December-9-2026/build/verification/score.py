from polish import *

G=sorted(group,key=lambda h:(h[0],-h[1]))
gi={h:i for i,h in enumerate(G)}
num=[{p:i for i,p in enumerate(table)} for table in Q]
def sig0(p):return p[0][0]

@cache
def id0(p):
    return num[typ(p)][norm(p)]
def corner(p):
    return typ(p),gi[frames[sig0(p)]],id0(p)

def head():
    for h in G:
        print(*(mv(h,x) for x in range(64)))
    for t,table in enumerate(Q):
        print(len(table),len(stab[t]))
        for p,n in table.items():
            a,near,b=p
            (_,_,lr,heat)=a
            print(*lr,near,heat[0]+2*heat[1])
            if not b:print(4)
            else:print(*corner(spin(p)),n,sum(1<<v for v in b[1]))
        for h in stab[t]:
            print(gi[h],*(id0(turn(h,p)) for p in table))
    print(len(spines))
    for p in spines:print(typ(p),id0(p))

def write(data):
    head()
    for d,s in data:
        ll=[]
        for row in s:
            if not row:ll.append(4)
            else:ll.extend((*corner(row[0]),id0(row[1])))
        print(d,*ll)
    print(12)

if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(4) as pool: data=polish(records(pool),pool)
    write(data)
