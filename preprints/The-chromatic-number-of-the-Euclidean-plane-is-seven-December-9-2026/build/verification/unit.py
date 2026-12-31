from lady import *

def quiet_test():
    f=mesh(1)
    x=f.at()
    y=f.at(0)
    e=End(x,0)
    f.imp(1,*code(x,base[D]),-y.m[5],*on(y.M,10),-e.active)
    f.add(y.C,-y.E[10]);f.add(y.C,-y.G[10]);f.add(y.C,-y.G[48])
    contradict(f)

if __name__=='__main__':
    quiet_test()
