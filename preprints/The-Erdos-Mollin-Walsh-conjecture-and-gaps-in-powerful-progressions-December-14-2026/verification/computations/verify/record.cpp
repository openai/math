#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#ifdef NDEBUG
#error Need assertions
#endif
using namespace std;
using Z=long long;
using H=__int128;
Z b;
H den, bound;

template<class T>T power(T x,int d){
    T z{1};
    for(int i=0;i<d;i++) z=z*x;
    return z;
}
Z narrow(H x){ Z z=x; assert(z==x); return z; }
Z rt(H x,int d){
    // calls with x>=1
    double guess=pow(double(x),1./d);
    Z cap=Z(1)<<(114/d+1);
    assert(0<=guess && guess<=cap);
    Z r=Z(guess);
    while(power(H(r+1),d)<=x) ++r;
    while(power(H(r),d)>x) --r;
    return r;
}

struct V { H x=0,y=0; };
V operator+(V a,V b){ return {a.x+b.x,a.y+b.y}; }
V operator*(V a,V c){ return {a.x*c.x-b*a.y*c.y,a.x*c.y+a.y*c.x}; }
V operator*(V a,H q){ return {a.x*q,a.y*q}; }
H dot(V a,V c){ return a.x*c.x+b*a.y*c.y; }

struct Lattice{
    V ray[4];
    H scale;
    Lattice(Z a,V z,int k){
        scale=power(H(a),k);
        V u{scale}, v=z*(scale/a); // first two generators
        for(int i=2;i<=k;i++){
            V w=power(z,i)*power(H(a),k-i);
            while(w.y){
                v=v+w*(-v.y/w.y);
                v.x%=u.x;
                swap(v,w);
            }
            u.x=gcd(u.x,w.x);
            v.x%=u.x;
        }
        while(true){
            if(dot(u,u)>dot(v,v)) swap(u,v);
            if(dot(u,v)>0) v=v*(-1);
            H d=dot(u,u), p=-dot(u,v);
            if(2*p<=d) break;
            v=v+u*((p+d/2)/d);
        }
        ray[0]=u; ray[1]=u+v; ray[2]=v; ray[3]=u*(-1);
    }
    Z q(V u,V v) const { return narrow(dot(u,v)/scale); }
};

// long search: norm <= stop. shortnorm^shortdegree = factor.
H factor;
Z stop;
unsigned long long count_hit;
void hit(Z f,Z m,int d){
    if(f==1 || f==-1){
        H n=factor*power(H(m),d)-1;
        if(n<=0 || n%4 || n%power(H(b),3)) return;
        ++count_hit; printf("hit %lld %lld%018lld\n",b,(long long)(n/1000000000000000000LL),(long long)(n%1000000000000000000LL));
        H z=n-1;
        for(H i=2; power(i,5)<=z; i++) if(z%i==0){
            z/=i;
            if(z%i) return;
            while(z%i==0) z/=i;
        }
        for(int k=2;k<=3;k++) assert(power(H(rt(z,k)),k)!=z);
    }
}

template<int n>
array<Z,n> split(array<Z,n>& a){
    // update in-place to right, return left
    array<Z,n> left;
    for(int i=0;i<n;i++){
        left[i]=a[0];
        for(int j=0;j<n-1-i;j++) a[j]+=a[j+1];
    }
    return left;
}

template<int d>
void visit(array<Z,3> q,array<Z,d+1> f){
    while(true){
        bool pos=false, neg=false;
        for(Z z:f){ pos|=z>0; neg|=z<0; }
        if(!pos || !neg) return;
        auto l=split<3>(q);
        if(q[0]>stop) return;
        auto g=split<d+1>(f);
        hit(f[0],q[0],d);
        if(l[0]<q[2]) { swap(l,q); swap(g,f); }
        visit<d>(l,g);
    }
}

template<int d>
void longside(const Lattice& L,V shortpt,Z m){
    if(gcd(m,2*b)>1) return;
    factor=power(H(m),5-d);
    stop=rt(bound/factor,d);
    V c=power(shortpt,5-d);
    for(int i=0;i<3;i++){
        V u=L.ray[i],v=L.ray[i+1];
        array<Z,3> q{L.q(u,u),L.q(u,v),L.q(v,v)};
        if(q[0]>stop) continue;
        array<Z,d+1> f;
        for(int j=0;j<=d;j++)
            f[j]=narrow((c*power(u,d-j)*power(v,j)).x/den);
        hit(f[0],q[0],d);
        visit<d>(q,f);
    }
}

template<int d>
void search(const Lattice& S,const Lattice& L){
    Z cut=rt(bound,5);
    for(int i=0;i<3;i++){
        V u=S.ray[i],v=S.ray[i+1];
        for(Z j=1;S.q(u,u)*j*j<=cut;j++)
            for(Z k=0;;k++){
                V w=u*j+v*k;
                Z m=S.q(w,w);
                if(m>cut) break;
                if(gcd(j,k)==1) longside<d>(L,w,m);
            }
    }
}
constexpr Z top=1<<19;
bool skip[top+1];
int main(int argc,char**argv){
    int lo=1,hi=1000;
    if(argc==3){ lo=atoi(argv[1]); hi=atoi(argv[2]); }
    for(Z i=2;i*i<=top;i++)
        for(Z j=i*i;j<=top;j+=i*i) skip[j]=true;
    for(Z a=lo;a<=hi;a++)
        for(Z x=0;x<=a/2;x++)
            for(Z c=a;;c++){
                b=a*c-x*x;
                if(b>top) break;
                if(skip[b] || gcd(gcd(a,2*x),c)>1) continue;
                den=power(H(a),6);
                bound=(H(1)<<114)/power(H(b),3)+1;
                Lattice t(a,{x,1},3), s(a,{x,-1},2);
                search<3>(t,s);
                search<2>(s,t);
            }
    printf("passed %llu\n",count_hit);
}

