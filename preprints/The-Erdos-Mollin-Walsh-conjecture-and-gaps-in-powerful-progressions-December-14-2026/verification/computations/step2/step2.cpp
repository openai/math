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
using U=unsigned __int128;
H den;
U bound;
Z nj=1, jj=0;

template<class T>T power(T x,int d){
    T z{1};
    for(int i=0;i<d;i++) z=z*x;
    return z;
}
Z narrow(H x){ Z z=x; assert(z==x); return z; }
Z rt(U x,int d){
    // d=2,3,5. Clamp below 2^128 power overflow before exact correction.
    double guess=pow(double(x),1./d);
    if(d==2 && guess>=0x1p62) {
        // only called on the large path below
        assert(false);
    }
    Z cap=(d==2 ? (Z(1)<<62) : (d==3 ? 6900000000000LL : 50000000LL));
    assert(guess>=0 && guess<=cap);
    Z r=Z(guess);
    while(power(U(r+1),d)<=x) ++r;
    while(power(U(r),d)>x) --r;
    assert(r<=cap);
    return r;
}
H large_rt2(U x){
    double g=sqrt(double(x));
    assert(g>=0 && g<0x1.ep63);
    U r=(unsigned long long)g;
    while((r+1)*(r+1)<=x) ++r;
    while(r*r>x) --r;
    return H(r);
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
        if(k==2){ // multiply by (2,omega), selecting even normalized norm
            if(!(q(u,u)&1)) swap(u,v);
            assert(q(u,u)&1);
            if(q(v,v)&1) v=v+u;
            u=u*2;
            scale*=2;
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
H stop;
unsigned long long count_hit;
void hit(H f,H m,int d){
    if(f==1 || f==-1){
        U n=factor*power(U(m),d);
        assert(n<=bound);
        if(n<=4 || !(n&1)) return;
        n-=2;
        if(n%power(U(b/2),3)) return;
        ++count_hit;
        printf("hit %lld %llu%013llu%013llu\n",b/2,(unsigned long long)(n/10000000000000LL/10000000000000LL),(unsigned long long)(n/10000000000000LL%10000000000000LL),(unsigned long long)(n%10000000000000LL));
    }
}

template<int n,class T>
array<T,n> split(array<T,n>& a){
    // update in-place to right, return left
    array<T,n> left;
    for(int i=0;i<n;i++){
        left[i]=a[0];
        for(int j=0;j<n-1-i;j++) a[j]+=a[j+1];
    }
    return left;
}

template<int d,class T>
void visit(array<T,3> q,array<T,d+1> f){
    while(true){
        bool pos=false, neg=false;
        for(T z:f){ pos|=z>0; neg|=z<0; }
        if(!pos || !neg) return;
        auto l=split<3>(q);
        if(q[0]>stop) return;
        auto g=split<d+1>(f);
        hit(f[0],q[0],d);
        if(l[0]<q[2]) { swap(l,q); swap(g,f); }
        visit<d>(l,g);
    }
}

template<int d,class T>
void longside(const Lattice& L,V shortpt,Z m){
    if(gcd(m,b)>1) return;
    factor=power(H(m),5-d);
    stop= d==2 && sizeof(T)==16 ? large_rt2(bound/factor) : H(rt(bound/factor,d));
    V c=power(shortpt,5-d);
    for(int i=0;i<3;i++){
        V u=L.ray[i],v=L.ray[i+1];
        array<T,3> q{L.q(u,u),L.q(u,v),L.q(v,v)};
        if(q[0]>stop) continue;
        array<T,d+1> f;
        for(int j=0;j<=d;j++)
            {
                H z=(c*power(u,d-j)*power(v,j)).x/den;
                f[j]=z; assert(f[j]==z);
            }
        hit(f[0],q[0],d);
        visit<d>(q,f);
    }
}

template<int d>
void search(const Lattice& S,const Lattice& L){
    Z cut=rt(bound,5);
    for(int i=0;i<3;i++){
        V u=S.ray[i],v=S.ray[i+1];
        for(Z j=1+jj;S.q(u,u)*j*j<=cut;j+=nj)
            for(Z k=0;;k++){
                V w=u*j+v*k;
                Z m=S.q(w,w);
                if(m>cut) break;
                if(gcd(j,k)==1) {
                    if(b==2 || (d==2 && m==1 && b<=6)) longside<d,H>(L,w,m);
                    else longside<d,Z>(L,w,m);
                }
            }
    }
}
constexpr Z top=1<<22;
bool skip[top+1];
int main(int argc,char**argv){
    assert(argc==7);
    Z al=atoi(argv[1]), ah=atoi(argv[2]),bl=atoi(argv[3]),bh=atoi(argv[4]);
    jj=atoi(argv[5]); nj=atoi(argv[6]);
    assert(1<=al && al<=ah && 1<=bl && bl<=bh && bh<=top && 0<=jj && jj<nj && nj<=256);
    for(Z i=3;i*i<=bh;i+=2)
        for(Z j=i*i;j<=bh;j+=2*i*i) skip[j]=true;
    for(Z a=al;a<=ah && 3*a*a<=8*bh;a++)
        for(Z x=0;x<=a/2;x++)
            for(Z c=max(a,(2*bl+x*x+a-1)/a);;c++){
                b=a*c-x*x;
                if(b>2*bh) break;
                if(b%4!=2 || skip[b/2] || gcd(gcd(a,2*x),c)>1) continue;
                den=4*power(H(a),6);
                bound=(U(3)<<126)/power(U(b/2),3)+2;
                if(power(U(b/2),3)>bound-2) continue;
                Lattice t(a,{x,1},3), s(a,{x,-1},2);
                search<3>(t,s);
                search<2>(s,t);
            }
    printf("passed %llu\n",count_hit);
}
