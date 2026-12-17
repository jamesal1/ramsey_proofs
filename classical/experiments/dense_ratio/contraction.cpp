// Independent numerical certificate for the two global bounds and the diagonal.
// Uses Gu's weight increment with a starting tilt that varies with the density.
// Build without -DNDEBUG. All accepted inequalities use scaled integers.
#ifdef NDEBUG
#error Assertions are required.
#endif
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using I = int64_t;
using Z = __int128_t;
constexpr I S = 100000000000000LL;
I down(Z a,I b=S) {
    assert(b>0);
    Z z=a/b-(a%b<0);
    assert(-4000*S<z && z<4000*S);
    return I(z);
}
I up(Z a,I b=S) {return -down(-a,b);}

// Lower bound for S log(n/d), d<=n<=2d. Error below 100 units.
I part(I n,I d) {
    assert(0<d && d<=n && n<=2*d);
    I u=down(Z(n-d)*S,n+d), v=down(Z(u)*u), t=u, sum=0;
    for(int j=1;j<=31;j+=2) {
        sum+=t/j;
        t=down(Z(t)*v);
    }
    return 2*sum;
}
I L(I n,I d) { // upper bound for S log(d/n)
    assert(0<n && 0<d && max(n,d)<=10*S);
    int shift=0;
    while(n<d){n*=2;--shift;}
    while(n>=2*d){d*=2;++shift;}
    static const I two=part(2,1);
    assert(abs(shift)<60);
    return -part(n,d)-shift*(two+(shift<0?100:0));
}
I divergence(I p,I r) {
    assert(0<p && p<S && 0<=r && r<S);
    if(!r)return 0;
    // Round v up. In the second term log(1-r) >= log((S-v)/(S-p)).
    I v=p+up(Z(S-p)*r);
    assert(v<S);
    return up(Z(v)*L(p,v)+Z(S-v)*L(S,S-r));
}
struct Plane {I a,b;};
struct Donor {I x,l,m; Plane h;};
static long long advances=0;

// This number is just a proposal. The initial tangent uses the resulting
// rational r, whether or not it optimizes the cost.
I startTilt(I p,I s,I a) {
    double P=double(p)/S, t=double(s)/S, l=-log1p(-t), u=1;
    for(int i=0;i<8;i++) {
        double g=log1p(u/P), f=t+l*u;
        u-=(g*f-(1-t)*(double(a)/S+log(P))/(1-P))/(l*g+f/(P+u));
    }
    assert(isfinite(u) && u>0);
    return llround(S*(u/(1+u)));
}
Plane chain(Plane g,I end,I seed,int n,I slope,I curve=0) {
    assert(0<seed && seed<end && end<S && 0<n && n<=10000);
    vector<Donor> rows;
    for(int i=1;i<=n;i++) {
        I y=seed+down(Z(end-seed)*i,n), p=S-y;
        I s=seed+down(Z(end-y)*(slope+down(Z(curve)*(end-y),end-seed)));
        assert(0<s && s<S);
        I A=g.a, P=L(p,S), r0=startTilt(p,s,A);
        assert(0<r0 && r0<S && A>P);
        I den=L(S-s,S)+up(Z(s)*(S-r0),r0);
        I w=down(Z(A-P)*S,den);
        I C=divergence(p,r0)+up(Z(w)*(L(s,S)-down(Z(S-s)*(S-r0))));
        assert(w>0 && w<S*10 && C>0 && C<S*10);
        for(const auto& row:rows) {
            I x=row.x;
            if(x<=s)continue;
            assert(x<y);
            I l=row.l,m=row.m,U=row.h.a,V=row.h.b;
            auto support=[&](I a,I weight){
                return down(Z(S-x)*(a-P-up(Z(weight)*l)),x);
            };
            I z=support(A,w);
            double e=exp(-double(max<I>(z,0))/(S-p));
            I r=llround(S*(p*(1-e)/(p+(S-p)*e)));
            I D=divergence(p,r);
            I num=C-D-up(Z(w)*m)+down(Z(r)*z);
            I div=m-V-down(Z(down(Z(r)*(U-l),x))*(S-x));
            if(num<=0 || div<=0 || Z(num)>Z(500)*div)continue;
            I step=down(Z(num)*S,div);
            if(!step || step>500*S-w)continue;
            I W=w+step, a=A+up(Z(step)*U), c=C+up(Z(step)*V);
            I h=support(a,W);
            // Both inequalities are checked after the update. Rejected
            // proposals leave the entire previous pair estimate unchanged.
            if(Z(c-D)*S<Z(W)*m-Z(r)*h)continue;
            if(Z(r)*h>Z(S-r)*down(Z(W)*(S-x)))continue;
            A=a; C=c; w=W;
            ++advances;
        }
        Plane H{up(Z(A)*S,S+w),up(Z(g.b+C)*S,S+w)};
        assert(0<H.a && H.a<3*S && 0<H.b && H.b<3*S);
        rows.push_back({y,L(S-y,S),L(y,S),H});
    }
    return rows.back().h;
}

constexpr Plane I0{61480000000000,61480000000000};
constexpr Plane O{106000000000000,31990500000000};
static_assert(I0.a==I0.b);

void outer() {
    constexpr I x=34645581100000;
    assert(L(x,S)<=O.a);
    auto build=[](I s){return chain(I0,x,s,3072,27*S/100);};
    Plane u=build(16590000000000), v=build(16620000000000);
    cout<<"outer rows "<<u.a<<" "<<u.b<<" / "<<v.a<<" "<<v.b<<endl;
    assert(v.b<O.a && O.a<u.b);
    I a=up(Z(u.a)*(O.a-v.b)+Z(v.a)*(u.b-O.a),u.b-v.b);
    cout<<"outer interpolated "<<a<<" "<<O.a<<" degree "<<L(x,S)<<endl;
    assert(a<=O.b);
}
// Ratios are sorted k<=l. The symmetric plane suffices for the main result.
void inner(Plane target,int n) {
    constexpr I cap=27*S/100;
    auto rhs=[&](I y){return Z(target.a)*(S-y)+Z(target.b)*(S+y);};
    assert(target.a>=target.b && O.a-O.b>target.a-target.b);
    assert(Z(O.a)*(S-cap)+Z(O.b)*(S+cap)<=rhs(cap));
    I y=0;
    int count=0;
    while(y<cap) {
        I t=down(Z(37)*y,100), v=y/5;
        auto row=[n](I x,I s){return chain(O,x,s,n,375*S/1000);};
        Plane a=row(S/2+t,346*S/1000+v);
        Plane b=row(S/2-t,346*S/1000-v);
        I next=cap;
        I slope=b.a-b.b+target.a-target.b;
        if(slope>0)next=min(cap,down(Z(target.a+target.b-b.a-b.b)*S,slope));
        assert(next>y && next<=cap);
        for(I z:{y,next}) {
            assert(Z(a.a)*(S-z)+Z(a.b)*(S+z)<=rhs(z));
            assert(Z(b.a)*(S+z)+Z(b.b)*(S-z)<=rhs(z));
        }
        y=next;
        ++count;
    }
    cout<<"inner intervals "<<count<<" to "<<y<<endl;
}
int main() {
    outer();
    inner(I0,340);
    // Separate consequence for comparison with Gu's inner plane.
    inner({72000000000000,52350000000000},64);
    Plane d=chain(O,S/2,34560000000000,2304,49*S/100,-S/5);
    I bound=d.a+d.b;
    cout<<"half density "<<d.a<<" "<<d.b<<" sum "<<bound<<"/"<<S
        <<" steps "<<advances<<endl;
    assert(bound<=122951300000000LL);
    assert(122951300000000LL < -L(34196,10000));
    assert(Z(bound)*10 < Z(1231710090315862LL));
}
