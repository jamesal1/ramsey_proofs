#include "vary.hpp"
constexpr I saving=15760000000000, bonus=S/100;
// The middle range uses a flat bonus per k. Near equality charge it
// per unit of t-k, or twice the normalized imbalance.
I F(I y) {
    assert(0<=y && y<=cap);
    return 2*part(2,1)-up(Z(y)*y,S-up(Z(y)*y))-up(Z(saving)*(S-y)+Z(2*bonus)*y);
}
// One unrestricted weight step followed by the low-density degree argument.
Plane direct(Plane g,I x){
    I p=S-x,s=x/2,A=g.a,P=L(p,S),r=startTilt(p,s,A);
    assert(0<s && s<x && x<S && 0<r && r<S && A>P);
    I w=down(Z(A-P)*S,L(S-s,S)+up(Z(s)*(S-r),r));
    assert(w>0 && w<10*S);
    I C=divergence(p,r)+up(Z(w)*(L(s,S)-down(Z(S-s)*(S-r))));
    assert(0<C && C<30*S);
    return {up(Z(A)*S,S+w),max(L(x,S),up(Z(g.b+C)*S,S+w))};
}
// Plane h means log R(t,k) <= h.a*t+h.b*k+o(t), k<=t.
Plane transfer(Plane h,I ratio,I tangent){
    I x=down(Z(h.a)*ratio,100);
    Plane v=chain(h,x,down(Z(x)*tangent,100),64,27*S/100);
    return {v.a,max(v.b,L(x,S))};
}
void middle(){
    assert(candidate.a==O.a && candidate.b<=O.b);
    Plane h{O.b,O.a};
    Plane large=transfer(h,75,40);
    Plane a=transfer(h,70,50), medium=transfer(a,65,45);
    for(int j=0;j<3;j++)a=transfer(a,70,50);
    Plane b=direct(a,down(Z(a.a)*7,10)), c=direct(b,down(Z(b.a)*7,10));
    I j=100;
    for(Plane v:{c,b,a,medium,large,h}){
        auto ok=[&](I r){
            I e=-L(10000+r,10000)-up(Z(r)*L(10000+r,r),10000);
            return Z(e-v.a)*10000>Z(v.b+saving+bonus)*r;
        };
        assert(ok(j));
        I lo=j,hi=5201;
        while(lo+1<hi){
            I mid=(lo+hi)/2;
            if(ok(mid))lo=mid;else hi=mid;
        }
        cout<<"interval "<<j<<" "<<lo<<endl;
        assert(lo>j && ok(lo)); j=lo;
    }
    assert(j==5200 && Z(S)*4800<=Z(cap)*15200);
}
void savings(Plane diag){
    constexpr I stop=3*S/1000;
    // On [stop,cap], the entropy loss is at most y^2/(1-cap^2).
    // Drop the negative quartic and check the resulting concave margin.
    I R=up(Z(S)*S,S-up(Z(cap)*cap))-alpha;
    assert(R>0);
    for(I y:{stop,cap}){
        assert(2*part(2,1)-intercept>up(Z(saving)*(S-y)+Z(2*bonus)*y)+up(Z(R)*up(Z(y)*y)));
    }
    int count=0;
    for(I y=0;y<stop;){
        int n=y<S/5000?900:450;
        auto row=[&](I z){
            if(y==0)return diag;
            Params q{1060000,-130565,-36431,345308,59192,-25595};
            for(I& c:q)c*=unit;
            q[3]+=mult(177*S/1000,z);
            return varying(S/2+(z>0?1:-1)*mult(37*S/100,y),32*S/100,n,q,1544*S/10000,lift);
        };
        Plane a=row(y),b=row(-y);
        auto ok=[&](I z){
            return max(Z(a.a)*(S-z)+Z(a.b)*(S+z),Z(b.a)*(S+z)+Z(b.b)*(S-z))<Z(F(z))*S;
        };
        assert(ok(y));
        I lo=y,hi=stop+1;
        while(lo+1<hi){
            I mid=(lo+hi)/2;
            if(ok(mid))lo=mid;else hi=mid;
        }
        assert(lo>y && ok(lo));
        y=lo;count++;
    }
    cout<<"near equality "<<count<<" intervals, log saving "<<saving<<" bonus "<<bonus<<"/"<<S<<endl;
}
int main(){
    middle(); // Conditional on the global candidate verified below.
    curve();
    build(1950);
    assert(bounds.back().a==candidate.a && bounds.back().b<=candidate.b);
    for(int n:{600,2400}){
        Plane f=finish(n,false),g=finish(n,true);
        cout<<"fixed "<<n<<" "<<f.a+f.b<<" varying "<<g.a<<" "<<g.b<<" sum "<<g.a+g.b
            <<" approximate base "<<setprecision(12)<<exp(double(g.a+g.b)/S)<<endl;
        assert(g.a+g.b<f.a+f.b);
        if(n==2400){
            cout<<"lower log 3.41672 "<<-L(341672,100000)<<endl;
            assert(g.a+g.b<=122868000000000 && 122868000000000 < -L(341672,100000));
            savings(g);
        }
    }
}
