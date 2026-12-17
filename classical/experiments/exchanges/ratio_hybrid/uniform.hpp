#include "joined.hpp"
using Params=array<I,6>;
I mult(I a,I b){return down(Z(a)*b);}
template<class Lift>
Plane varying(I end,I lo,int n,Params v,I scale,Lift lift){
    assert(0<lo && lo<end && end<S && n>0 && n<=10000 && scale>0);
    vector<Donor> rows;
    for(int i=1;i<=n;i++){
        I y=lo+down(Z(end-lo)*i,n),p=S-y;
        I t=down(Z(end-y)*S,scale);
        Plane g=lift(v[0]+mult(t,v[1]+mult(t,v[2])));
        I s=v[3]+mult(t,v[4]+mult(t,v[5]));
        assert(0<s && s<S);
        I A=g.a, P=L(p,S), r0=startTilt(p,s,A);
        assert(0<r0 && r0<S && A>P);
        I den=L(S-s,S)+up(Z(s)*(S-r0),r0);
        I w=down(Z(A-P)*S,den);
        I C=divergence(p,r0)+up(Z(w)*(L(s,S)-down(Z(S-s)*(S-r0))));
        assert(w>0 && w<S*10 && C>0 && C<S*100);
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
        }
        Plane H{up(Z(A)*S,S+w),up(Z(g.b+C)*S,S+w)};
        assert(0<H.a && H.a<3*S && 0<H.b && H.b<15*S);
        rows.push_back({y,L(S-y,S),L(y,S),H});
    }
    return rows.back().h;
}
constexpr I baseSave=15769000000000, cubic=14*S/100;
constexpr I linear=15*S/100, tail=10985146LL*100000;
I profile(I y){
    assert(0<=y && y<=S);
    I p=y;
    for(int j=0;j<2;j++)p=up(Z(p)*p);
    I a=p;
    for(int j=0;j<3;j++)p=up(Z(p)*p);
    a=up(Z(a)*p);
    p=up(Z(a)*up(Z(p)*p));
    return baseSave+up(Z(linear)*y)+up(Z(cubic)*up(Z(y)*up(Z(y)*y)))+up(Z(tail)*p);
}
void extend(I a,int n){
    I x=llround(S*exp(-double(a)/S))+300;
    assert(L(x,S)<=a);
    auto run=[&](I s){
        Params v{mult(x,172*S/100+5*x/4),-mult(x,172*S/100+2*x),mult(x,3*x/10),s,0,0};
        return varying(x,s,n,v,x,input);
    };
    I l=x*43/100,h=x*59/100;
    Plane u=run(l),v=run(h);
    if(u.b<a || v.b>a)cerr<<"straddle "<<a<<" "<<u.b<<" "<<v.b<<endl;
    assert(v.b<a && a<u.b);
    for(int i=0;i<6;i++){
        I s=(l+h)/2;Plane p=run(s);
        if(p.b>a){u=p;l=s;}else{v=p;h=s;}
    }
    I b=up(Z(u.a)*(a-v.b)+Z(v.a)*(u.b-a),u.b-v.b);
    auto all=library;
    all.push_back({b,a});
    hull(all);
}
void propagate(){
    for(int j=1250;j<=5350;j+=25){
        extend(j*S/1000,235);
        if(j%500==0)cout<<"to "<<j<<" hull "<<library.size()<<endl;
    }
}
// At r=t/k=R/T, all rates in units of k.
I entropy(I R,I T){
    return -L(R+T,T)-up(Z(R)*L(R+T,R),T);
}
I compact(I R,I T){
    // log(e-1) > .541324854
    return 54132485400000-L(R+3*T,T);
}
I need(I R,I T){
    return min(compact(R,T),entropy(R,T)-profile(up(Z(R-T)*S,R+T)));
}
