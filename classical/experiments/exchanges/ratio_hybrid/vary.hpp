// Numerical certificate. Compile with assertions. Only integer comparisons
// authorize a global plane or an increase in the weight.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main original_contraction_main
#include "../../dense_ratio/contraction.cpp"
#undef main
#pragma GCC diagnostic pop
#include <array>
#include <iomanip>
using Params=array<I,6>;
I mult(I a,I b){return down(Z(a)*b);}
constexpr Plane candidate{106000000000000,31899000000000};
constexpr I intercept=122905000000000;
constexpr I alpha=812*S/1000,beta4=35*S/100;
constexpr I cap=32*S/100,maxz=31*S/100;
I Q(I y){
    I t=up(Z(y)*y);
    return intercept-up(Z(t)*(alpha+up(Z(t)*beta4)));
}
Plane tangent(I z){
    assert(-maxz<=z && z<=maxz);
    I t=up(Z(z)*z),r=abs(z);
    I h=intercept/2+up(Z(t)*(alpha+up(Z(3)*beta4*t)),2*S);
    I hi=up(Z(r)*(alpha+up(Z(2)*beta4*t)));
    I lo=down(Z(r)*(alpha+down(Z(2)*beta4*mult(z,z))));
    return z>=0?Plane{h+hi,h-lo}:Plane{h-lo,h+hi};
}
// Sorted targets (1-y,1+y), normalized by their mean.
void curve(){
    assert(Z(candidate.a)*(S-cap)+Z(candidate.b)*(S+cap)<=Z(Q(cap))*S);
    assert(candidate.a-candidate.b>=2*up(Z(maxz)*(alpha+up(Z(2)*beta4*up(Z(maxz)*maxz)))));
    int count=0;
    for(I y=0;y<cap;){
        I t=mult(y,y);
        I d=mult(y,37435*S/100000+t/4+mult(t,t)*55/100);
        I seed=3467*S/10000-65*t/1000, off=177*y/1000;
        auto row=[](I u,I s){return chain(candidate,u,s,200,375*S/1000);};
        Plane a{},b{};
        auto costA=[&](I r){return Z(a.a)*(S-r)+Z(a.b)*(S+r);};
        auto costB=[&](I r){return Z(b.a)*(S+r)+Z(b.b)*(S-r);};
        auto ok=[&](I r){return max(costA(r),costB(r))<=Z(Q(r))*S;};
        for(int j=0;j<5;j++){
            a=row(S/2+d,seed+off);
            b=row(S/2-d,seed-off);
            if(ok(y) && (j || costA(y)>=costB(y)))break;
            d+=down((costB(y)-costA(y))*6,10*S);
        }
        if(!ok(y))cerr<<"miss at "<<y<<" shift "<<d<<" excess "<<down(costA(y))-Q(y)<<" "<<down(costB(y))-Q(y)<<endl;
        assert(ok(y));
        I lo=y,hi=cap+1;
        while(lo+1<hi){
            I mid=(lo+hi)/2;
            if(ok(mid))lo=mid;else hi=mid;
        }
        assert(lo>y && ok(lo)); y=lo; count++;
    }
    cout<<"curve intervals "<<count<<" through "<<cap<<endl;
}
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
// Rows of the outer calculation. The two choices of initial tangent
// straddle the desired coefficient at one and the same density.
constexpr I unit=100000000;
struct Choice {I a; Params par;};
const Choice choices[]={
    {930000,{206965,-326004,-56751,195774,39367,-18737}},
    {960000,{185366,-338530,-56759,190799,38044,-18860}},
    {990000,{163433,-350413,-56900,185939,36373,-18430}},
    {1015000,{144966,-359659,-57309,181944,35009,-17950}},
    {1035000,{130164,-367059,-57375,178772,34095,-17700}},
    {1050000,{119046,-372531,-57339,176427,33384,-17436}},
    {1060000,{111623,-376064,-57374,174856,33044,-17381}}
};
vector<Plane> bounds;
Plane lift(I a){
    for(size_t i=1;i<bounds.size();i++){
        Plane u=bounds[i-1],v=bounds[i];
        if(a<u.a)return u;
        if(a<=v.a)return {a,up(Z(u.b)*(v.a-a)+Z(v.b)*(a-u.a),v.a-u.a)};
    }
    return bounds.back();
}
void build(int n){
    for(auto item:choices){
        I a=item.a*unit;
        I x=llround(S*exp(-double(a)/S))+200;
        assert(L(x,S)<=a);
        auto run=[&](I offset){
            Params v=item.par;
            for(I& h:v)h*=unit;
            v[3]+=offset*unit;
            return varying(x,12*S/100,n,v,18*S/100,[](I z){
                return tangent(clamp(z,-maxz,maxz));
            });
        };
        Plane u=run(-100),v=run(550);
        if(u.b<=a){v=u; u=run(-600);}
        if(v.b>a){u=v; v=run(1200);}
        cout<<"outer "<<a<<" straddle "<<u.b<<" "<<v.b<<endl;
        assert(v.b<=a && a<u.b);
        I b=up(Z(u.a)*(a-v.b)+Z(v.a)*(u.b-a),u.b-v.b);
        bounds.push_back({a,b});
        cout<<"proved "<<a<<" "<<b<<endl;
    }
}
Plane finish(int n,bool vary){
    Params q=vary?Params{1060000,-130565,-36431,345308,59192,-25595}
                 :Params{1050000,0,0,344732,81016,-36024};
    for(I& c:q)c*=unit;
    return varying(S/2,32*S/100,n,q,1544*S/10000,lift);
}
