#include "joined.hpp"
constexpr I saving=15769000000000,bonus=5231000000000;
constexpr I cut=40*S/10000;
const Control lastJ{1.06,.3455643,.37547,-.17268,-.12185,-.07654};
// E(y)-[saving*(1-y)+2*bonus*y] with a lower estimate for E(y).
I targetJ(I y){
    return 2*part(2,1)-up(Z(y)*y,S-up(Z(y)*y))-up(Z(saving)*(S-y)+Z(2*bonus)*y);
}
void nearJ(Plane d){
    // Entropy loss <= y^2 + y^4/(6*(1-capJ^2)).
    assert(Z(6)*betaJ*(S-up(Z(capJ)*capJ))>=Z(S)*S);
    for(I y:{cut,capJ}){
        assert(2*part(2,1)-interceptJ>up(Z(saving)*(S-y)+Z(2*bonus)*y)+up(Z(S-alphaJ)*up(Z(y)*y)));
    }
    int count=0;
    for(I y=0;y<cut;){
        int n=y<S/5000?1470:y<S/1250?860:470;
        I t=down(Z(373)*y,1000);
        Plane a=d,b=d;
        auto cost=[&](I z){
            return max(Z(a.a)*(S-z)+Z(a.b)*(S+z),Z(b.a)*(S+z)+Z(b.b)*(S-z));
        };
        auto ok=[&](I z){return cost(z)<Z(targetJ(z))*S;};
        if(y){
            for(int iter=0;iter<3;iter++){
                Control u=lastJ,v=lastJ;
                u.seed+=.18*y/S;v.seed-=.18*y/S;
                a=chain(u,S/2+t,n);
                b=chain(v,S/2-t,n);
                if(ok(y))break;
                I m=targetJ(y)-up(Z(a.a)*(S-y)+Z(a.b)*(S+y));
                I k=targetJ(y)-up(Z(b.a)*(S+y)+Z(b.b)*(S-y));
                t+=llround(.62*(m-k)+.30*(m+k));
                n*=2;
            }
        }
        if(!ok(y))cerr<<"near miss "<<y<<" by "<<up(cost(y))-targetJ(y)<<endl;
        assert(ok(y));
        I lo=y,hi=cut+1;
        while(lo+1<hi){
            I z=(lo+hi)/2;
            if(ok(z))lo=z;else hi=z;
        }
        assert(lo>y && ok(lo));
        y=lo;count++;
    }
    cout<<"near intervals "<<count<<" to "<<cut<<" saving "<<saving<<" bonus "<<bonus<<endl;
}
// One unrestricted step followed by the degree bound.
Plane direct(Plane g,I x,I s){
    I p=S-x,A=g.a,P=L(p,S),r=startTilt(p,s,A);
    assert(0<s && s<x && x<S && 0<r && r<S && A>P);
    I w=down(Z(A-P)*S,L(S-s,S)+up(Z(s)*(S-r),r));
    assert(w>0 && w<10*S);
    I C=divergence(p,r)+up(Z(w)*(L(s,S)-down(Z(S-s)*(S-r))));
    assert(0<C && C<30*S);
    return {up(Z(A)*S,S+w),max(L(x,S),up(Z(g.b+C)*S,S+w))};
}
void middleJ(){
    auto reversePlane=[](int i){return Plane{planes[i].b,planes[i].a};};
    auto step=[](Plane h,I x,I s){return direct(h,x,down(Z(x)*s,100));};
    auto relative=[&](Plane h,I r,I s){return step(h,down(Z(h.a)*r,100),s);};
    Plane h[6];h[0]=reversePlane(17);
    for(int i=1;i<=5;i++)h[i]=relative(h[i-1],65,50);
    I left=100;
    auto check=[&](Plane p,I right){
        assert(left<right);
        for(I r:{left,right}){
            I e=-L(10000+r,10000)-up(Z(r)*L(10000+r,r),10000);
            assert(Z(e-p.a)*10000>Z(p.b+saving+bonus)*r);
        }
        cout<<"middle "<<left<<" "<<right<<" "<<p.a<<" "<<p.b<<endl;
        left=right;
    };
    check(h[5],181);
    check(relative(h[3],55,55),305);
    check(relative(h[2],55,55),553);
    check(relative(h[1],50,55),843);
    check(step(reversePlane(10),13*S/100,59),1600);
    check(step(reversePlane(8),19*S/100,51),2106);
    check(h[0],4394);
    check(reversePlane(11),5100);
    assert(left==5100 && Z(4900)*S<=Z(15100)*capJ);
}
// A sufficient condition only. There is no assumption of this plane
// in the proof of the unconditional estimates.
void remaining(Plane d,I w){
    Plane g=input(106*S/100);
    assert(g.a==106*S/100 && llround(S*lastJ.a)==g.a && w>0);
    I loglow=-L(3415,1000);
    I b=g.b-up(Z(d.a+d.b-loglow+1)*(S+w));
    cout<<"last weight "<<w<<" current "<<g.b<<" sufficient for 3.415 "<<b<<endl;
    assert(0<b && b<g.b && Z(g.b-b)*S>Z(d.a+d.b-loglow)*(S+w));
    Plane l=input(S),r=input(11*S/10);
    assert(l.a==S && r.a==11*S/10 && l.b>b && r.b<b);
    assert(Z(l.b-b)*210<=Z(g.a-l.a)*100 && Z(b-r.b)*248>=Z(r.a-g.a)*100);
    I gap=100*S;
    for(Plane h:library)gap=min(gap,down(Z(h.a-g.a)*100+Z(h.b-b)*228,100));
    cout<<"gap at 2.28 at least "<<gap<<"/"<<S<<endl;
    assert(gap>0);
}
int main(){
    init();
    middleJ();
    curveJ();
    insertQ();
    auto v=library;
    for(int j=9;j<=13;j++){
        Plane g=extendJ(planes[j].a,start[j-first],j==12?4800:2650,550*S/1000000);
        v.push_back(g);v.push_back({g.b,g.a});
    }
    hull(v);
    for(int n:{3600,4800}){
        I w; Plane d=chain(lastJ,S/2,n,&w);
        cout<<"joined "<<n<<" "<<d.a<<" "<<d.b<<" "<<d.a+d.b<<" base "<<setprecision(12)<<exp(double(d.a+d.b)/S)<<endl;
        if(n==4800){
            cout<<"log 3.41645 lower "<<-L(341645,100000)<<endl;
            assert(d.a+d.b < -L(341645,100000));
            nearJ(d);
            remaining(d,w);
        }
    }
}
