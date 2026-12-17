// Prerequisites: envelope.cpp and joined.cpp. All proposals pass through
// the same directed integer tests as the original contraction.
#include "uniform.hpp"

void addGlobal(Plane h){
    auto v=library;
    v.push_back(h);
    v.push_back({h.b,h.a});
    hull(v);
}
void intermediate(int j,int permille,int rows){
    auto a=planes[j].a+down(Z(planes[j+1].a-planes[j].a)*permille,1000);
    Control f=mix(start[j-first],start[j+1-first],permille/1000.);
    I x=llround(S*exp(-double(a)/S))+400;
    assert(L(x,S)<=a);
    auto run=[&](double offset){
        auto t=f;
        t.seed+=offset;
        return chain(t,x,rows);
    };
    Plane l=run(-.0008),h=run(.0008);
    assert(l.b>a && a>h.b);
    I b=up(Z(l.a)*(a-h.b)+Z(h.a)*(l.b-a),l.b-h.b);
    I old=input(a).b;
    cout<<"intermediate "<<a<<" "<<b<<" previous "<<old<<endl;
    if(b<old)addGlobal({a,b});
}
int main(){
    init();
    insertQ();
    Plane prior[]={{96000000000000,36675223845385},{S,34651589999664},
        {104000000000000,32768708161067},{106000000000000,31874956940053},
        {108000000000000,31013488421441}};
    for(auto p:prior)addGlobal(p);
    for(int j=9;j<=12;j++)intermediate(j,500,1100);
    for(int j=9;j<=10;j++)for(int u:{250,750})intermediate(j,u,1100);
    for(int j=11;j<=12;j++)for(int u:{250,750})intermediate(j,u,1100);
    addGlobal(extendJ(planes[12].a,start[12-first],5000,380*S/1000000));
    const Control ctrl{1.06,.3455643,.37547,-.17268,-.12185,-.07654};
    Plane d=chain(ctrl,S/2,6800);
    I rate=d.a+d.b;
    cout<<"diagonal "<<d.a<<" "<<d.b<<" total "<<rate<<" base "<<setprecision(13)<<exp(double(rate)/S)<<endl;
    assert(rate<122860025420637);
    I base=llround(exp(double(rate)/S)*10000000)+1;
    assert(rate < -L(base,10000000));
    cout<<"certified base numerator over 10000000 "<<base<<" lower log "<<-L(base,10000000)<<endl;
    for(int r:{200,210,218,220,225,228,230,235,240,248,250}){
        I best=10*S;
        for(auto p:library)best=min(best,p.a+up(Z(p.b)*r,100));
        cout<<"ratio "<<r<<" upper "<<best<<" saving "<<entropy(r,100)-best<<endl;
    }
}
