#include "uniform.hpp"
void checkCompact(){
    // A single global bound on [0,2] gives the shifted estimate.
    for(I r:{0,2}) assert(planes[0].a*(r+1)<compact(r,1));
    propagate();
    // Use one plane on each interval. Concavity applies to both targets.
    constexpr I T=10000;
    I j=19500, end=250*T;
    int count=0;
    assert(Z(j-T)*S<=Z(j+T)*capJ);
    while(j<end){
        I best=j;
        for(Plane g:library){
            auto ok=[&](I r){return Z(g.a)*r+Z(g.b)*T<Z(need(r,T))*T;};
            if(!ok(j))continue;
            I lo=j,hi=end+1;
            while(lo+1<hi){
                I z=(lo+hi)/2;
                if(ok(z))lo=z;else hi=z;
            }
            assert(ok(lo));
            best=max(best,lo);
        }
        if(best<=j)cerr<<"uncovered at "<<j<<"/"<<T<<endl;
        assert(best>j);j=best;count++;
    }
    cout<<"compact "<<count<<" intervals through "<<j/T<<endl;
}
int main(){init();checkCompact();}
