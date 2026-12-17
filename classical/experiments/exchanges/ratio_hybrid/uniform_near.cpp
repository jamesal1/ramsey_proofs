#include "uniform.hpp"
// From joined.cpp. The added planes and the diagonal density plane
// are inputs proved in the preceding certificate.
const Control control{1.06,.3455643,.37547,-.17268,-.12185,-.07654};
constexpr I cut=4*S/100;
I target(I y){
    return 2*part(2,1)-up(Z(y)*y,S-up(Z(y)*y))-up(Z(profile(y))*(S-y));
}
void near(){
    insertQ();
    auto v=library;
    Plane extra[]={{96000000000000,36675223845385},{S,34651589999664},
        {104000000000000,32768708161067},{106000000000000,31874956940053},
        {108000000000000,31013488421441}};
    for(auto h:extra){v.push_back(h);v.push_back({h.b,h.a});}
    hull(v);
    int count=0;
    for(I y=0;y<cut;){
        int n=clamp(int(18000/(7+10000*double(y)/S)),220,2700);
        I t=llround(.3732*y+.35*S*(.000003+.0076*y/S));
        Plane a{76021436516176,46838588904461},b=a;
        auto costA=[&](I z){return Z(a.a)*(S-z)+Z(a.b)*(S+z);};
        auto costB=[&](I z){return Z(b.a)*(S+z)+Z(b.b)*(S-z);};
        auto ok=[&](I z){return max(costA(z),costB(z))<Z(target(z))*S;};
        if(y){
            for(int iter=0;iter<6;iter++){
                Control u=control,w=control;
                u.seed+=.18*y/S;w.seed-=.18*y/S;
                a=chain(u,S/2+t,n);
                b=chain(w,S/2-t,n);
                I m=target(y)-up(costA(y)),k=target(y)-up(costB(y));
                if(ok(y) && (iter || k*4>=m))break;
                t+=llround(.625*(m-k)+.31*max<I>(0,m+k));
                if(m+k<200000000)n=min(6500,n*3/2);
            }
        }
        if(!ok(y))cerr<<"near miss "<<y<<" by "<<up(max(costA(y),costB(y)))-target(y)<<endl;
        assert(ok(y));
        I lo=y,hi=cut+1;
        while(lo+1<hi){
            I z=(lo+hi)/2;
            if(ok(z))lo=z;else hi=z;
        }
        assert(lo>y && ok(lo));
        y=lo;count++;
        if(count%20==0)cout<<"near "<<count<<" at "<<y<<" rows "<<n<<endl;
    }
    cout<<"near intervals "<<count<<" to "<<cut<<endl;
}
int main(){init();near();}
