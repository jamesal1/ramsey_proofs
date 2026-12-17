// The numerical bound uses the general pair argument. The regularity
// consequence additionally uses constant degree in the original graph.
#include "uniform.hpp"
#include <string>

void insertBoth(Plane h) {
    auto v=library;
    v.push_back(h);
    v.push_back({h.b,h.a});
    hull(v);
}
int main(int argc, char **argv) {
    const bool control=argc==2 && string(argv[1])=="control";
    assert(argc==1 || control);
    init();
    insertQ();
    // Minima from joined.cpp and the intermediate lines of cross_regimes.cpp.
    for(Plane p : vector<Plane>{
        {96000000000000,36675223845385},{S,34651589999664},
        {104000000000000,32768708161067},{106000000000000,31874713263622},
        {108000000000000,31013488421441},
        {98000000000000,35648024913444},{102000000000000,33696265910546},
        {105000000000000,32321032507082},{107000000000000,31443469171342},
        {97000000000000,36158444686921},{99000000000000,35146896536225},
        {101000000000000,34171132495849},{103000000000000,33229764186571}
    }) insertBoth(p);
    const I a=control?planes[12].a:1056*S/1000;
    const Control outerControl{.72203755754,.181317,-.00555083,.06862213,-.35162323,.018086};
    auto h=extendJ(a,control?start[12-first]:outerControl,
                   control?8500:10000,(control?190:100)*S/1000000);
    insertBoth(h);
    const Control f=control
        ?Control{1.06,.3455643,.37547,-.17268,-.12185,-.07654}
        :Control{1.056,.34425,.413,-.225,-.103,-.0999};
    assert(llround(S*f.a)==a && input(a).a==a);
    I w;
    Plane d=chain(f,S/2,10000,&w);
    I rate=d.a+d.b;
    cout<<"density plane "<<d.a<<" "<<d.b<<" weight "<<w<<" rate "<<rate<<endl;
    I base=llround(exp(double(rate)/S)*100000000)+1;
    assert(rate < -L(base,100000000));
    cout<<"upper numerator / 10^8 "<<base<<" lower log "<<-L(base,100000000)<<endl;
    assert(base<(control?341641810:341640000));
    // At p=1/2 the column coefficient is the starting plane's b.
    I b=input(a).b;
    I c=down(Z(S+w)*(d.b-1)-Z(S)*b,w);
    cout<<"column coefficient "<<b<<" row coefficient / weight >= "<<c<<endl;
    assert(c>67*S/100);
}
