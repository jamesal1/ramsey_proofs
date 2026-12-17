// Compile with assertions. Only use the earlier driver's checked global planes.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main original_envelope_driver
#include "../../dense_ratio/envelope.cpp"
#undef main
#pragma GCC diagnostic pop
#include <iomanip>
#include <array>

bool by_a(Plane x,Plane y){return x.a!=y.a?x.a<y.a:x.b<y.b;}
void init(){
    for(Plane h:planes){
        library.push_back(h);
        library.push_back({h.b,h.a});
    }
    sort(library.begin(),library.end(),by_a);
}
void hull(vector<Plane> entries){
    sort(entries.begin(),entries.end(),by_a);
    library.clear();
    for(Plane h:entries){
        if(!library.empty() && (h.a==library.back().a || h.b>=library.back().b))continue;
        while(library.size()>1){
            Plane u=library[library.size()-2],v=library.back();
            if(Z(v.b-u.b)*(h.a-v.a)<Z(h.b-v.b)*(v.a-u.a))break;
            library.pop_back();
        }
        library.push_back(h);
    }
}
constexpr I capJ=33*S/100, az=29*S/100;
constexpr I interceptJ=122878000000000, alphaJ=85*S/100,betaJ=42*S/100;
I QJ(I y){
    I t=up(Z(y)*y);
    return interceptJ-up(Z(t)*(alphaJ+up(Z(t)*betaJ)));
}
Plane supportJ(I z){
    assert(z>=0 && z<=az);
    I t=up(Z(z)*z),h=interceptJ/2+up(Z(t)*(alphaJ+up(Z(3)*betaJ*t)),2*S);
    I hi=up(Z(z)*(alphaJ+up(Z(2)*betaJ*t)));
    I lo=down(Z(z)*(alphaJ+down(Z(2)*betaJ*down(Z(z)*z))));
    return {h+hi,h-lo};
}
I coverJ(I y,int n){
    double pos=100.*y/S;
    int j=int(pos);
    assert(j>=0 && j<33);
    auto u=knot[j],v=knot[j+1];
    double f=pos-j;
    Control r=mix(u.red,v.red,f),b=mix(u.blue,v.blue,f);
    I t=llround((u.x+f*(v.x-u.x))*S);
    for(int iter=0;iter<6;iter++){
        Plane p=chain(r,S/2+t,n),q=chain(b,S/2-t,n);
        auto red=[&](I z){return Z(p.a)*(S-z)+Z(p.b)*(S+z);};
        auto blue=[&](I z){return Z(q.b)*(S-z)+Z(q.a)*(S+z);};
        auto ok=[&](I z){return max(red(z),blue(z))<=Z(QJ(z))*S;};
        I m=QJ(y)-up(red(y)),k=QJ(y)-up(blue(y));
        if(m>0 && k>0 && (iter>0 || k>=m)){
            I lo=y,hi=capJ+1;
            while(lo+1<hi){
                I z=(lo+hi)/2;
                if(ok(z))lo=z;else hi=z;
            }
            assert(ok(lo));return lo;
        }
        t+=llround(.61*(m-k)-.30*max<I>(0,m+k));
    }
    return y;
}
void curveJ(){
    Plane h=planes[9];
    assert(Z(h.a)*(S-capJ)+Z(h.b)*(S+capJ)<=Z(QJ(capJ))*S);
    assert(h.a-h.b>=2*up(Z(az)*(alphaJ+up(Z(2)*betaJ*up(Z(az)*az)))));
    int count=0,extra=0;
    for(I y=0;y<capJ;){
        I next=coverJ(y,220);
        if(next==y){next=coverJ(y,435);extra++;}
        if(next<=y)cerr<<"miss "<<y<<endl;
        assert(next>y && next<=capJ);
        y=next;count++;
    }
    cout<<"quartic "<<count<<" intervals, "<<extra<<" refined"<<endl;
}
void insertQ(){
    auto v=library;
    for(I z=0;z<=az;z+=S/1000){
        Plane p=supportJ(z);
        v.push_back(p);v.push_back({p.b,p.a});
    }
    hull(v);
    cout<<"hull size "<<library.size()<<endl;
}
Plane extendJ(I a,Control f,int n,I radius){
    I x=llround(S*exp(-double(a)/S))+400;
    assert(L(x,S)<=a);
    double mid=f.seed;
    f.seed=mid-double(radius)/S;
    Plane u=chain(f,x,n);
    f.seed=mid+double(radius)/S;
    Plane v=chain(f,x,n);
    if(!(v.b<a && a<u.b))cerr<<"miss "<<a<<" "<<u.b<<" "<<v.b<<endl;
    assert(v.b<a && a<u.b);
    I b=up(Z(u.a)*(a-v.b)+Z(v.a)*(u.b-a),u.b-v.b);
    cout<<"outer "<<a<<" "<<b<<endl;
    return {a,b};
}
