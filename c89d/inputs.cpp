// Integer square check for orders 7 and 8. Every ordering of every graph
// representative contributes once. No graph list or canonicalizer is trusted.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using Z=__int128_t;
using U=uint32_t;
using P=array<int,8>;
int edges(int k){return k*(k-1)/2;}
int edge(int a,int b){return edges(max(a,b))+min(a,b);}
U mask(int n){return (1u<<edges(n))-1;}
string dec(Z x){
    if(x<0)return "-"+dec(-x);
    string s;
    do{s+=char('0'+int(x%10));x/=10;}while(x);
    reverse(s.begin(),s.end());return s;
}
struct Block{
    int d;
    vector<Z> gram;
};
struct Family{
    int t,k,color;
    vector<int> type,flag;
    vector<int> swapped;
};
struct Perm{
    // Seven-bit chunks of the original graph mapped to the permuted mask.
    U tab[4][128]{};
    U apply(U g)const{
        return tab[0][g&127]|tab[1][(g>>7)&127]|tab[2][(g>>14)&127]|tab[3][g>>21];
    }
};
int main(int argc,char **argv){
    ios::sync_with_stdio(false);
    int n,blocks,price;
    assert(cin>>n>>blocks>>price);
    assert((n==7 && blocks==39 && (price==1 || price==2)) ||
           (n==8 && blocks==340 && price==0));
    const Z D=n==7?100000000LL:1000000000000LL;
    vector<Block> B;
    vector<Family> F;
    for(int b=0;b<blocks;b++){
        int t,c,r,d,h;
        assert(cin>>t>>c>>r>>d>>h);
        assert(t>=0 && t<n && (n-t)%2==0 && (c==0 || c==1));
        assert(d>0 && d<=512 && h>0 && h<=512);
        int k=(n+t)/2;
        assert(r>=0 && U(r)<=mask(t));
        auto it=find_if(F.begin(),F.end(),[&](auto &a){return a.t==t&&a.color==c;});
        if(it==F.end()){
            F.push_back({t,k,c,vector<int>(mask(t)+1,-1),vector<int>(mask(k)+1,-1),{}});
            it=F.end()-1;
        }
        assert(it->type[r]==-1);it->type[r]=b;
        // A deterministic flag function is enough. Order of the new
        // positions need not be quotiented for validity.
        int m;assert(cin>>m);assert(m>=1 && U(m)<=mask(k)+1);
        for(int j=0;j<m;j++){
            int a,v;assert(cin>>a>>v);
            assert(a>=0 && U(a)<=mask(k) && (a&mask(t))==U(r) && v>=0 && v<d);
            assert(it->flag[a]==-1);it->flag[a]=v;
        }
        vector<long long> row(d);
        Block z{d,vector<Z>(d*d)};
        for(int l=0;l<h;l++){
            for(auto &v:row){assert(cin>>v);assert(v>=-100000000000000LL && v<=100000000000000LL);}
            for(int i=0;i<d;i++)for(int j=0;j<=i;j++)z.gram[i*d+j]+=Z(row[i])*row[j];
        }
        B.push_back(move(z));
    }
    string rest;assert(!(cin>>rest));
    vector<P> perms;
    P p{0,1,2,3,4,5,6,7};
    do{perms.push_back(p);}while(next_permutation(p.begin(),p.begin()+n));
    vector<Perm> tables(perms.size());
    for(int i=0;i<int(perms.size());i++){
        auto &p=perms[i];
        for(int v=1;v<n;v++)for(int u=0;u<v;u++){
            int e=edge(p[u],p[v]);
            for(int w=0;w<128;w++)if((w>>(e%7))&1)tables[i].tab[e/7][w]|=1u<<edge(u,v);
        }
    }
    for(auto &f:F)for(P p:perms){
        rotate(p.begin()+f.t,p.begin()+f.k,p.begin()+n);
        auto it=lower_bound(perms.begin(),perms.end(),p);assert(it!=perms.end()&&*it==p);
        f.swapped.push_back(it-perms.begin());
    }
    vector<U> seen((mask(n)+1)/32),images(perms.size());
    int classes=0;
    Z unit=Z(perms.size())*D*D;
    Z bound=n==8?unit/250000000000000LL*8280981029LL:
        unit/1000000000000LL*(price==1?14554831:26244875);
    Z least=unit*10;
    for(U g=0;g<=mask(n);g++){
        if(seen[g>>5]&(1u<<(g&31)))continue;
        classes++;
        int successes=0;
        for(int i=0;i<int(perms.size());i++){
            U a=images[i]=tables[i].apply(g);
            seen[a>>5]|=1u<<(a&31);
            if(n==8)successes+=((a&mask(6))==mask(6) || !(a&mask(6)));
            else successes+=((a&mask(5))==mask(5))+price*(a==0);
        }
        Z score=Z(successes)*D*D;
        for(auto &f:F){
            U flip=f.color?mask(n):0,rm=mask(f.t),km=mask(f.k);
            for(int i=0;i<int(perms.size());i++){
                U a=images[i]^flip;
                int b=f.type[a&rm];if(b<0)continue;
                int u=f.flag[a&km],v=f.flag[(images[f.swapped[i]]^flip)&km];
                assert(u>=0 && v>=0);
                score-=B[b].gram[max(u,v)*B[b].d+min(u,v)];
            }
        }
        least=min(least,score);
    }
    cout<<"n="<<n<<" price="<<price<<" classes="<<classes<<" blocks="<<blocks
        <<" minimum="<<dec(least)<<"/"<<dec(unit)<<" slack numerator="<<dec(least-bound)<<endl;
    assert(classes==(n==7?1044:12346) && least>=bound);
}
