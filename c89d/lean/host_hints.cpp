// Untrusted hints for adjoining four vertices to a red seven-clique.
// Each destination, index and permutation is checked in Lean.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint64_t;
using P = array<int,11>;
int bit(int i,int j) {
    if (i>j) swap(i,j);
    return j*(j-1)/2+i;
}
struct Graph {
    int a[11]{};
    void add(int i,int j) { a[i]|=1<<j; a[j]|=1<<i; }
    int edge(int i,int j) const {return a[i]>>j&1;}
    U code(int n) const {
        U x=0;
        for(int j=1;j<n;j++)for(int i=0;i<j;i++)
            if(edge(i,j)) x|=U(1)<<bit(i,j);
        return x;
    }
};
struct Record {unsigned index; P p;};
int k,n;
// Put the outsiders first, then the seven vertices sorted by incidence.
U canonical(const Graph& g,P& p) {
    P order=p,best{};
    U val=~U(0);
    do {
        U t=0;
        for(int i=1;i<k;i++)for(int j=0;j<i;j++)
            t=2*t+g.edge(order[i],order[j]);
        if((t<<(7*k))>=val) continue;
        int z[7]{};
        for(int a=0;a<7;a++){
            int x=order[k+a];
            for(int i=0;i<k;i++)z[a]|=g.edge(x,order[i])<<(i+4);
            z[a]+=x;
        }
        sort(z,z+7);
        for(int x:z)t=(t<<k)+(x>>4);
        if(t<val){
            val=t; best=order;
            for(int a=0;a<7;a++)best[k+a]=z[a]&15;
        }
    }while(next_permutation(order.begin(),order.begin()+k));
    p=best; return val;
}
void all_marks(const Graph& g,unsigned idx,unordered_map<U,Record>& seen){
    for(int m=0;m<(1<<n);m++)if(__builtin_popcount(m)==7){
        int v=m;
        while(v && (g.a[__builtin_ctz(v)]&m)==(m^(v&-v))) v&=v-1;
        if(v)continue;
        P p{}; int l=0,r=k;
        for(int i=0;i<n;i++)if(m>>i&1)p[r++]=i;else p[l++]=i;
        U key=canonical(g,p);
        auto it=seen.emplace(key,Record{idx,p});
        assert(it.first->second.index==idx);
    }
}
int main(){
    Graph base{};
    for(int j=1;j<7;j++)for(int i=0;i<j;i++)base.add(i,j);
    vector<Graph> src={base};
    ofstream data("hosts11.txt"), hints("steps11.txt");
    for(k=1;k<=4;k++){
        n=7+k;
        unordered_map<U,Record> seen;
        vector<Graph> dst;
        for(const Graph& b:src)for(int mask=0;mask<(1<<(n-1));mask++){
            Graph a{};
            for(int j=1;j<n;j++){
                if(mask>>(j-1)&1)a.add(0,j);
                for(int i=1;i<j;i++)if(b.edge(i-1,j-1))a.add(i,j);
            }
            P p{}; for(int i=0;i<n;i++)p[i]=i;
            U key=canonical(a,p);
            if(!seen.count(key)){
                all_marks(a,dst.size(),seen);
                dst.push_back(a);
            }
            auto w=seen.at(key);
            U step=U(w.index)<<44;
            for(int i=0;i<n;i++)step|=U(w.p[i])<<(4*p[i]);
            hints<<step<<" ";
        }
        for(const auto& g:dst)data<<g.code(n)<<" ";
        data<<"\n";hints<<"\n";
        cerr<<n<<" transitions "<<(src.size()<<(n-1))<<" marks "<<seen.size()<<" hosts "<<dst.size()<<"\n";
        src=move(dst);
    }
    assert(src.size()==396944 && hints.good() && data.good());
}
