// All 11-position graphs marked by a clique on seven vertices.
// Bits 0..27 are sorted four-bit incidence rows. Bits 28..33 are
// yz, yw, zw, yr, zr, wr. Output is grouped by the unmarked graph.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using P=array<int,4>;
int nt[24][16],et[24][64],outs[330][4],keep[330][7],om[330];
int bit(int i,int j){if(i<j)swap(i,j);return i*(i-1)/2+j;}
void init(){
    P p={0,1,2,3};int n=0;
    do{
        for(int s=0;s<16;s++)for(int i=0;i<4;i++)nt[n][s]|=((s>>p[i])&1)<<i;
        for(int e=0;e<64;e++)for(int i=0;i<4;i++)for(int j=0;j<i;j++)
            et[n][e]|=((e>>bit(p[i],p[j]))&1)<<bit(i,j);
        n++;
    }while(next_permutation(p.begin(),p.end()));
    n=0;
    for(int m=0;m<2048;m++)if(__builtin_popcount(m)==4){
        int a=0,b=0;
        for(int i=0;i<11;i++)if(m>>i&1)outs[n][a++]=i;else keep[n][b++]=i;
        om[n++]=2047^m;
    }
    assert(n==330);
}
using Rows=array<int,7>;
U pack(const Rows& r,int e){
    U k=e;
    for(int x:r)k=(k<<4)|x;
    return k;
}
U canonical(const Rows& r,int e){
    U best=~U(0);
    for(int k=0;k<24;k++)if((U(et[k][e])<<28)<=best){
        Rows a;
        for(int i=0;i<7;i++)a[i]=nt[k][r[i]];
        sort(a.begin(),a.end());
        best=min(best,pack(a,et[k][e]));
    }
    return best;
}
unordered_set<U> seen;
ofstream file("k4_cover.bin",ios::binary);
int groups=0,marks=0,peak=0,restricted=0;
void group(const Rows& r,int e,U orig){
    int a[11]={};
    for(int i=0;i<7;i++){
        a[i]=(127^(1<<i))|(r[i]<<7);
        for(int j=0;j<4;j++)a[7+j]|=(r[i]>>j&1)<<i;
    }
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j)
        a[7+i]|=(e>>bit(i,j)&1)<<(7+j);
    U v[330];int len=0;bool small=true;
    for(int k=0;k<330;k++){
        int m=om[k];bool ok=true;
        for(int i:keep[k])if((a[i]&m)!=(m^(1<<i))){ok=false;break;}
        if(!ok)continue;
        int edge=0;Rows rows={};
        for(int j=0;j<4;j++){
            int adj=a[outs[k][j]],hits=__builtin_popcount(adj&m);
            if(hits!=0 && hits!=5)small=false;
            for(int u=0;u<j;u++)edge|=(adj>>outs[k][u]&1)<<bit(j,u);
            for(int i=0;i<7;i++)rows[i]|=(adj>>keep[k][i]&1)<<j;
        }
        v[len++]=canonical(rows,edge);
    }
    assert(find(v,v+len,orig)!=v+len);
    for(int i=0;i<len;i++)assert(!seen.count(v[i]));
    for(int i=0;i<len;i++)seen.insert(v[i]);
    sort(v,v+len);
    for(int i=0;i<len;){
        int j=i+1;while(j<len&&v[i]==v[j])j++;
        U rec[2]={v[i],(U(groups)<<16)|U(j-i)};
        file.write((char*)rec,sizeof rec);
        i=j;
    }
    groups++;marks+=len;peak=max(peak,len);restricted+=small;
}
int total=0;
void visit(Rows& r,int i){
    if(i<7){
        for(int v=i?r[i-1]:0;v<16;v++){r[i]=v;visit(r,i+1);}
        return;
    }
    for(int e=0;e<64;e++){
        bool least=true;for(int k=1;k<24;k++)if(et[k][e]<e){least=false;break;}
        if(!least)continue;
        U code=pack(r,e);
        if(canonical(r,e)!=code)continue;
        total++;
        if(!seen.count(code))group(r,e,code);
    }
}
int main(){
    init();Rows r;visit(r,0);
    file.close();
    assert(file.good() && seen.size()==total);
    assert(total==489262 && marks==560511 && groups==396944);
    cout<<"marked "<<total<<" groups "<<groups<<" incidences "<<marks<<" peak "<<peak<<" zero/five "<<restricted<<endl;
}
