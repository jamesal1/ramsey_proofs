// Supply permutation witnesses for the induction in Cover89.lean.
// This program is not trusted. Each extension is checked by Lean.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint32_t;
using L = uint64_t;
int bit(int a,int b){
    if(a>b) swap(a,b);
    return b*(b-1)/2+a;
}
struct Perm {
    U tab[4][128]{};
    L code=0;
    U apply(U g) const{
        return tab[0][g&127]|tab[1][g>>7&127]|tab[2][g>>14&127]|tab[3][g>>21];
    }
};
int main(){
    vector<U> reps={0};
    ofstream out("cover.txt");
    for(int n=1;n<=8;n++){
        array<int,8> p={0,1,2,3,4,5,6,7};
        vector<Perm> perms;
        do {
            Perm w;
            for(int j=0;j<n;j++){
                w.code|=L(p[j])<<(3*j);
                for(int i=0;i<j;i++){
                    int k=bit(p[i],p[j]);
                    for(int t=0;t<128;t++)
                        if(t>>(k%7)&1) w.tab[k/7][t]|=1u<<bit(i,j);
                }
            }
            perms.push_back(w);
        } while(next_permutation(p.begin(),p.begin()+n));
        vector<U> images, next;
        unordered_map<U,L> witness;
        for(U g:reps)for(U v=0;v<(1u<<(n-1));v++){
            U a=0;
            for(int j=1;j<n;j++){
                a|=((v>>(j-1))&1)<<bit(0,j);
                for(int i=1;i<j;i++)a|=((g>>bit(i-1,j-1))&1)<<bit(i,j);
            }
            images.push_back(a);
            witness[a]=~L(0);
        }
        vector<unsigned char> need(1u<<bit(0,n));
        for(U a:images)need[a]=1;
        for(U a:images)if(need[a]){
            L idx=next.size();
            next.push_back(a);
            for(const Perm& w:perms){
                U b=w.apply(a);
                if(need[b]){
                    need[b]=0;
                    witness[b]=(idx<<24)|w.code;
                }
            }
        }
        cerr<<n<<" "<<images.size()<<" "<<next.size()<<endl;
        for(U a:next)out<<a<<" ";
        out<<"\n";
        for(U a:images){assert(witness[a]!=~L(0));out<<witness[a]<<" ";}
        out<<"\n";
        reps=move(next);
    }
    assert(reps.size()==12346 && out.good());
}
