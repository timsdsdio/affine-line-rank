// Direct p-primary Smith profile for the full point-line incidence matrix.
// c++ -O3 -std=c++17 smith.cpp -o smith   (optional: -march=native)
// ./smith          runs the small cases
// ./smith --large  includes q=64 and q=81
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <string>
using std::vector;
using Word=std::uint16_t;
using Row = vector<Word>;
using Rows=vector<Row>;

template<int M,int P>
int stage(Rows& rows,int rank,int n){
    // Active rows and columns both start at rank; earlier pivots are frozen.
    const int height = int(rows.size());
    for(;rank<n;rank++){
        int v=rank,j=rank;
        for(;v<height;v++){
            for(j=rank;j<n && rows[v][j]%P==0;j++){}
            if(j<n) break;
        }
        if(v==height)break;
        rows[v].swap(rows[rank]);
        if(rank!=j)for(int i=rank;i<height;i++)std::swap(rows[i][rank],rows[i][j]);
        Word* pivot=rows[rank].data();
        unsigned inv=1;
        while(inv<M&&inv*pivot[rank]%M!=1)++inv;
        if(inv==M)throw std::logic_error("non-unit pivot");
        for(int l=rank;l<n;l++)pivot[l]=inv*pivot[l]%M;
        for(int i=rank+1;i<height;i++){
            Word *dst=rows[i].data();
            if(dst[rank]==0)continue;
            const unsigned coeff=M-dst[rank];
            dst[rank]=0;
            for(int l=rank+1;l<n;l++)dst[l]=(dst[l]+coeff*pivot[l])%M;
        }
    }
    // The remaining active block is now divisible by P. Dividing the entries
    // by P discards one p-adic digit of precision as well as valuation.
    for(int i=rank;i<height;i++)for(int j=rank;j<n;j++){
        if(rows[i][j]%P)throw std::logic_error("residual not divisible by p");
        rows[i][j]/=P;
    }
    return rank;
}

template<int M,int P>
void layers(Rows& rows,int r,int n,vector<int>& mult){
    int r2=stage<M,P>(rows,r,n);
    mult.push_back(r2-r);
    if constexpr(M>P)layers<M/P,P>(rows,r2,n,mult);
    else if(r2!=n)throw std::logic_error("insufficient precision");
}

template<int P,int K>
void run(){
    constexpr int q=[](){int t=1;for(int i=0;i<K;i++)t*=P;return t;}();
    constexpr int n=q*q;
    static_assert(n<=65535);
    Rows a((q+q/P)*q, Row(n,0));
    for(int d=0;d<q+q/P;d++)for(int b=0;b<q;b++){
        Row& row=a[d*q+b];
        int slope=d<q ? d : P*(d-q);
        for(int t=0;t<q;t++){
            int v=(b+q-slope*t%q)%q;
            // x+dy=b in the first chart or P(d-q)x+y=b in the second.
            int index=d<q ? v*q+t : t*q+v;
            row[index]=1;
        }
    }
    vector<int> mult;
    layers<n,P>(a,0,n,mult);
    std::cout<<P<<" "<<K<<" "<<q;
    for(int s:mult)std::cout<<" "<<s;
    std::cout<<std::endl;
}
int main(int argc,char** argv){
    if(argc>2||(argc==2&&std::string(argv[1])!="--large")){
        std::cerr<<"usage: ./smith [--large]\n";return 2;
    }
    std::cout<<"p k q m0 m1 ... m(2k-1)\n";
    run<2,1>();run<2,2>();run<2,3>();run<2,4>();run<2,5>();
    run<3,1>();run<3,2>();run<3,3>();
    run<5,1>();run<5,2>();run<7,1>();run<7,2>();
    if(argc==2){run<2,6>();run<3,4>();}
}
