// Binary p-primary incidence Smith profiles. No formula is used.
// c++ -O3 -std=c++17 -march=native -mprefer-vector-width=512 -fopenmp binary.cpp -o binary
// OMP_NUM_THREADS=6 ./binary        (q=128)
// ./binary 6                       (q=64)
// Pass the optional number of layers 1..2*k as a second positional argument.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <string>
using Word = std::uint16_t;
using Rows = std::vector<Word*>;
using Clock = std::chrono::steady_clock;
const auto start = Clock::now();
constexpr int batch=48;

// Record each column swap so that operations can be replayed on independent
// rows, with no need to synchronize threads after individual pivots.
struct Pivot { Word* row; int col, other; };
void reduce(Word* __restrict__ a, const Pivot* pivs, int count, int n) {
    for(int u=0;u<count;u++){
        const int c = pivs[u].col;
        std::swap(a[c],a[pivs[u].other]);
        const Word t = a[c];
        if(!t)continue;
        const Word* __restrict__ b = pivs[u].row;
        // Unsigned wraparound reduces each operation modulo 2^16.
        for (int j=c;j<n;j++) a[j] = Word(a[j] - unsigned(t)*b[j]);
    }
}

int stage(Rows& rows, int rank, int n) {
    int m=rows.size(), pos=rank;
    std::vector<int> done(m,0);
    while(pos<m && rank<n) {
        Pivot pivs[batch];
        int b=0;
        // After advancing pos, any skipped row holds only even values.
        // Further subtractions by even coefficients keep it even.
        for(;pos<m && b<batch && rank+b<n;pos++){
            Word* a=rows[pos];
            reduce(a,pivs,b,n);
            done[pos]=b;
            int c=rank+b;
            int v=c;
            for(;v<n && !(a[v]&1);v++){}
            if(v==n)continue;
            std::swap(a[c],a[v]);
            Word inv=1;
            for(int h=0;h<4;h++)inv=Word(unsigned(inv)*(2u-unsigned(inv)*a[c]));
            for(int j=c;j<n;j++)a[j]=Word(unsigned(a[j])*inv);
            if(a[c]!=1)throw std::logic_error("bad inverse");
            pivs[b]={a,c,v};
            std::swap(rows[rank+b],rows[pos]);
            std::swap(done[rank+b],done[pos]);
            b++;
        }
        #pragma omp parallel for schedule(static)
        for(int i=rank+b;i<m;i++){
            reduce(rows[i],pivs+done[i],b-done[i],n);
            done[i]=0;
        }
        rank+=b;
        if(rank%768<b) std::cerr<<"rank "<<rank<<"  t="<<std::chrono::duration<double>(Clock::now()-start).count()<<" s\n";
    }
    for(int i=rank;i<m;i++)for(int j=rank;j<n;j++){
        if(rows[i][j]&1)throw std::logic_error("odd residual");
        rows[i][j]>>=1;
    }
    return rank;
}

int main(int argc,char** argv) {
    int k = argc>1 ? std::stoi(argv[1]) : 7;
    if(k<1 || k>7)throw std::invalid_argument("depth must be 1..7");
    int layers=argc>2 ? std::stoi(argv[2]) : 2*k;
    if(layers<1 || layers>2*k)throw std::invalid_argument("invalid layer count");
    int q=1<<k, n=q*q, m=(q+q/2)*q;
    std::vector<Word> block(std::size_t(m)*n);
    Rows rows(m);
    for(int d=0;d<q+q/2;d++)for(int b=0;b<q;b++){
        Word* row=rows[d*q+b]=block.data()+std::size_t(d*q+b)*n;
        int slope=d<q ? d : 2*(d-q);
        for(int t=0;t<q;t++){
            int v=(b+q-slope*t%q)%q;
            row[d<q ? v*q+t : t*q+v]=1;
        }
    }
    std::cout<<"p k q m0 m1 ... m(last)\n2 "<<k<<' '<<q<<std::flush;
    int r=0;
    for(int i=0;i<layers;i++){
        int next=stage(rows,r,n);
        std::cout<<' '<<next-r<<std::flush;
        std::cerr<<"m_"<<i<<'='<<next-r<<"  t="<<std::chrono::duration<double>(Clock::now()-start).count()<<" s\n";
        r=next;
    }
    std::cout<<std::endl;
    if(layers==2*k && r!=n)throw std::logic_error("insufficient precision");
}
