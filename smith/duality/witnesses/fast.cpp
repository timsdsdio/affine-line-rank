// Cyclic Smith witness checker adapted from case243.cpp.
// c++ -O3 -march=native -std=c++17 -fopenmp -DPRIME=3 -DDEPTH=6 fast.cpp -o check729
// OMP_NUM_THREADS=4 ./check729
// The OpenMP flag is optional. See README.md for the argument.
#include <chrono>
#include <memory>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

namespace {
constexpr int power(int a,int n) {return !n?1:a*power(a,n-1);}
constexpr int p = PRIME, k = DEPTH, q = power(p,k), D = q+q/p, M = q/p;
static_assert(M<32768 && 1LL*q*M*M < INT32_MAX && q*q < INT32_MAX);

using Vec = std::array<std::int16_t, q>; // coefficients in 1,S,...,S^(q-1)
using Matrix = std::array<Vec, q>;
using Table = std::array<int, q>;

void check(bool ok, const char *why) {
    if (!ok) throw std::logic_error(why);
}
bool zero(const Vec &a) {
    for (auto z : a) if (z) return false;
    return true;
}
int inverse(int a) {
    for (int h = 1; h < M; ++h) if (h * a % M == 1) return h;
    throw std::logic_error("not a unit");
}
void addmul(Vec &a, const Vec &b, int h) {
    for (int j = 0; j < q; ++j) a[j] = (a[j] + h * b[j]) % M;
}

// Length of the cyclic image d_i at precision p^r from (5) of the draft.
// Coarse indices beyond the number of directions have zero product.
int length(int i, int r) {
    int result = 0;
    for (int depth = k, n = q; r > 0; --r, --depth, n /= p) {
        if (i >= n + n/p) break;
        int w = i;
        for (int h = 1, a = 1; h < depth; ++h, a *= p)
            w += (p-1) * a * (i / ((p+1)*a));
        result += std::max(0, n/p + r * (n-n/p) - w);
    }
    return result;
}

Matrix choose{}; // Pascal coefficients modulo p
int order(const Vec &a) {
    // First nonzero coefficient after substituting S = 1+t modulo p.
    for (int s = 0; s < q; ++s) {
        int z = 0;
        for (int j = s; j < q; ++j) z += choose[j][s] * a[j];
        if (z % p) return s;
    }
    return q;
}

struct Solver {
    Matrix B{}, X{}; // B[j] = d_i * X[j], one vector per column
    Table val{}, row{};
    int n = 0;

    void setup(const Vec &d) {
        for (int j = 0; j < q; ++j) {
            X[j][j] = 1;
            for (int a = 0; a < q; ++a) B[j][a] = d[(a+q-j) % q];
        }
        // Column pivots in increasing order of valuation. A rejected
        // column stays divisible by the next power of p during this pass.
        for (int v = 1; v < M; v *= p) {
            for (int j = n; j < q; ++j) {
                int a = 0;
                while (a < q && B[j][a] % (v*p) == 0) ++a;
                if (a == q) continue;
                check(B[j][a] % v == 0, "bad pivot order");
                std::swap(B[n], B[j]);
                std::swap(X[n], X[j]);
                row[n] = a;
                val[n] = v;
                int h = inverse(B[n][a] / v);
                for (int u = 0; u < q; ++u) {
                    B[n][u] = B[n][u] * h % M;
                    X[n][u] = X[n][u] * h % M;
                }
                for (int b = n+1; b < q; ++b) {
                    check(B[b][a] % v == 0, "pivot does not divide entry");
                    int c = ((M - B[b][a]) % M) / v;
                    if (c) {
                        addmul(B[b], B[n], c);
                        addmul(X[b], X[n], c);
                    }
                }
                ++n;
            }
        }
        for (int j = n; j < q; ++j) {
            val[j] = M;
            check(zero(B[j]), "nonzero tail");
        }
    }
    int count(int m) const {
        int s = 0;
        while (s < q && val[s] < m) ++s;
        return s;
    }
    Vec generator(int s, int m) const {
        for (int j = s; j < q; ++j) {
            int h = 0;
            for (int u = s; u < q; ++u) h += X[j][u] * choose[u][s];
            if (h % p) {
                check(order(X[j]) == s, "wrong generator order");
                Vec g{};
                addmul(g, X[j], M/m);
                return g;
            }
        }
        throw std::logic_error("no generator");
    }
    // Find g with d_i g = -R. The caller recomputes the product
    // directly, independently of the pivot data used in this search.
    Vec solve(Vec R, int m) const {
        Vec g{};
        for (int j = 0; j < n; ++j) {
            int z = R[row[j]];
            if (!z) continue;
            check(z % (val[j]*(M/m)) == 0, "incompatible pivot");
            int c = (M-z) / val[j];
            addmul(R, B[j], c);
            addmul(g, X[j], c);
        }
        check(zero(R), "unsolved residual");
        return g;
    }
};

// Finite Fourier transforms at exact q-th roots in two auxiliary fields.
// Coefficients of the cyclic products are represented by centered residues.
// Even D products summed without reduction admit exact signed reconstruction.
using LL = std::int64_t;
constexpr int A = p == 3 ? 156007 : 125441;
constexpr int B = p == 3 ? 158923 : 133121;
constexpr int period = p == 3 ? 729 : 512;
constexpr int powmod(int a, int n, int m){
    LL y = 1;
    while(n){
        if(n&1) y=y*a%m;
        a=LL(a)*a%m;
        n>>=1;
    }
    return y;
}
constexpr bool prime(int x){
    for(int j=2;j*j<=x;++j) if(x%j==0) return false;
    return x>=2;
}
static_assert(prime(A) && prime(B) && A<B && (p==2 || p==3));
static_assert(k>=2 && period%q==0);
static_assert(2LL*D*q*(M/2)*(M/2)<LL(A)*B);
static_assert(LL(B)*B*D<INT64_MAX);

using Transform = std::array<int,q>;
using Acc = std::array<LL,q>;
struct Pair { Transform f,g; };
struct Batch { Acc f,g; };

template<int N,int base> struct Fourier {
    static constexpr int w=powmod(base,period/q,N);
    static_assert(powmod(w,q,N)==1 && powmod(w,q/p,N)!=1);
    static constexpr int third=powmod(w,q/p,N);
    Transform w1{},w2{};
    Fourier(){
        for(int i=0;i<q;++i){
            w1[i]=powmod(w,i,N);
            w2[i]=powmod(w,2*i,N);
        }
    }
    template<int stride> void forward(int *out,const int *in) const {
        if constexpr(stride==q){
            out[0]=*in;
        }else if constexpr(p==2){
            constexpr int s=q/(2*stride);
            forward<2*stride>(out,in);
            forward<2*stride>(out+s,in+stride);
            for(int j=0;j<s;++j){
                int a=out[j];
                int b=LL(out[j+s])*w1[j*stride]%N;
                out[j]=(a+b)%N;
                out[j+s]=(a+N-b)%N;
            }
        }else{
            constexpr int s=q/(3*stride);
            forward<3*stride>(out,in);
            forward<3*stride>(out+s,in+stride);
            forward<3*stride>(out+2*s,in+2*stride);
            for(int j=0;j<s;++j){
                int a=out[j];
                int b=LL(out[j+s])*w1[j*stride]%N;
                int c=LL(out[j+2*s])*w2[j*stride]%N;
                int u=LL(third)*(b+N-c)%N;
                out[j]=(a+b+c)%N;
                out[j+s]=(a+N+u-c)%N;
                out[j+2*s]=(a+2*N-u-b)%N;
            }
        }
    }
    void transform(Transform &out,const Vec &in) const {
        Transform x;
        for(int j=0;j<q;j++) x[j]=in[j]+(in[j]>M/2 ? N-M : 0);
        forward<1>(out.data(),x.data());
    }
    void back(Transform &out,const Acc &in) const {
        Transform x;
        for(int j=0;j<q;++j)x[(q-j)%q]=in[j]%N;
        forward<1>(out.data(),x.data());
        constexpr int inv=powmod(q,N-2,N);
        for(int j=0;j<q;++j) out[j]=LL(out[j])*inv%N;
    }
};
const Fourier<A,p==3?60:287> fa;
const Fourier<B,p==3?160:348> fb;
void transform(Pair &out,const Vec &in) {
    fa.transform(out.f,in);
    fb.transform(out.g,in);
}
Vec recover(const Batch &in){
    Pair out;
    fa.back(out.f,in.f); fb.back(out.g,in.g);
    Vec result;
    constexpr int inv=powmod(A,B-2,B);
    for(int j=0;j<q;++j){
        LL n=out.f[j]+(LL(inv)*(out.g[j]+B-out.f[j])%B)*A;
        if(2*n>LL(A)*B) n-=LL(A)*B;
        result[j]=(n%M+M)%M;
    }
    return result;
}
std::array<Transform,q> indices;
void add(Batch &r,const Pair &t,const Pair &g,int step){
    if(step==1){
        for(int x=0;x<q;++x) r.f[x]+=LL(t.f[x])*g.f[x];
        for(int x=0;x<q;++x) r.g[x]+=LL(t.g[x])*g.g[x];
    }else{
        const auto &u=indices[step];
        for(int x=0;x<q;++x) r.f[x]+=LL(t.f[x])*g.f[u[x]];
        for(int x=0;x<q;++x) r.g[x]+=LL(t.g[x])*g.g[u[x]];
    }
}

struct Normal { int a, b; };
std::array<Normal, D> v;
std::array<Vec,D> diagonal;
std::unique_ptr<Pair[]> P[D]; // P[j][a-j-1] for a>j
int ann[D][D];
std::unique_ptr<Solver> sol[D];
int factor(const Vec &x){
    int e=M;
    for(int b:x) while(b%e!=0) e/=p;
    return e;
}
void prepare() {
    for(int h=0;h<q;++h) for(int j=0;j<q;++j) indices[h][j]=h*j%q;
    for (int j = 0; j < q; ++j) {
        choose[j][0] = 1;
        for (int h = 1; h <= j; ++h)
            choose[j][h] = (choose[j-1][h-1] + choose[j-1][h]) % p;
    }
    for (int i = 0; i < D; ++i) {
        int s = i % (p+1), m = i / (p+1);
        v[i] = s < p ? Normal{1, p*m+s} : Normal{p*m, 1};
        if(length(i,k-1)) P[i].reset(new Pair[D-i-1]);
    }
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<D;++i){
        Vec a{};
        a[0] = 1;
        for (int j = 0; j < i; ++j) {
            ann[j][i]=M/factor(a);
            if(ann[j][i]>1){
                check(bool(P[j]),"nonzero off-diagonal with zero predicted diagonal");
                transform(P[j][i-j-1],a);
            }
            int d = (v[j].a*v[i].b - v[j].b*v[i].a + q*q) % q;
            check(d != 0, "repeated branch");
            auto old = a;
            for (int u = 0; u < q; ++u)
                a[u] = (M + old[(u+q-d)%q] - old[u]) % M;
        }
        diagonal[i] = a;
        if(!zero(a)){
            sol[i].reset(new Solver());
            sol[i]->setup(a);
        }
        for(int r=1,m=p;m<=M;++r,m*=p)
            check((sol[i]?sol[i]->count(m):0)==length(i,r)-length(i,r-1),"cyclic count disagrees with (5)");
    }
}
// R(S) += g(S^step) T(S) modulo S^q-1 and M. The auxiliary sums
// have at most q products bounded by (M-1)^2 each, well within int32.
void combine(Vec &R, const Vec &T, const Vec &g, int step) {
    if (zero(T)) return;
    std::array<std::int32_t, 2*q> acc{};
    for (int j = 0, u = 0; j < q; ++j, u = (u+step) % q) {
        if (g[j] == 0) continue;
        int a = g[j];
        for (int x = 0; x < q; ++x) acc[x+u] += a * T[x];
    }
    for (int x = 0; x < q; ++x) R[x] = (R[x] + acc[x] + acc[x+q]) % M;
}

void witness(int i, int r, int m) {
    int s = length(i, r) - length(i, r-1);
    if (s == q) return;
    Vec initial{};
    if(sol[i]) initial=sol[i]->generator(s,m);
    else {check(s==0,"bad order"); initial[0]=M/m;}
    if(factor(diagonal[i])>=m){
        check(s==0,"zero diagonal at precision m with nonzero predicted count");
        for(int a=i+1;a<D;++a) check(ann[i][a]<=M/m,"nonzero off diagonal after vanishing diagonal");
        return;
    }
    std::unique_ptr<Batch[]> R(new Batch[D]());
    bool active[D]{};
    for (int j = i; j < D; ++j) {
        if (i != j && !active[j]) continue;
        Vec rem=recover(R[j]);
        if(i!=j && zero(rem))continue;
        check(bool(sol[j]), "nonzero residual with zero diagonal");
        Vec g = (i == j) ? initial : sol[j]->solve(rem, m);
        int e=factor(g);
        check(e >= M/m, "witness coefficient not divisible");
        combine(rem, diagonal[j], g, 1);
        check(zero(rem), "witness has a nonzero branch");
        Pair freq;
        transform(freq,g);
        for (int a = j+1; a < D; ++a){
            if(e>=ann[j][a])continue;
            active[a]=true;
            add(R[a],P[j][a-j-1],freq,v[j].a == 1 ? v[a].a : v[a].b);
        }
    }
}
} // namespace

int main() {
    auto start = std::chrono::steady_clock::now();
    auto timer = [&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
    prepare();
    std::cerr<<"Setup complete at "<<timer()<<" s\n";
    for (int r = k-1; r >= 1; --r) {
        #pragma omp parallel for schedule(dynamic)
        for (int i = 0; i < D; ++i){
            witness(i, r, power(p,r));
            if(i%20==0) std::cerr<<"r "<<r<<" i "<<i<<" done at "<<timer()<<" s\n";
        }
        std::cout<<"Verified all "<<D<<" directions at r="<<r<<std::endl;
    }
    std::cerr<<"Witnesses complete at "<<timer()<<" s\n";
    int old = 0, last_cumulative = 0;
    for (int r = 1, m = p; m <= M; ++r, m *= p) {
        int total = 0;
        for (int i = 0; i < D; ++i) total += length(i, r);
        int cumulative = total - old;
        std::cout << "mod " << m << "  length " << total
                  << "  cumulative " << cumulative << "  m_" << r-1
                  << " = " << cumulative-last_cumulative << '\n';
        last_cumulative = cumulative;
        old = total;
    }
    return 0;
}
