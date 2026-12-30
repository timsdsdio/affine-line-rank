// Cyclic Smith witness checker adapted from case243.cpp.
// c++ -O3 -march=native -std=c++17 -fopenmp -DPRIME=2 -DDEPTH=8 check.cpp -o check256
// OMP_NUM_THREADS=4 ./check256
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

struct Normal { int a, b; };
std::array<Normal, D> v;
std::unique_ptr<std::array<Vec,D>[]> P(new std::array<Vec,D>[D]); // P[j][a] is the j-factor product on branch a
std::unique_ptr<Solver[]> sol(new Solver[D]);
void prepare() {
    for (int j = 0; j < q; ++j) {
        choose[j][0] = 1;
        for (int h = 1; h <= j; ++h)
            choose[j][h] = (choose[j-1][h-1] + choose[j-1][h]) % p;
    }
    for (int i = 0; i < D; ++i) {
        int s = i % (p+1), m = i / (p+1);
        v[i] = s < p ? Normal{1, p*m+s} : Normal{p*m, 1};
        Vec a{};
        a[0] = 1;
        for (int j = 0; j < i; ++j) {
            P[j][i] = a;
            int d = (v[j].a*v[i].b - v[j].b*v[i].a + q*q) % q;
            check(d != 0, "repeated branch");
            auto old = a;
            for (int u = 0; u < q; ++u)
                a[u] = (M + old[(u+q-d)%q] - old[u]) % M;
        }
        P[i][i] = a;
    }
    #pragma omp parallel for schedule(dynamic)
    for (int i = 0; i < D; ++i) sol[i].setup(P[i][i]);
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
    check(sol[i].count(m) == s, "cyclic count disagrees with (5)");
    if (s == q) return;
    Vec initial = sol[i].generator(s, m);
    Vec R[D]{};
    for (int j = i; j < D; ++j) {
        if (i != j && zero(R[j])) continue;
        Vec g = (i == j) ? initial : sol[j].solve(R[j], m);
        for (int x : g) check(x % (M/m) == 0, "witness coefficient not divisible");
        for (int a = j; a < D; ++a)
            combine(R[a], P[j][a], g, v[j].a == 1 ? v[a].a : v[a].b);
        check(zero(R[j]), "witness has a nonzero branch");
    }
    for (const auto &block : R) check(zero(block), "nonzero final output");
}
} // namespace

int main() {
    auto start = std::chrono::steady_clock::now();
    auto timer = [&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
    prepare();
    std::cerr<<"Setup complete at "<<timer()<<" s\n";

    #pragma omp parallel for schedule(dynamic)
    for (int i = 0; i < D; ++i){
        for (int r = 1, m = p; m <= M; ++r, m *= p) witness(i, r, m);
        if(i%20==0) std::cerr<<i<<" done at "<<timer()<<" s\n";
    }
    std::cerr<<"Witnesses complete at "<<timer()<<" s\n";

    std::cout << "Verified all "<<D<<" directions at each of "<<k-1<<" precisions.\n";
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
}
