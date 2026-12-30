// Direct rank of the affine line incidence matrix over F_3 for q = 3^k.
// g++ -std=c++17 -O3 -march=native rank_ternary.cpp -o rank_ternary
// ./rank_ternary > ternary.csv
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <utility>
#include <vector>

using Word = std::uint64_t;
struct Row {
    std::vector<Word> plus, minus;
};

// Each bit position represents one coordinate. The two disjoint planes
// encode its values +1 and -1. A sum is +1 if exactly one summand is +1
// and the other zero, or if both are -1. The rule for -1 is symmetric.
static void add(unsigned count, Word * __restrict plus, Word * __restrict minus,
                const Word * __restrict a, const Word * __restrict b) {
    for (unsigned i = 0; i < count; ++i) {
        Word p = plus[i], m = minus[i];
        plus[i]  = ((p ^ a[i]) & ~(m | b[i])) | (m & b[i]);
        minus[i] = ((m ^ b[i]) & ~(p | a[i])) | (p & a[i]);
    }
}

static unsigned rank_ternary(unsigned q) {
    const unsigned n = q * q, width = (n + 63) / 64;
    std::vector<Row> pivot(n);
    std::vector<Word> plus(width), minus(width);
    unsigned rank = 0;
    for (unsigned d = 0; d < q + q / 3; ++d) {
        // First chart x + m*y = z for every m, then m*x + y = z for 3 | m.
        const unsigned m = d < q ? d : 3 * (d - q);
        for (unsigned z = 0; z < q; ++z) {
            std::fill(plus.begin(), plus.end(), 0);
            std::fill(minus.begin(), minus.end(), 0);
            for (unsigned j = 0; j < q; ++j) {
                unsigned t = (z + n - m * j) % q;
                unsigned point = d < q ? t * q + j : j * q + t;
                plus[point / 64] |= Word(1) << (point % 64);
            }
            unsigned w = 0;
            while (w < width) {
                Word support = plus[w] | minus[w];
                if (!support) {
                    ++w;
                    continue;
                }
                unsigned bit = __builtin_ctzll(support);
                bool positive = (plus[w] >> bit) & 1;
                Row &r = pivot[64 * w + bit];
                if (r.plus.empty()) {
                    // Normalize the leading entry to +1 and retain its suffix.
                    if (!positive) plus.swap(minus);
                    r.plus.assign(plus.begin() + w, plus.end());
                    r.minus.assign(minus.begin() + w, minus.end());
                    ++rank;
                    break;
                }
                // Add the pivot if the current entry is -1, else its negative.
                const Word *a = r.plus.data(), *b = r.minus.data();
                if (positive) std::swap(a, b);
                add(width - w, plus.data() + w, minus.data() + w, a, b);
            }
        }
    }
    return rank;
}

int main(int argc, char **argv) {
    const bool full = argc == 2 && std::strcmp(argv[1], "--extended") == 0;
    if (argc > 1 && !full) { std::fprintf(stderr, "usage: %s [--extended]\n", argv[0]); return 1; }
    std::puts("q,rows,columns,observed");
    for (unsigned q = 3; q <= (full ? 243u : 81u); q *= 3) {
        std::printf("%u,%u,%u,%u\n", q, (q + q / 3) * q, q * q, rank_ternary(q));
        std::fflush(stdout);
    }
}
