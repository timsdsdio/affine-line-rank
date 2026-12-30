// Exact rank of the affine line incidence matrix modulo two, q = 2^k.
// g++ -std=c++17 -O3 -march=native orbit_rank.cpp -o orbit_rank
// ./orbit_rank [largest_q] [--all]     (defaults to 1024, with shear shortcut)
// Uses only line supports and elementary operations. No predicted ranks.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <utility>
#include <vector>

using Word = std::uint64_t;
using Row = std::vector<Word>;

class Plane {
    const unsigned q, width, length;
    Row row;
    std::vector<Row> pivot;

    // Each row is in (F2[t]/t^q)^q. A block holds all x at one t-degree.
    // Order positions by degree, then x. Store at most one pivot per x,
    // omitting its initial zero blocks. The vector size records the degree.
    void reduce() {
        unsigned pos = 0;
        for (;;) {
            while (pos < length && !row[pos]) ++pos;
            if (pos == length) return;
            unsigned column = pos % width;
            unsigned x = 64 * column + __builtin_ctzll(row[pos]);
            unsigned base = pos - column;
            Row &p = pivot[x];
            if (length - base > p.size()) {
                // The incoming row starts earlier. Keep it and continue with
                // the displaced row. Only the suffix starting at base is live.
                Row old = std::move(p);
                p.assign(row.begin() + base, row.end());
                if (old.empty()) return;
                base = length - old.size();
                pos = base + column;
                std::copy(old.begin(), old.end(), row.begin() + base);
            }
            // Align leading blocks, i.e. multiply p by the required power
            // of t, truncating at t^q. This cancels the leading bit.
            Word * __restrict dst = row.data() + base;
            const Word * __restrict src = p.data();
            for (unsigned i = column; i < length - base; ++i) dst[i] ^= src[i];
        }
    }

    void line(unsigned slope, unsigned z, bool second) {
        ++representatives;
        std::fill(row.begin(), row.end(), 0);
        for (unsigned j = 0; j < q; ++j) {
            unsigned x = j, y = (z - slope * j) & (q - 1);
            if (second) std::swap(x, y);
            // At x, encode a point (x,y) by (1+t)^y. Its nonzero
            // coefficients are the binary submasks of y, including 0.
            for (unsigned d = y;; d = (d - 1) & y) {
                row[d * width + x / 64] ^= Word(1) << (x % 64);
                if (d == 0) break;
            }
        }
        reduce();
    }

public:
    unsigned representatives = 0;
    explicit Plane(unsigned side) : q(side), width((q + 63) / 64),
        length(width * q), row(length), pivot(q) {}

    // The nonzero t-shifts of a pivot of degree d are independent, with
    // leading positions (d,x), ..., (q-1,x), distinct across all pivots.
    unsigned rank() const {
        unsigned total = 0;
        for (const Row &p : pivot) total += p.size() / width;
        return total;
    }

    void run(bool all) {
        // Translation in y multiplies by 1+t. This generates the same
        // linear span as shifts by t, since t = (1+t)+1. For ax+by=z
        // it suffices to supply one z per residue modulo gcd(b,q).
        for (unsigned a = 0; a < q; ++a) {
            unsigned before = rank();
            line(a, 0, false);                   // ax+y=z
            // (x,y) -> (x,y-x) advances these directions by one.
            if (!all && rank() == before) break;
        }
        for (unsigned b = 0; b < q; b += 2) {
            unsigned before = rank();
            for (unsigned z = 0; z < std::gcd(b, q); ++z)
                line(b, z, true);                // x+by=z
            // (x,y) -> (x-2y,y) advances these directions by two and
            // permutes the first chart since 1+2a is odd. In either chart
            // a dependent direction therefore proves invariance under the
            // corresponding shear, so all later directions are redundant.
            if (!all && rank() == before) break;
        }
    }
};

int main(int argc, char **argv) {
    char *end = nullptr;
    long limit = argc > 1 ? std::strtol(argv[1], &end, 10) : 1024;
    bool all = argc == 3 && std::strcmp(argv[2], "--all") == 0;
    if ((end && *end) || limit < 2 || limit > 4096 || (limit & (limit - 1))
        || (argc > 2 && !all)) {
        std::fprintf(stderr, "usage: %s [power_of_two_from_2_to_4096] [--all]\n", argv[0]);
        return EXIT_FAILURE;
    }
    std::puts("q,rows,columns,representatives,observed");
    for (unsigned q = 2; q <= limit; q *= 2) {
        Plane plane(q);
        plane.run(all);
        std::printf("%u,%u,%u,%u,%u\n", q, 3 * q * q / 2, q * q,
                    plane.representatives, plane.rank());
        std::fflush(stdout);
    }
}
