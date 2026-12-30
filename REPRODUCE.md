# Reproduce the calculations

Run these commands from the repository root. The PDF contains the proof. Each elimination program determines a rank using incidences, independently of the formula. The comparison script checks saved outputs. It does not rerun expensive calculations.

## Portable checks

Python 3.9 or later with the standard library is sufficient for these commands. The recorded CPU runs used Python 3.12.16 and GCC 14.2.0.

```sh
python3 verify_results.py
python3 verify.py > actual.txt
diff -u checks.txt actual.txt
python3 check_membership.py > actual-membership.txt
diff -u membership.txt actual-membership.txt
```

Run Python without `-O`. The diff commands should produce no output.

- **plane_rank.py** evaluates Theorem 1 using integer arithmetic. A binary search finds the first index n with cost at least q. For n = bd + r and 0 ≤ r < d, the sum of floor(i/d) over 0 ≤ i < n is d b(b−1)/2 + br. This lets the program sum a whole level at once. It checks primality by trial division, suited to modest primes.
- **verify.py** builds the original 0–1 rows for twelve ring sizes. It checks every direction subset and every common cutoff at q = 4 and 8, including the empty subset. It samples subsets at 9 and 16. It also checks one seeded choice of cyclic row basis per subset at full depth. The truncated readings in Lemma 2 use binomial coefficients. The basis check in Corollary 3 uses individual lines.
- The same script compares the depth-two and depth-three unit multiplicities in references 1 and 2 with the floor sum for all primes below 100. It cross-checks the calculator by direct summation.
- **check_membership.py** builds generalized polynomial evaluation rows and incidence rows in point coordinates. It checks their intersection dimensions at all 47 degree cutoffs in seven rings, the finite-difference dual pairing, and the vanishing and independence of all the proposed tests. The script calls the degree cutoff t, denoted s in Section 4.

## Binary rank by translation orbits

Use a C++17 compiler with GCC or Clang builtins. The [algorithm and proof](orbit/orbit.md) explain the reduction from every line to representatives under vertical translation. The first run uses a shear to skip provably redundant directions. The second run visits every direction and takes longer.

```sh
g++ -O3 -march=native -std=c++17 orbit/orbit_rank.cpp -o orbit/orbit_rank
./orbit/orbit_rank 1024 > actual-orbit.csv
diff -u orbit/orbit.csv actual-orbit.csv
./orbit/orbit_rank 1024 --all > actual-all.csv
diff -u orbit/orbit_all.csv actual-all.csv
```

## Direct elimination

The [CUDA program](gpu/README.md) builds the full binary matrix. With a compatible CUDA 12 environment and sufficient VRAM, run

```sh
python gpu/direct.py 8 16 32 64 128 256 512 > actual-gpu.txt
python verify_results.py actual-gpu.txt
```

The original CPU implementation processes the same binary rows one at a time through 256. The ternary program keeps two disjoint bit planes for entries +1 and −1. The longest CPU checks can take minutes. Omit `--extended` to stop the ternary run at 81.

```sh
cc -O3 -march=native -std=c11 rank_binary.c -o rank_binary
./rank_binary > actual-binary.csv
diff -u binary.csv actual-binary.csv
g++ -O3 -march=native -std=c++17 rank_ternary.cpp -o rank_ternary
./rank_ternary --extended > actual-ternary.csv
diff -u ternary.csv actual-ternary.csv
```

## Rebuild the note

Use pdfLaTeX with Latin Modern, AMS fonts and the packages in the preamble. Running twice resolves equation references.

```sh
pdflatex -halt-on-error lines.tex
pdflatex -halt-on-error lines.tex
```

The output is `lines.pdf`. The copy in the repository is named `Line-rank.pdf`. PDF metadata and line breaks can differ between TeX installations.
