# Smith layers of affine line sums

> **Earlier draft.** The [new all-depth draft](duality/) addresses the cases left open here. See the [PDF](duality/Affine-Smith-duality.pdf) and [scope of the Lean verification](../SmithProfile/). The text below describes the earlier argument.

[Read the draft](Affine-Smith-profile.pdf) or inspect the [LaTeX source](affine-smith.tex). This directory includes the exact-integer evaluator, direct matrix programs and recorded numerical checks. The draft awaits independent review.

## What the formulas say

On the plane over Z/(p^k), count nonzero Smith entries of valuation exactly j as m_j(k). Let Λ_r(k) be the base-p logarithm of the number of different line-sum outputs modulo p^r. Each Smith entry of valuation j contributes max(0,r−j) to Λ_r. Second differences recover the multiplicities.

For 1 ≤ r < k the proposed recursion is

    Λ_r(k) = R_k(Q + r e) + Λ_(r−1)(k−1)

where Q = p^(k−1), e = p^k − Q and R_k is defined on page 1. In the draft, the proof covers p(k−r) ≥ k−1 and gives a lower bound after unrolling anywhere in the remaining range. Equation (3) uses the transfer and total valuation from Babanskyy's depth-three paper for r ≥ k. Applying the recursion itself at r = k can give an incorrect result.

The proof covers the entire profile for k ≤ p+1 and the individual lower layers through floor((p−1)(k−1)/p) beyond that. The Python finite calculation at p=2, k=4 completes the m₂ result at every depth. For m₃ the only pair outside the written argument and the recorded matrix checks combined is p=3, k=5. At that pair the bound is 9,348 and equality remains a prediction. See page 10.

## Evaluate and check

Use Python 3.9 or later. The scripts have no external dependencies.

```sh
python3 smith_profile.py 2 7
python3 triangle.py 2 7 3
python3 smith_profile.py 3 5 --lengths
python3 smith_profile.py 3 5 --index 3
python3 case16.py
python3 check_profile.py
```

The CLI labels multiplicities by the basis for the count. A single-index query sends the label to standard error and the number to standard output. The evaluator uses exact integers. Each cutoff R_k is computed by binary search and summing floors over full and partial blocks. No line matrix is allocated for a formula evaluation.

- triangle.py evaluates the unrolled sum in equation (2) by enumerating the actual weights. It displays the separate contributions from each smaller board. The verifier checks every applicable index in the direct data against this second implementation.
- case16.py builds the 384 by 256 binary depth-four matrix and eliminates it at moduli 8, 4 and 2. The pivot counts are 96, 30 and 36. This is the finite case used for m₂.
- check_profile.py compares the evaluator to all rows in full.txt. It also compares the depth-two and depth-three polynomials for all 168 primes up to 1,000 and the two earlier explicit sums at 41 parameter pairs. Only the rows in full.txt came from direct full matrix elimination.
- comparison.txt contains the expected verifier output. The finite checks do not prove the conjecture.

## Rebuild the direct evidence

Use a C++17 compiler. The first command sequence checks 14 boards through side 81. Omitting --large leaves the 12 smaller cases.

```sh
c++ -O3 -std=c++17 -march=native smith.cpp -o smith
./smith --large > fresh.txt
python3 check_profile.py fresh.txt
```

For side 128 the separate binary program uses about 768 MiB for its matrix. See binary.md for the batched elimination proof and compiler options. The same program also handles smaller binary cases. The following additional steps reproduce the full set.

```sh
c++ -O3 -std=c++17 -march=native -fopenmp binary.cpp -o binary
OMP_NUM_THREADS=6 ./binary 7 > fresh128.txt
tail -1 fresh128.txt >> fresh.txt
python3 check_profile.py fresh.txt
diff -u full.txt fresh.txt
```

The direct programs construct the rows from the equations of the lines. Unit pivots at stage i give m_i. The residual block is divisible by p and is divided by p before the next stage. The total number of pivots is checked against the column count. Neither program uses the proposed formula.

## Manuscript

Compile the standalone source twice with pdfLaTeX to produce a copy with ordinary page numbers. The accompanying PDF adds running headers and bookmarks.

```sh
pdflatex -halt-on-error affine-smith.tex
pdflatex -halt-on-error affine-smith.tex
```

See the final page for provenance and the exact inputs from the earlier literature. This is an AI-developed working draft. No independent review, Lean certification or claim of priority is implied.

- [Cyclic difference argument](https://github.com/timsdsdio/affine-line-rank)
- [O. Babanskyy, depth two, Theorem 7.1](https://aixiv.online/abs/2609.03276)
- [O. Babanskyy, depth three, Theorems 2.3, 2.4, 9.1](https://aixiv.online/abs/2609.03277)
