# The Smith profile of affine line sums

[18-page draft](Affine-Smith-duality.pdf) · [LaTeX](affine-duality.tex) · [Lean coverage](../../SmithProfile/) · [Audit](../../SmithAudit.lean) · [Offline explorer](Smith-explorer.html)

**Research draft for independent review.** ChatGPT developed the argument and the code after Oleksiy Babanskyy suggested investigating the integral obstruction at higher depth. The all-depth proof has not been independently reviewed or fully formalized. No priority claim is made.

## What changed

For the matrix $A_k$ of all primitive affine line sums on the plane over $\mathbb Z/p^k\mathbb Z$, count distinct outputs at precision $r$ by $\Lambda_r(k)=\log_p|\mathrm{im}(A_k\bmod p^r)|$. Put $Q=p^{k-1}$ and $e=p^k-Q$. Use the [same weights](../../README.md#the-formula) as for the rank and set $R_k(n)=\sum_i\max(0,n-w_i)$.

The proposed recurrence for $1\le r<k$ is

$$
\Lambda_r(k)=R_k(Q+re)+\Lambda_{r-1}(k-1),\qquad \Lambda_0(k)=0.
$$

The first value gives the rank. Second differences give the multiplicities through $m_{k-2}$. Babanskyy’s upper transfer and total valuation complete the profile. The cutoff matters. For $p=2$, $k=3$, plugging $r=3$ into the recurrence would give 118 instead of 121.

The [earlier proof](../) stopped at $p(k-r)\ge k-1$. The new argument tests the primitive image at complementary precision $(k-r)e$ and uses duality to count the allowed lifts. The key review question is whether the two families in (16) detect every obstruction to (17), including the cancellation at $p=2$.

**Lean proves (4) for the actual matrix at every precision.** It also checks the weight symmetry, an abstract duality argument and the deduction of the multiplicities under explicit hypotheses. [Reduction.lean](../../SmithProfile/Reduction.lean) shows where the one-variable calculation and the lifting estimates enter as assumptions. The full claim in (1) still depends on those written arguments.

## Where to start

Open Affine-Smith-duality.pdf for the mathematics. The source affine-duality.tex is standalone. Run pdfLaTeX twice for a plain copy. The PDF supplied here adds running headers and bookmarks. Open Smith-explorer.html in a browser to explore individual layers. It computes locally.

- Pages 1–2 state the recurrence, how second differences give the multiplicities and how the rule changes at precision k.
- Pages 3–10 adapt the direct proof from the [earlier version](https://github.com/timsdsdio/affine-line-rank/tree/988e08998756300157001b086cb8f423a11671c8/smith). Its sufficient condition is p(k−r) ≥ k−1.
- Pages 11–16 cover the remaining precisions. For review, check the lattice indices (13)–(15), the choice of J in (17), and the binary projection in (21) first.
- Page 17 combines the two counts and gives a derivation of the transfer and valuation identities from [Babanskyy, Theorems 2.3 and 2.4](https://aixiv.online/abs/2609.03277). Page 18 lists finite checks.

The supplementary two-depth calculation is unnecessary for this argument. No finite check enters the proof.

## Compute or verify a profile

Python 3.9+ with only the standard library suffices. Run from this directory.

```sh
python3 smith_profile.py 3 6 --lengths
python3 smith_profile.py 2 9 --index 7
python3 triangle.py 3 6 4
python3 check_profile.py
python3 check_runs.py
python3 check_binary.py
```

The evaluator computes each cutoff sum by binary search and floor sums. The triangle program adds the contributions one direction at a time. For side 729, the four contributions to m₄ are 54,270 + 7,938 + 1,242 + 168 = 63,618.

The three check programs do different work.

- check_profile.py compares the formula with the 15 recorded full-matrix runs in full.txt, with Babanskyy’s [depth-two](https://aixiv.online/abs/2609.03276) and [depth-three](https://aixiv.online/abs/2609.03277) formulas for all 168 primes through 1,000, and with literal rank and first-layer sums.
- check_runs.py compares the three large cyclic witness logs with the evaluator. It uses the previously checked depth-five ternary prefix when completing the side-729 tail. Recompute the smaller boards with the optional recheck below.
- check_binary.py works directly in the binary cyclotomic ring modulo 8. It checks the short Newton lifts, the paired difference of the products, and 297,740 sums at coarse depths 3–7 without a Smith profile input. See binary-sums.txt for the expected output.

## Regenerate the matrix data

Use a C++17 compiler. The side-128 run allocates about 768 MiB for the matrix and benefits from OpenMP. The following commands reproduce the data in order.

```sh
c++ -O3 -std=c++17 -march=native smith.cpp -o smith
./smith --large > direct.txt
c++ -O3 -std=c++17 -march=native -fopenmp binary.cpp -o binary
OMP_NUM_THREADS=4 ./binary 7 > direct128.txt
tail -n 1 direct128.txt >> direct.txt
diff -u full.txt direct.txt
python3 check_profile.py direct.txt
```

## Regenerate the cyclic witnesses

Read [the witness argument](witnesses/README.md) and [the side-512 and convolution notes](witnesses/README512.md) before the larger runs. The largest run needs about 4.1 GiB at five threads. Only the counts and reproducible source are included. Each execution constructs and verifies the witnesses. The logs alone are not certificates.

```sh
cd witnesses
python3 profiles.py --recheck
python3 extra512.py
```

The recheck regenerates the smaller inputs. To regenerate the large-board logs themselves, run the compilation and comparison commands in the two witness notes. The checks verify all directions through r=k−1. The higher entries use transfer and total valuation.

## Offline explorer test

With Node 18+ and Python 3 installed, run `node check_explorer.cjs`. It checks all 192 selectable profiles and their image lengths against Python, and 832 layer selections using a simulated page. Browser layout is outside this test.
