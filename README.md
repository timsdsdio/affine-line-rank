# The p-rank of affine lines over Z/p^k Z

**timsdsdio** · Research note · December 2026

[One-page proof](Affine-rank-proof.pdf) · [Lean statement](Audit.lean) · [Verification runs](https://github.com/timsdsdio/affine-line-rank/actions/workflows/lean.yml) · [Full paper](Line-rank.pdf) · [Reproduce](REPRODUCE.md)

Place a weight in the prime field on every point of a square grid with coordinates modulo $q=p^k$. For each primitive normal $(a,b)$ and each intercept $z$, read the sum on the line $ax+by=z$. How many independent sums do all the lines provide?

For example, at $q=8$ there are 64 points and 96 lines. Exactly **30 readings** suffice. In the directions with normals $(1,0),(1,1),(0,1),(1,2),(1,3),(2,1)$, take the first $8,7,6,4,3,2$ intercepts, respectively, starting at zero. Every other line sum is determined by these.

## The formula

A normal is primitive when at least one coordinate is a unit. Identify unit multiples. For a prime $p$ and integer $k\geq 1$, let $D=(p+1)p^{k-1}$ and define

$$
w_i = i + (p-1)\sum_{h=1}^{k-1} p^{h-1}
\left\lfloor\frac{i}{(p+1)p^{h-1}}\right\rfloor .
$$

For the line-by-point incidence matrix $A$ over this ring, the note gives

$$
\operatorname{rank}_{\mathbb F_p} A = \sum_{i=0}^{D-1}\max(0,q-w_i).
$$

For fixed $p$ this is asymptotic to $\frac{p+1}{2(p-1)}\frac{q^2}{k}$ as $k$ grows. The calculator uses integer arithmetic and needs no matrix or external packages.

```sh
python3 plane_rank.py 2 3
python3 plane_rank.py 2 9
python3 plane_rank.py 2 10
```

These commands return 30, 49152 and 175872, respectively. The inputs are the prime and the depth.

## Check the exact rank theorem

**Lean verifies the displayed rank formula for every prime and positive depth.** The [statement in Audit.lean](Audit.lean) writes out the matrix and sum in Mathlib terms. The single proof term immediately below it is the [main theorem](AffineRank.lean). The build also checks that the proof uses only `propext`, `Classical.choice` and `Quot.sound`.

The [one-page proof](Affine-rank-proof.pdf) follows the formal argument. Subtracting a translate along a line erases all sums in that direction. The key step is [`pick_kernel`](AffineRank/Projection.lean), which shows that every remaining output with a zero block in that direction can be obtained this way. Rank-nullity then counts exactly what each direction contributes.

The asymptotic estimate, the line basis and the membership test are separate results in the [five-page note](Line-rank.pdf). They are outside the Lean proof. [One-page source](Affine-rank-proof.tex) · [Paper source](lines.tex) · [Verification instructions](REPRODUCE.md#lean-verification)

## What the paper proves

- **Lemma 2** turns each direction into a polynomial curve. Two curves agree initially to an order given by the greatest common divisor of the determinant of their normals and $q$. Successive division proves exactly which coefficients add independent readings, even for subsets of directions.
- **Theorem 1 and Corollary 3** give the count and a basis made from actual lines. The intercepts for each selected direction can start anywhere and advance by any unit step.
- **Theorem 4** characterizes which functions belong to the span of the lines by independent tests on binomial coefficients. It also gives the dimension of the part of this span below each degree cutoff.

[A second derivation](INTERPOLATION.md) works in a common coordinate over a quadratic extension. It explains how the count relates to Newton interpolation.

## Computational evidence

| Ring size | Rows | Columns | Observed rank | How it was measured |
| ---: | ---: | ---: | ---: | --- |
| 81 | 8,748 | 6,561 | 1,782 | [Direct ternary elimination](ternary.csv) |
| 243 | 78,732 | 59,049 | 13,122 | [Direct ternary elimination](ternary.csv) |
| 256 | 98,304 | 65,536 | 13,824 | [CPU](binary.csv), [GPU](gpu/rtx4090.txt) and translation orbits |
| 512 | 393,216 | 262,144 | 49,152 | [Full matrix on the GPU](gpu/README.md) and translation orbits |
| 1,024 | 1,572,864 | 1,048,576 | 175,872 | [All 6,656 translation representatives](orbit/orbit_all.csv) |

The full binary matrix at 512 takes 12 GiB packed. An RTX 4090 built it, checked every row against its line equation, eliminated all columns and tested for a zero residual in 39.829 seconds in one run. At 1,024 the packed matrix would occupy 192 GiB. A [separate CPU computation](orbit/orbit.md) covers the same row space by vertical translations. Both programs compute rank without consulting the formula.

Run `python3 verify_results.py` to compare saved measurements with the formula. The [reproduction guide](REPRODUCE.md) covers rerunning the measurements and the smaller exhaustive tests.

## Higher Smith layers

[All-depth draft](smith/duality/Affine-Smith-duality.pdf) · [Formula and checks](smith/duality/) · [Lean coverage](SmithProfile/) · [Earlier draft](smith/)

The rank above is the first Smith multiplicity $m_0$. How many new readings can be distinguished as the precision increases from $p$ to $p^2$, then to $p^3$, and so on? The new draft proposes a recurrence for every prime and every depth. A complementary-precision argument addresses the range left open in the earlier draft. Together with Babanskyy’s boundary identities, the recurrence would determine every $m_j$.

**Review status.** ChatGPT developed the argument. It awaits independent review. Lean proves the matrix lower bound at every precision, the reflection identities and several reductions. The full recurrence is conditional in Lean. The [audit](SmithAudit.lean) exposes its two remaining arithmetic inputs.

## Scope and prior work

[Łaba and Trainor](https://doi.org/10.5070/C65165028) discuss affine incidence rank and the recognition of hyperplane functions. [Dvir](https://arxiv.org/abs/2604.25822) gives bounds in general dimension. Babanskyy’s preprints at [depth two](https://aixiv.online/abs/2609.03276) and [depth three](https://aixiv.online/abs/2609.03277) give more detailed Smith information at those depths. Section 5 of the note explains the relation to earlier interpolation and ordering techniques.

This argument concerns the affine plane and rank modulo $p$. Higher dimensions, integral Smith factors and the sufficiency of a specific family of fan tests require separate arguments. No priority claim is made. The note has not undergone external peer review.

## Provenance

This question arose from studying how much information families of linear observations recover. OpenAI’s ChatGPT carried out much of the mathematical development, including derivation of the formula and proofs. It also wrote the Lean formalization, wrote and ran the verification programs, searched the literature, and drafted and revised the note. Finite checks support the argument. The rank proof does not depend on them.
