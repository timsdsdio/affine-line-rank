# What Lean checks in the Smith draft

[Draft PDF](../smith/duality/Affine-Smith-duality.pdf) · [Audit statements](../SmithAudit.lean) · [Verification script](../verify-lean.sh) · [CI runs](https://github.com/timsdsdio/affine-line-rank/actions/workflows/lean.yml)

The original [rank theorem](../Audit.lean) is formalized for all primes and positive depths. **The full Smith recurrence is a research claim with partial Lean verification.** The two statements at the top of the Smith audit show the difference.

* `lower_at_every_precision` proves (4) in cardinalities for the line matrix over $\mathbb Z/p^r\mathbb Z$, including $r=0$. The underlying proof works with any positive coefficient modulus.
* `conditional_image_count` proves the multiplicative form of (1) for $1\le r<k$ **given** `CyclicStep` and `LiftStep`. Both appear in the type of the theorem. Lean has not verified those hypotheses for the affine plane in full generality.

## How to inspect the proof

Read [Reduction.lean](Reduction.lean) first. Here `outputs` counts the range of the line matrix and `factors` multiplies the sizes of one-variable images. The theorem `equal_factors` uses induction on precision. The direct branch uses an extension of each annihilated input. The other branch combines a dual estimate with the lower bound and the induction hypothesis on the smaller board.

| File | What Lean proves | What the application still needs |
| --- | --- | --- |
| [Triangular.lean](Triangular.lean) | The literal matrix and ordered blocks have the same kernel. Projection gives the cyclic factor and an inclusion of the next image into the kernel. This proves (4). The reverse inclusion follows from `Extension`. | To use equality directly, construct a simultaneous correction on all branches as in §§4–9. |
| [Reflection.lean](Reflection.lean) | The reversed weights add to $N=ke+Q$. The cutoff sums satisfy $R_k(n)+ND/2=nD+R_k(m)$ for $n+m=N$. | No lattice assumptions enter these identities. |
| [Lift.lean](Lift.lean) | Character splitting under orthogonality assumptions, finite pairing duality, the lifting criterion, the two-family test, complementary image counts and the resulting upper bound in abstract groups. | Instantiate the pairing, character orbits, complementary subgroups, orders, kernels and test families. In particular, prove the trace estimates and the binary cancellation. |
| [Reduction.lean](Reduction.lean) | Multiply the per-direction counts, identify the complementary precision, close the two branches and deduce the recurrence. The first stage agrees with the proven rank. | Supply the two arithmetic inputs below. Relate integer Smith multiplicities to actual image sizes via `Represents`. |
| [Counting.lean](Counting.lean) | Coarse cutoff identity, second differences, triangle sums, reconstruction of the two middle entries and uniqueness at every positive depth. | Supply the recurrence and the `Boundary` data from Babanskyy, including support, rank, first moment and high transfer. Uniqueness alone does not give existence. |

### The two arithmetic inputs

1. **CyclicStep** is (5) for each actual diagonal filter, including how it reduces to the smaller board. Lean proves the product identity from these single-direction identities. The cyclotomic calculation in §3 remains a written argument.
2. **LiftStep** splits at $p(k-r)\ge k-1$. In the direct range it asks for `Extension`. In the remaining range it asks for `DualEstimate`, the order inequality obtained by substituting the affine lattice sizes in `SmithLift.count_from_dual_tests`. The passage from the abstract lemma to this concrete estimate remains open in Lean. In particular, §11’s elimination, the spanning assertion (16), and the tests in §§12–15 require review.

The conditional proof checks how these inputs fit together. It cannot certify their truth. The numerical programs and witness logs are separate from the formal argument.

## Replay

Use the pinned Lean and Mathlib versions from the repository root.

```sh
bash verify-lean.sh
```

The script builds both libraries, runs the two audits with warnings treated as errors, and invokes `leanchecker` on each library. The Smith audit checks the axiom dependencies of 54 declarations against `propext`, `Classical.choice` and `Quot.sound`. It also evaluates the two small triangle examples on page 2. These examples test the formula arithmetic only. After the initial build, `bash verify-lean.sh --offline` skips fetching the Mathlib cache.
