import AffineRank.Charts
import AffineRank.Projection

/-!
# Exact p-rank of affine line incidence over ℤ / pᵏℤ in dimension two

The matrix uses one row for each normalized primitive normal and intercept.
The theorem `AffineRank.affine_line_rank` is the exact formula in Theorem 1.
All subtraction in the formula is natural number subtraction, so each summand
is truncated at zero. The formal statement does not use the auxiliary order.
-/
noncomputable section
namespace AffineRank
open LinearMap Module

variable (p k : ℕ) [Fact p.Prime]

/-- The two disjoint charts (1,a) and (b,1) where p divides b. -/
abbrev Normal :=
  { v : Pt (p^k) // v.1 = 1 ∨ (v.2 = 1 ∧ p ∣ v.1.val) }

/-- The line-by-point incidence matrix. Compute incidence modulo p^k
and take the rank of its 0/1 entries over the prime field. -/
def incidence : Matrix (Normal p k × ZMod (p^k)) (Pt (p^k)) (ZMod p) :=
  Matrix.of fun row x =>
    if dot row.1.val x = row.2 then 1 else 0

theorem incidence_apply (f : V p (p^k)) (v : Normal p k) (z : ZMod (p^k)) :
    (incidence p k).mulVecLin f (v, z) = block p v.val f z := by
  simp [Matrix.mulVec, dotProduct, incidence, block, ite_mul]

/-- The ordered blocks and the literal incidence matrix give exactly the
same zero measurements. This avoids assuming a preferred order of the rows. -/
theorem incidence_ker (hk : 0 < k) :
    ker (incidence p k).mulVecLin = ker (B p k 0) := by
  ext f
  rw [mem_ker, mem_ker]
  constructor
  · intro hf
    funext i z
    let v := normal p (p^k) i.val
    have hv := (normal_image p k hk v).mp ⟨i, rfl⟩
    change block p v f z = 0
    rw [← incidence_apply p k f ⟨v, hv⟩ z, hf]
    rfl
  · intro hf
    funext r
    obtain ⟨v, z⟩ := r
    obtain ⟨i, hi⟩ := (normal_image p k hk v.val).mpr v.property
    rw [incidence_apply, ← hi]
    exact congrFun (congrFun hf i) z

/-- Exact formula for all primes and every positive depth. -/
theorem affine_line_rank (hk : 0 < k) :
    (incidence p k).rank =
      ∑ i ∈ Finset.range (dirs p k), (p^k - weight p k i) := by
  rw [← ordered_rank p k hk, W, Matrix.rank]
  have h := (incidence p k).mulVecLin.finrank_range_add_finrank_ker
  rw [incidence_ker p k hk] at h
  exact Nat.add_right_cancel (h.trans (B p k 0).finrank_range_add_finrank_ker.symm)

end AffineRank
