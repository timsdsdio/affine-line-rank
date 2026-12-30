import SmithProfile

/-!
The first theorem concerns the literal line matrix. The second has two
explicit hypotheses about cyclic images and lifting. They remain open
in this formalization. The final examples test the triangle arithmetic.
-/
open SmithTriangular SmithReduction

theorem lower_at_every_precision (p k r : ℕ) [Fact p.Prime] (hk : 0 < k) :
    (∏ i ∈ Finset.range (AffineRank.dirs p k), Nat.card (cyclic p k (p^r) i)) ≤
    Nat.card (LinearMap.range (matrix p k (p^r)).mulVecLin) :=
  lower_bound p k (p^r) hk

theorem conditional_image_count (p k r : ℕ) [Fact p.Prime]
    (hc : CyclicStep p) (hl : LiftStep p) (hr : 1 ≤ r) (hk : r < k) :
    outputs p k r =
      p ^ (∑ i ∈ Finset.range (AffineRank.dirs p k),
        (p ^ (k-1) + r * (p^k - p^(k-1)) - AffineRank.weight p k i)) *
      outputs p (k-1) (r-1) :=
  matrix_recurrence p hc hl hr hk

example : SmithCounting.triangle 2 3 1 = 6 := by decide
example : SmithCounting.triangle 2 4 2 + SmithCounting.triangle 2 3 1 = 36 := by decide

#print axioms lower_at_every_precision
#print axioms conditional_image_count
#print axioms SmithLift.count_from_dual_tests
#print axioms SmithReduction.interior_layers
#print axioms SmithCounting.profile_unique

open Lean in
run_cmd do
  for decl in [
      ``lower_at_every_precision,
      ``conditional_image_count,
      ``SmithCounting.R_cast,
      ``SmithCounting.center_one,
      ``SmithCounting.stage_diff,
      ``SmithCounting.R_coarse,
      ``SmithCounting.stage_bridge,
      ``SmithCounting.info_one,
      ``SmithCounting.info_diff,
      ``SmithCounting.unrolled_succ,
      ``SmithCounting.info_eq_unrolled,
      ``SmithCounting.recurrence_of_bounds,
      ``SmithCounting.layer_zero,
      ``SmithCounting.layer_one,
      ``SmithCounting.layer_step,
      ``SmithCounting.layer_sum,
      ``SmithCounting.info_tail,
      ``SmithCounting.middle,
      ``SmithCounting.profile_unique,
      ``SmithLift.perp_sup,
      ``SmithLift.Perfect.double_perp,
      ``SmithLift.change_lift,
      ``SmithLift.lift_iff,
      ``SmithLift.lift_of_two_families,
      ``SmithLift.count_of_lifts,
      ``SmithLift.complementary_size,
      ``SmithLift.card_image_eq_of_ker,
      ``SmithLift.count_from_dual_tests,
      ``SmithLift.close_count,
      ``SmithLift.eval_sum,
      ``SmithLift.split_characters,
      ``SmithReduction.product_step,
      ``SmithReduction.complement,
      ``SmithReduction.equal_factors,
      ``SmithReduction.matrix_recurrence,
      ``SmithReduction.profile_recurrence,
      ``SmithReduction.interior_layers,
      ``SmithReduction.rank_stage,
      ``SmithReflection.weight_add_rev,
      ``SmithReflection.weight_reflection,
      ``SmithReflection.twice_weight_sum,
      ``SmithReflection.R_reflection,
      ``SmithTriangular.earlier,
      ``SmithTriangular.measure_apply,
      ``SmithTriangular.step,
      ``SmithTriangular.split,
      ``SmithTriangular.included,
      ``SmithTriangular.exact_step,
      ``SmithTriangular.matrix_apply,
      ``SmithTriangular.matrix_ker,
      ``SmithTriangular.matrix_card,
      ``SmithTriangular.terminal,
      ``SmithTriangular.lower_bound,
      ``SmithTriangular.equality_of_extension] do
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
