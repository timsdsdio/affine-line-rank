import SmithProfile.Triangular
import SmithProfile.Reflection
import SmithProfile.Lift
import SmithProfile.Counting

/-!
# Conditional reduction of the full recurrence

The two open inputs to the cardinality recurrence are CyclicStep and
LiftStep. These are hypotheses, not axioms or completed formalizations.
The proof uses the literal matrix of affine lines at every precision.
-/

noncomputable section
namespace SmithReduction
open AffineRank (dirs weight)
open SmithTriangular SmithCounting
open Finset

variable (p : ℕ) [Fact p.Prime]

def outputs (k r : ℕ) := Nat.card (LinearMap.range (matrix p k (p^r)).mulVecLin)
def factors (k r : ℕ) := ∏ i ∈ range (dirs p k), Nat.card (cyclic p k (p^r) i)
def exponent (k r : ℕ) := SmithReflection.R p k (center p k r)

/-- The one-variable calculation (5), including the disappearance of
all but the first D(k-1) factors after reduction to the smaller board. -/
def CyclicStep : Prop :=
  ∀ k r : ℕ, 1 ≤ r → r < k → ∀ i < dirs p k,
    Nat.card (cyclic p k (p^r) i) =
      p ^ (center p k r - weight p k i) *
      if i < dirs p (k-1) then Nat.card (cyclic p (k-1) (p^(r-1)) i) else 1

/-- Order inequality in the dual range after substituting lattice sizes.
This is the conclusion needed from the concrete instance of
SmithLift.count_from_dual_tests. -/
def DualEstimate (k r : ℕ) : Prop :=
  let D := dirs p k
  let N := SmithReflection.N p k
  let a := (k-r) * spacing p k
  let d := coarse p k ^ 2
  outputs p k r * p ^ (a * D) * p ^ (N * D / 2 + d) ≤
    p ^ (N * D) * p ^ SmithReflection.R p k a * p ^ d * outputs p (k-1) (r-1)

/-- The two parts of the upper-bound argument, with the cutoff in the draft. -/
def LiftStep : Prop :=
  ∀ k r : ℕ, 1 ≤ r → r < k →
    if p * (k-r) ≥ k-1 then Extension p k (p^r) else DualEstimate p k r

theorem product_step (hc : CyclicStep p) {k r : ℕ} (hr : 1 ≤ r) (hk : r < k) :
    factors p k r = p ^ exponent p k r * factors p (k-1) (r-1) := by
  let f := fun i => if i < dirs p (k-1) then Nat.card (cyclic p (k-1) (p^(r-1)) i) else 1
  have hle : dirs p (k-1) ≤ dirs p k :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))
  have hs : ∏ i ∈ range (dirs p k), f i = factors p (k-1) (r-1) := by
    rw [← prod_subset (range_mono hle) (f := f) (by
      intro i _ hi
      exact if_neg (fun h => hi (mem_range.mpr h)))]
    apply prod_congr rfl
    intro i hi
    exact if_pos (mem_range.mp hi)
  calc
    factors p k r = ∏ i ∈ range (dirs p k), p ^ (center p k r - weight p k i) * f i :=
      prod_congr rfl fun i hi => hc k r hr hk i (mem_range.mp hi)
    _ = _ := by rw [prod_mul_distrib, hs, Finset.prod_pow_eq_pow_sum]; rfl

omit [Fact p.Prime] in
theorem complement {k r : ℕ} (hk : r < k) :
    center p k r + (k-r) * spacing p k = SmithReflection.N p k := by
  have hq : p^k = p * coarse p k := by
    unfold coarse
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have he : spacing p k = (p-1) * coarse p k := by
    rw [spacing, hq, Nat.sub_mul, one_mul]
  rw [center, add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hk.le, he, add_comm]
  rfl

theorem equal_factors (hc : CyclicStep p) (hl : LiftStep p) {k r : ℕ} (hk : r < k) :
    outputs p k r = factors p k r := by
  induction r generalizing k with
  | zero =>
    change Nat.card (LinearMap.range (matrix p k 1).mulVecLin) =
      ∏ i ∈ range (dirs p k), Nat.card (cyclic p k 1 i)
    have hu : ∀ i, Nat.card (cyclic p k 1 i) = 1 := by
      intro i
      exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
    rw [Finset.prod_eq_one (fun i _ => hu i)]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  | succ r ih =>
    have h := hl k (r+1) (by omega) hk
    split at h
    · exact equality_of_extension p k _ (by omega) h
    · have hlo : factors p k (r+1) ≤ outputs p k (r+1) :=
        lower_bound p k _ (by omega)
      rw [product_step p hc (by omega) hk,
        Nat.add_sub_cancel, ← ih (by omega : r < k - 1)] at hlo ⊢
      have hs := complement p hk
      cases k with
      | zero => omega
      | succ l =>
        exact SmithLift.close_count (Fact.out : p.Prime).pos hs
          (SmithReflection.R_reflection (Fact.out : p.Prime).pos hs) h hlo

/-- Equation (1) in multiplicative form, conditional on the two inputs. -/
theorem matrix_recurrence (hc : CyclicStep p) (hl : LiftStep p)
    {k r : ℕ} (hr : 1 ≤ r) (hk : r < k) :
    outputs p k r = p ^ exponent p k r * outputs p (k-1) (r-1) := by
  rw [equal_factors p hc hl hk, product_step p hc hr hk,
    equal_factors p hc hl (by omega : r-1 < k-1)]

/-- Input connecting the integer profile to the finite line image. -/
def Represents (b : Profile) : Prop :=
  ∀ k r : ℕ, r < k → ∃ a : ℕ, info b k r = (a : ℤ) ∧ outputs p k r = p^a

theorem profile_recurrence {b : Profile} (hc : CyclicStep p) (hl : LiftStep p)
    (hb : Represents p b) : Recurrence p b := by
  intro k r hr hk
  obtain ⟨a, ha, h₁⟩ := hb k r hk
  obtain ⟨c, hc', h₂⟩ := hb (k-1) (r-1) (by omega)
  have he := matrix_recurrence p hc hl hr hk
  rw [h₁, h₂, ← pow_add] at he
  have heq := Nat.pow_right_injective (Fact.out : p.Prime).one_lt he
  rw [ha, hc', heq, Nat.cast_add, stage, R_cast]
  rfl

theorem interior_layers {b : Profile} (hc : CyclicStep p) (hl : LiftStep p)
    (hb : Represents p b) {k j : ℕ} (hj : 1 ≤ j) (hk : j + 1 < k) :
    b k j = ∑ a ∈ range j, triangle p (k - a) (j - a) :=
  layer_sum (Fact.out : p.Prime).pos (profile_recurrence p hc hl hb) hj hk

theorem rank_stage {k : ℕ} (hk : 0 < k) :
    stage p k 1 = ((AffineRank.incidence p k).rank : ℤ) := by
  rw [stage, center_one (Fact.out : p.Prime).pos, R_cast, AffineRank.affine_line_rank p k hk]

end SmithReduction
