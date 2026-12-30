import AffineRank.Basic

/-!
# From digit counts to the Smith multiplicities

All second differences are taken in ℤ. Thus the arguments also apply to signed
profiles. The recurrence, rank, first moment, support bound and high-index
transfer are inputs, separately stated below. No incidence-matrix theorem is
assumed in the proofs of the finite sum identities.
-/

namespace SmithCounting

open Finset
open AffineRank (dirs weight)

/-- The side of the preceding board. -/
def coarse (p k : ℕ) : ℕ := p ^ (k - 1)

/-- Spacing of the arguments at which the weight sum is sampled. -/
def spacing (p k : ℕ) : ℕ := p ^ k - coarse p k

def center (p k r : ℕ) : ℕ := coarse p k + r * spacing p k

/-- Natural subtraction gives the positive part before casting to ℤ. -/
def R (p k n : ℕ) : ℤ :=
  ∑ i ∈ range (dirs p k), (↑(n - weight p k i) : ℤ)

def stage (p k r : ℕ) : ℤ := R p k (center p k r)

theorem R_cast (p k n : ℕ) :
    R p k n = (↑(∑ i ∈ range (dirs p k), (n - weight p k i)) : ℤ) := by
  rw [R, Nat.cast_sum]

theorem center_one {p k : ℕ} (hp : 0 < p) : center p k 1 = p ^ k := by
  have hle : coarse p k ≤ p ^ k := Nat.pow_le_pow_right hp (Nat.sub_le _ _)
  unfold center spacing
  rw [one_mul]
  exact Nat.add_sub_of_le hle

/-- The triangular kernel (e - |w - c|)₊. The two natural differences
in parentheses add up to the absolute distance. -/
def triangle (p k j : ℕ) : ℤ :=
  ∑ i ∈ range (dirs p k),
    (↑(spacing p k - ((weight p k i - center p k j) +
      (center p k j - weight p k i))) : ℤ)

theorem stage_diff (p k j : ℕ) :
    stage p k (j + 2) - 2 * stage p k (j + 1) + stage p k j =
      triangle p k (j + 1) := by
  unfold stage R triangle
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [center, Nat.add_mul, one_mul, two_mul]
  omega

private theorem R_prefix (p k n : ℕ) (hn : n ≤ dirs p k) :
    R p k n = ∑ i ∈ range n, (↑(n - weight p k i) : ℤ) := by
  unfold R
  symm
  refine Finset.sum_subset (Finset.range_mono hn) ?_
  intro i _ hi
  have hni : n ≤ i := Nat.le_of_not_gt (fun h => hi (mem_range.mpr h))
  have hiw : i ≤ weight p k i := by
    unfold weight
    exact Nat.le_add_right _ _
  rw [Nat.sub_eq_zero_of_le (hni.trans hiw), Nat.cast_zero]

/-- At the left endpoint, terms outside the first Q directions vanish.
The extra summand in every remaining weight is zero by integer division. -/
theorem R_coarse (p k : ℕ) (hk : 2 ≤ k) :
    R p k (coarse p k) = R p (k - 1) (coarse p k) := by
  have hnew : coarse p k ≤ dirs p k := by
    unfold coarse dirs
    rw [Nat.add_mul, one_mul]
    exact Nat.le_add_left _ _
  have hold : coarse p k ≤ dirs p (k - 1) := by
    have he : p ^ (k - 1) = p * p ^ (k - 1 - 1) := by
      calc
        p ^ (k - 1) = p ^ (k - 1 - 1 + 1) :=
          congrArg (fun t : ℕ => p ^ t) (by omega)
        _ = p * p ^ (k - 1 - 1) := by rw [pow_succ, Nat.mul_comm]
    unfold coarse dirs
    rw [he, Nat.add_mul, one_mul]
    exact Nat.le_add_right _ _
  rw [R_prefix _ _ _ hnew, R_prefix _ _ _ hold]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hz : i / ((p + 1) * p ^ (k - 1 - 1)) = 0 :=
    Nat.div_eq_of_lt (lt_of_lt_of_le (mem_range.mp hi) hold)
  have hw : weight p k i = weight p (k - 1) i := by
    unfold weight
    conv =>
      lhs
      rw [show k - 1 = k - 1 - 1 + 1 by omega, Finset.sum_range_succ,
          hz, mul_zero, add_zero]
  rw [hw]

theorem stage_bridge {p k : ℕ} (hp : 0 < p) (hk : 2 ≤ k) :
    stage p k 0 = stage p (k - 1) 1 := by
  unfold stage
  rw [center_one hp, show center p k 0 = coarse p k by simp [center]]
  exact R_coarse p k hk

/-- A profile is indexed first by board depth and then by valuation. -/
abbrev Profile := ℕ → ℕ → ℤ

def info (m : Profile) (k r : ℕ) : ℤ :=
  ∑ i ∈ range (2 * k), (↑(r - i) : ℤ) * m k i

@[simp] theorem info_zero (m : Profile) (k : ℕ) : info m k 0 = 0 := by
  simp [info]

theorem info_one (m : Profile) {k : ℕ} (hk : 1 ≤ k) :
    info m k 1 = m k 0 := by
  unfold info
  have h0 : 0 ∈ range (2 * k) := mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem 0 h0]
  · simp
  · intro i _ hi
    rw [show 1 - i = 0 by omega, Nat.cast_zero, zero_mul]

theorem info_diff (m : Profile) {k j : ℕ} (hj : j + 1 < 2 * k) :
    info m k (j + 2) - 2 * info m k (j + 1) + info m k j = m k (j + 1) := by
  unfold info
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem (j + 1) (mem_range.mpr hj)]
  · simp [show j + 2 - (j + 1) = 1 by omega, show j - (j + 1) = 0 by omega]
  · intro i _ hi
    have hc : (↑(j + 2 - i) : ℤ) - 2 * ↑(j + 1 - i) + ↑(j - i) = 0 := by
      omega
    rw [← mul_assoc, ← sub_mul, ← add_mul, hc, zero_mul]

/-- Draft equation (1), restricted to the strict interior in precision. -/
def Recurrence (p : ℕ) (m : Profile) : Prop :=
  ∀ k r : ℕ, 1 ≤ r → r < k →
    info m k r = stage p k r + info m (k - 1) (r - 1)

variable {p k j : ℕ} {m : Profile}

/-- The explicit right side of (7). -/
def unrolled (p k r : ℕ) : ℤ :=
  ∑ a ∈ range r, stage p (k - a) (r - a)

theorem unrolled_succ (p k r : ℕ) :
    unrolled p k (r + 1) = stage p k (r + 1) + unrolled p (k - 1) r := by
  unfold unrolled
  rw [Finset.sum_range_succ', Nat.sub_zero, Nat.sub_zero, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [show k - (a + 1) = k - 1 - a by omega,
      show r + 1 - (a + 1) = r - a by omega]

/-- Only the interior part of (7) is needed to close the count. -/
def LowerBound (p : ℕ) (m : Profile) : Prop :=
  ∀ k r : ℕ, 1 ≤ r → r < k → unrolled p k r ≤ info m k r

/-- The bound after including the coarse-layer contribution. -/
def UpperBound (p : ℕ) (m : Profile) : Prop :=
  ∀ k r : ℕ, 1 ≤ r → r < k →
    info m k r ≤ stage p k r + info m (k - 1) (r - 1)

/-- Induct on precision to identify the coarse term in the upper bound
with the tail of the lower bound. No bound at r = k is used. -/
theorem info_eq_unrolled (hlo : LowerBound p m) (hup : UpperBound p m)
    {r : ℕ} (hr : r < k) : info m k r = unrolled p k r := by
  induction r generalizing k with
  | zero => simp [unrolled]
  | succ r ih =>
    refine le_antisymm ?_ (hlo k (r + 1) (by omega) hr)
    rw [unrolled_succ, ← ih (k := k - 1) (by omega)]
    exact hup k (r + 1) (by omega) hr

theorem recurrence_of_bounds (hlo : LowerBound p m) (hup : UpperBound p m) :
    Recurrence p m := by
  intro k r hr hk
  cases r with
  | zero => omega
  | succ r =>
    rw [info_eq_unrolled hlo hup hk, unrolled_succ, Nat.add_sub_cancel,
        info_eq_unrolled hlo hup (by omega : r < k - 1)]

theorem layer_zero (hm : Recurrence p m) (hk : 2 ≤ k) :
    m k 0 = stage p k 1 := by
  rw [← info_one m (by omega : 1 ≤ k), hm k 1 (by omega) (by omega)]
  simp

/-- At valuation one the recurrence is unavailable at precision zero.
The bridge to the preceding board supplies the missing endpoint. -/
theorem layer_one (hp : 0 < p) (hm : Recurrence p m) (hk : 3 ≤ k) :
    m k 1 = triangle p k 1 := by
  have hbridge := stage_bridge hp (by omega : 2 ≤ k)
  have ha := hm k 2 (by omega) (by omega)
  have hb := hm k 1 (by omega) (by omega)
  have hc := hm (k - 1) 1 (by omega) (by omega)
  have hd := info_diff m (k := k) (j := 0) (by omega)
  have he := stage_diff p k 0
  simp only [Nat.reduceSub, Nat.reduceAdd, info_zero] at ha hb hc hd he
  omega

/-- One step of equation (2), with central valuation j + 2. -/
theorem layer_step (hm : Recurrence p m) (hj : j + 3 < k) :
    m k (j + 2) = triangle p k (j + 2) + m (k - 1) (j + 1) := by
  rw [← info_diff m (k := k) (j := j + 1) (by omega),
      ← stage_diff p k (j + 1),
      ← info_diff m (k := k - 1) (j := j) (by omega)]
  rw [hm k (j + 3) (by omega) hj, hm k (j + 2) (by omega) (by omega),
      hm k (j + 1) (by omega) (by omega)]
  rw [show j + 3 - 1 = j + 2 by omega, show j + 2 - 1 = j + 1 by omega,
      show j + 1 - 1 = j by omega]
  ring

/-- The entire lower triangle of equation (2), including the first layer. -/
theorem layer_sum (hp : 0 < p) (hm : Recurrence p m) (hj : 1 ≤ j) (hk : j + 1 < k) :
    m k j = ∑ a ∈ range j, triangle p (k - a) (j - a) := by
  induction j generalizing k with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      simpa using layer_one hp hm (by omega : 3 ≤ k)
    | succ j =>
      rw [layer_step hm (k := k) (j := j) (by omega),
          ih (k := k - 1) (by omega) (by omega)]
      conv =>
        rhs
        rw [Finset.sum_range_succ', Nat.sub_zero, Nat.sub_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      rw [show k - 1 - a = k - (a + 1) by omega,
          show j.succ.succ - (a + 1) = j.succ - a by omega]

/-- The prescribed first moment, with integer division as in the draft. -/
def sigma (p k : ℕ) : ℤ :=
  ((k : ℤ) * ((p : ℤ) ^ k) ^ 2 -
    (p : ℤ) * (((p : ℤ) ^ k) ^ 2 - 1) / ((p : ℤ) ^ 2 - 1)) / 2

/-- The structural identities are independent of the digit recurrence.
The high transfer uses i = k + h with 1 ≤ h < k. -/
structure Boundary (p : ℕ) (m : Profile) : Prop where
  support : ∀ k i : ℕ, 1 ≤ k → 2 * k ≤ i → m k i = 0
  rank : ∀ k : ℕ, 1 ≤ k → (∑ i ∈ range (2 * k), m k i) = ((p : ℤ) ^ k) ^ 2
  moment : ∀ k : ℕ, 1 ≤ k →
    (∑ i ∈ range (2 * k), (i : ℤ) * m k i) = sigma p k
  high : ∀ k i : ℕ, k < i → i < 2 * k → m k i = m (k - 1) (i - 2)

/-- Equation (3) holds algebraically at every precision. At r ≥ k only
terms already known by upper transfer can contribute to the final sum. -/
theorem info_tail (hb : Boundary p m) (hk : 1 ≤ k) (r : ℕ) :
    info m k r = (r : ℤ) * ((p : ℤ) ^ k) ^ 2 - sigma p k +
      ∑ i ∈ range (2 * k), (↑(i - r) : ℤ) * m k i := by
  unfold info
  rw [← hb.rank k hk, ← hb.moment k hk, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← sub_mul, ← add_mul, show (r : ℤ) - ↑i + ↑(i - r) = ↑(r - i) by omega]

/-- The known indices after the lower and upper transfers. -/
def known (k : ℕ) : Finset ℕ := ((range (2 * k)).erase k).erase (k - 1)

def residualRank (p k : ℕ) (m : Profile) : ℤ :=
  ((p : ℤ) ^ k) ^ 2 - ∑ i ∈ known k, m k i

def residualMoment (p k : ℕ) (m : Profile) : ℤ :=
  sigma p k - ∑ i ∈ known k, (i : ℤ) * m k i

private theorem split_middle (hk : 1 ≤ k) (f : ℕ → ℤ) :
    (∑ i ∈ range (2 * k), f i) = (∑ i ∈ known k, f i) + f (k - 1) + f k := by
  have ha : k ∈ range (2 * k) := mem_range.mpr (by omega)
  have hb : k - 1 ∈ (range (2 * k)).erase k :=
    mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  unfold known
  rw [Finset.sum_erase_add _ _ hb, Finset.sum_erase_add _ _ ha]

/-- Recover the two central multiplicities without dividing by a determinant. -/
theorem middle (hb : Boundary p m) (hk : 1 ≤ k) :
    m k (k - 1) = (k : ℤ) * residualRank p k m - residualMoment p k m ∧
    m k k = residualMoment p k m - ((k : ℤ) - 1) * residualRank p k m := by
  have ha : residualRank p k m = m k (k - 1) + m k k := by
    unfold residualRank
    rw [← hb.rank k hk, split_middle hk (m k)]
    ring
  have hc : residualMoment p k m = ((k : ℤ) - 1) * m k (k - 1) +
      (k : ℤ) * m k k := by
    unfold residualMoment
    rw [← hb.moment k hk, split_middle hk (fun i => (i : ℤ) * m k i)]
    rw [Nat.cast_sub hk, Nat.cast_one]
    ring
  rw [ha, hc]
  constructor <;> ring

/-- The two collections of hypotheses determine all multiplicities at every
positive depth. At depth one the two moment equations already suffice. -/
theorem profile_unique {n : Profile} (hp : 0 < p)
    (hm : Recurrence p m) (bm : Boundary p m)
    (hn : Recurrence p n) (bn : Boundary p n)
    (k : ℕ) (hk : 1 ≤ k) : m k = n k := by
  induction k with
  | zero => omega
  | succ l ih =>
    have hout : ∀ i ∈ known (l + 1), m (l + 1) i = n (l + 1) i := by
      intro i hi
      simp only [known, mem_erase, mem_range] at hi
      by_cases hzero : i = 0
      · subst i
        rw [layer_zero hm (by omega : 2 ≤ l + 1), layer_zero hn (by omega : 2 ≤ l + 1)]
      by_cases hlow : i + 1 < l + 1
      · rw [layer_sum hp hm (by omega) hlow, layer_sum hp hn (by omega) hlow]
      · rw [bm.high (l + 1) i (by omega) (by omega),
            bn.high (l + 1) i (by omega) (by omega), Nat.add_sub_cancel, ih (by omega)]
    have ha : residualRank p (l + 1) m = residualRank p (l + 1) n := by
      unfold residualRank
      rw [Finset.sum_congr rfl hout]
    have hc : residualMoment p (l + 1) m = residualMoment p (l + 1) n := by
      unfold residualMoment
      have hs : (∑ i ∈ known (l + 1), (i : ℤ) * m (l + 1) i) =
          ∑ i ∈ known (l + 1), (i : ℤ) * n (l + 1) i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hout i hi]
      rw [hs]
    funext i
    by_cases hcut : 2 * (l + 1) ≤ i
    · rw [bm.support _ _ hk hcut, bn.support _ _ hk hcut]
    by_cases hleft : i = l + 1 - 1
    · rw [hleft, (middle bm hk).1, (middle bn hk).1, ha, hc]
    by_cases hright : i = l + 1
    · rw [hright, (middle bm hk).2, (middle bn hk).2, ha, hc]
    apply hout
    simp only [known, mem_erase, mem_range]
    omega

end SmithCounting
