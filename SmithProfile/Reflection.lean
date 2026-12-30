import AffineRank.Basic

/-!
# Reflection of the affine direction weights

The identities in §11 hold at every positive depth `k = K + 1`.
They only use positivity of the base, so a prime base works by `hp.pos`.
-/

namespace SmithReflection

open AffineRank Finset

/-- Complementary precisions add to `k * e + Q`, where `Q = p^(k-1)` and
`e = (p-1) * Q`. -/
def N (p k : ℕ) : ℕ := k * ((p - 1) * p ^ (k - 1)) + p ^ (k - 1)

/-- The sum of positive parts, with natural subtraction implementing the cutoff. -/
def R (p k n : ℕ) : ℕ :=
  ∑ i ∈ range (dirs p k), (n - weight p k i)

private theorem floor_pair {d q i j : ℕ} (hd : 0 < d) (h : i + j + 1 = d * q) :
    i / d + j / d + 1 = q := by
  have hi := Nat.div_add_mod i d
  have hj := Nat.div_add_mod j d
  have hri := Nat.mod_lt i hd
  have hrj := Nat.mod_lt j hd
  apply le_antisymm
  · apply Nat.le_of_not_lt
    intro hlt
    have hm := Nat.mul_le_mul_left d (show q ≤ i / d + j / d by omega)
    rw [Nat.mul_add] at hm
    omega
  · apply Nat.le_of_not_lt
    intro hlt
    have hm := Nat.mul_le_mul_left d (show i / d + j / d + 2 ≤ q by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_two] at hm
    omega

private theorem geometric {p : ℕ} (hp : 0 < p) (K : ℕ) :
    (p - 1) * (∑ h ∈ range K, p ^ h) + 1 = p ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, Nat.mul_add, Nat.add_right_comm, ih, pow_succ]
    calc
      _ = p ^ K * (p - 1 + 1) := by ring
      _ = p ^ K * p := by rw [Nat.sub_add_cancel hp]

/-- For each level, the two floor terms plus one fill the whole quotient.
After multiplication by `p^h`, every level contributes exactly `p^K`. -/
private theorem level_sum {p K i j : ℕ} (hp : 0 < p)
    (hij : i + j + 1 = dirs p (K + 1)) :
    (∑ h ∈ range K, p ^ h * (i / ((p + 1) * p ^ h))) +
      (∑ h ∈ range K, p ^ h * (j / ((p + 1) * p ^ h))) +
      (∑ h ∈ range K, p ^ h) = K * p ^ K := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ _h ∈ range K, p ^ K := by
      refine sum_congr rfl ?_
      intro h hh
      have hK := (mem_range.mp hh).le
      have hd : 0 < (p + 1) * p ^ h := by positivity
      have heq : i + j + 1 = (p + 1) * p ^ h * p ^ (K - h) := by
        rw [hij, dirs, Nat.add_sub_cancel, mul_assoc, ← pow_add, Nat.add_sub_of_le hK]
      calc
        _ = p ^ h * (i / ((p + 1) * p ^ h) + j / ((p + 1) * p ^ h) + 1) := by ring
        _ = p ^ K := by rw [floor_pair hd heq, ← pow_add, Nat.add_sub_of_le hK]
    _ = _ := by simp

/-- The two weights at opposite positions add to the complementary precision. -/
theorem weight_add_rev {p K i : ℕ} (hp : 0 < p) (hi : i < dirs p (K + 1)) :
    weight p (K + 1) i + weight p (K + 1) (dirs p (K + 1) - 1 - i) =
      N p (K + 1) := by
  have hij : i + (dirs p (K + 1) - 1 - i) + 1 = dirs p (K + 1) := by omega
  have hsum := Nat.mul_left_comm (p - 1) K (p ^ K)
  have hpair := congrArg (fun a => (p - 1) * a) (level_sum hp hij)
  dsimp only at hpair
  rw [Nat.mul_add, Nat.mul_add, hsum] at hpair
  have hg := geometric hp K
  have hd : dirs p (K + 1) = (p - 1) * p ^ K + 2 * p ^ K := by
    have h : p + 1 = p - 1 + 2 := by omega
    rw [dirs, Nat.add_sub_cancel, h, Nat.add_mul]
  have hn : N p (K + 1) = K * ((p - 1) * p ^ K) + (p - 1) * p ^ K + p ^ K := by
    rw [N, Nat.add_sub_cancel, Nat.add_mul, one_mul]
  rw [hn]
  simp only [weight, Nat.add_sub_cancel]
  omega

theorem weight_reflection {p K i : ℕ} (hp : 0 < p) (hi : i < dirs p (K + 1)) :
    weight p (K + 1) (dirs p (K + 1) - 1 - i) =
      N p (K + 1) - weight p (K + 1) i := by
  have h := weight_add_rev hp hi
  omega

private theorem sum_reverse (D : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range D, f (D - 1 - i)) = ∑ i ∈ range D, f i := by
  refine sum_bij' (fun i _ => D - 1 - i) (fun i _ => D - 1 - i) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range] at hi ⊢
    omega
  · intro i hi
    simp only [mem_range] at hi ⊢
    omega
  · intro i hi
    have := mem_range.mp hi
    change D - 1 - (D - 1 - i) = i
    omega
  · intro i hi
    have := mem_range.mp hi
    change D - 1 - (D - 1 - i) = i
    omega
  · intro i _
    rfl

/-- In particular `N * D` is even. -/
theorem twice_weight_sum {p : ℕ} (hp : 0 < p) (K : ℕ) :
    2 * (∑ i ∈ range (dirs p (K + 1)), weight p (K + 1) i) =
      N p (K + 1) * dirs p (K + 1) := by
  let D := dirs p (K + 1)
  calc
    _ = (∑ i ∈ range D, weight p (K + 1) i) +
        ∑ i ∈ range D, weight p (K + 1) (D - 1 - i) := by
      rw [sum_reverse D (weight p (K + 1)), two_mul]
    _ = ∑ _i ∈ range D, N p (K + 1) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun _ hi => weight_add_rev hp (mem_range.mp hi)
    _ = _ := by simp [D, mul_comm]

/-- The positive-part reflection for complementary precisions. Keeping the
half-product on the left avoids truncated subtraction when `n < m`. -/
theorem R_reflection {p K n m : ℕ} (hp : 0 < p) (h : n + m = N p (K + 1)) :
    R p (K + 1) n + N p (K + 1) * dirs p (K + 1) / 2 =
      n * dirs p (K + 1) + R p (K + 1) m := by
  let D := dirs p (K + 1)
  have hs : N p (K + 1) * D / 2 = ∑ i ∈ range D, weight p (K + 1) i := by
    have ht := twice_weight_sum hp K
    dsimp only [D]
    omega
  unfold R
  rw [hs]
  calc
    _ = ∑ i ∈ range D, (n + (m - weight p (K + 1) (D - 1 - i))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl ?_
      intro i hi
      have hw := weight_add_rev (K := K) hp (mem_range.mp hi)
      dsimp only [D]
      omega
    _ = _ := by
      rw [sum_add_distrib, sum_reverse D (fun i => m - weight p (K + 1) i)]
      simp [D, mul_comm]

end SmithReflection
