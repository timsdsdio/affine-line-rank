import AffineRank.Cyclic

/-!
The filter on intercepts induced by successively differencing the point weights.
Its action on every level of the cyclic filtration depends only on the sum of costs.
-/

noncomputable section
namespace AffineRank
open LinearMap Module

def Q (p q : ℕ) : ℕ → ℕ → Module.End (ZMod p) (E p q)
  | 0, _ => 1
  | i+1, j => Q p q i j * diff p (det (normal p q i) (normal p q j))

theorem Q_earlier (p q : ℕ) (i j : ℕ) (h : j < i) : Q p q i j = 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [Q]
    by_cases e : i = j
    · subst j
      have hd (v : Pt q) : det v v = 0 := by unfold det; ring
      have hs : shift p (0 : ZMod q) = 1 := by
        ext f z
        change f (z - 0) = f z
        rw [sub_zero]
      rw [hd, diff, hs, sub_self, mul_zero]
    · rw [ih (by omega), zero_mul]

variable (p k : ℕ) [Fact p.Prime]

/-- A further cyclic difference increases the order by its exact cost. -/
theorem diff_mul_range (d : ZMod (p^k)) (r : ℕ) :
    range (diff p d * N p (p^k) ^ r) =
    range (N p (p^k) ^ (Nat.gcd (p^k) d.val + r)) := by
  have hc : Commute (diff p d) (N p (p^k)) := diff_commute p d 1
  rw [(hc.pow_right r).eq, pow_add, mul_comm_pow]
  change range ((N p (p^k) ^ r).comp (diff p d)) =
    range ((N p (p^k) ^ r).comp (N p (p^k) ^ Nat.gcd (p^k) d.val))
  rw [range_comp, range_comp, diff_range p k]
  where
    mul_comm_pow (n r : ℕ) :
        N p (p^k) ^ n * N p (p^k) ^ r = N p (p^k) ^ r * N p (p^k) ^ n := by
      rw [← pow_add, ← pow_add, Nat.add_comm]

theorem Q_mul_range (i j r : ℕ) :
    range (Q p (p^k) i j * N p (p^k) ^ r) =
    range (N p (p^k) ^ (cost p (p^k) i j + r)) := by
  induction i generalizing r with
  | zero => simp [Q, cost]
  | succ i ih =>
    rw [Q, mul_assoc]
    let d := det (normal p (p^k) i) (normal p (p^k) j)
    let g := Nat.gcd (p^k) d.val
    have h : cost p (p^k) (i+1) j = cost p (p^k) i j + g := Finset.sum_range_succ _ i
    rw [h, Nat.add_assoc, ← ih (g+r)]
    change range ((Q p (p^k) i j).comp (diff p d * N p (p^k) ^ r)) =
      range ((Q p (p^k) i j).comp (N p (p^k) ^ (g+r)))
    rw [range_comp, range_comp, diff_mul_range p k]

theorem Q_range (i j : ℕ) :
    range (Q p (p^k) i j) = range (N p (p^k) ^ cost p (p^k) i j) := by
  simpa using Q_mul_range p k i j 0

theorem Q_kills (i j r : ℕ) (hr : p^k ≤ cost p (p^k) i j + r) :
    range (N p (p^k) ^ r) ≤ ker (Q p (p^k) i j) := by
  rw [range_le_ker_iff]
  apply range_eq_bot.mp
  change range (Q p (p^k) i j * N p (p^k) ^ r) = ⊥
  rw [Q_mul_range, ← Nat.add_sub_of_le hr, pow_add, N_nil p k, zero_mul, range_zero]

theorem Q_ker (i j : ℕ) :
    ker (Q p (p^k) i j) = range (N p (p^k) ^ (p^k - cost p (p^k) i j)) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (Q_kills p k i j _ (by omega))
  have h := (Q p (p^k) i j).finrank_range_add_finrank_ker
  rw [Q_range, N_rank p k, finrank_pi, ZMod.card] at h
  rw [N_rank p k]
  omega

end AffineRank
