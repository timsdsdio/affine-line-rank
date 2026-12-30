import AffineRank.Basic

/-!
# Ordering the normals

The first mixed-radix digit selects one of the p+1 directions modulo p.
Agreement modulo (p+1)p^h detects determinant divisibility by p^(h+1).
Counting earlier indices in each residue class then gives the minimum cost.
-/

namespace AffineRank

open Finset

private lemma digit_modEq {m n x y a b : ℕ} (ha : a < m) (hb : b < m) :
    m * x + a ≡ m * y + b [MOD m * n] ↔ a = b ∧ x ≡ y [MOD n] := by
  constructor
  · intro h
    have h' := h.of_dvd (dvd_mul_right m n)
    rw [Nat.ModEq, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb] at h'
    refine ⟨h', ?_⟩
    rw [h'] at h
    exact Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt (Nat.zero_lt_of_lt ha))
      (Nat.ModEq.add_right_cancel' b h)
  · rintro ⟨rfl, h⟩
    exact (h.mul_left' m).add_right a

private lemma index_modEq (m n i j : ℕ) (hm : 0 < m) :
    i ≡ j [MOD m * n] ↔ i % m = j % m ∧ i / m ≡ j / m [MOD n] := by
  have e := digit_modEq (n := n) (x := i / m) (y := j / m)
    (Nat.mod_lt i hm) (Nat.mod_lt j hm)
  rwa [Nat.div_add_mod, Nat.div_add_mod] at e

private lemma cross_ne {p h : ℕ} (hp : 1 < p) (a b : ℕ) :
    (↑a * ↑(p * b) : ZMod (p ^ (h+1))) ≠ 1 := by
  intro he
  rw [← Nat.cast_mul, ← Nat.cast_one (R := ZMod (p^(h+1))), ZMod.natCast_eq_natCast_iff] at he
  have hu := he.of_dvd (dvd_pow_self p (Nat.succ_ne_zero h))
  have hd : p ∣ a * (p * b) := dvd_mul_of_dvd_right (dvd_mul_right p b) a
  exact (Nat.ne_of_gt hp) (Nat.dvd_one.mp ((hu.dvd_iff (dvd_refl p)).mp hd))

/-- The determinant detects when two indices agree through digit h. -/
theorem det_dvd_iff (p q h i j : ℕ) [Fact p.Prime] [NeZero q] (hq : p^(h+1) ∣ q) :
    p^(h+1) ∣ (det (normal p q i) (normal p q j)).val ↔
      i ≡ j [MOD (p+1) * p^h] := by
  have hp := Fact.out (p := p.Prime)
  rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_val, ← ZMod.castHom_apply (h := hq),
    index_modEq (p+1) _ _ _ (Nat.succ_pos p)]
  have hi := Nat.mod_lt i (show 0 < p+1 from Nat.succ_pos p)
  have hj := Nat.mod_lt j (show 0 < p+1 from Nat.succ_pos p)
  unfold normal det
  dsimp only
  split_ifs with his hjs hjs
  · simp only [one_mul, mul_one, map_sub, map_natCast, sub_eq_zero]
    rw [eq_comm, ZMod.natCast_eq_natCast_iff, pow_succ', digit_modEq his hjs]
  · simp only [one_mul, map_sub, map_one, map_mul, map_natCast, sub_eq_zero]
    exact iff_of_false (Ne.symm (cross_ne hp.one_lt _ _)) (fun h => hjs (h.1 ▸ his))
  · simp only [one_mul, map_sub, map_one, map_mul, map_natCast, sub_eq_zero]
    rw [mul_comm]
    exact iff_of_false (cross_ne hp.one_lt _ _) (fun h => his (h.1.symm ▸ hjs))
  · simp only [mul_one, one_mul, map_sub, map_natCast, sub_eq_zero]
    rw [ZMod.natCast_eq_natCast_iff, pow_succ', Nat.ModEq.mul_left_cancel_iff' hp.ne_zero,
      and_iff_right (show i % (p+1) = j % (p+1) by omega)]

private lemma pow_as_sum {p : ℕ} (hp : 0 < p) (e : ℕ) :
    p^e = 1 + (p-1) * ∑ h ∈ range e, p^h := by
  rw [add_comm 1, mul_comm (p-1)]
  simpa only [Nat.sub_add_cancel (show 1 ≤ p from hp)] using (geom_sum_mul_add (p-1) e).symm

/-- A determinant of order e contributes one initial unit and e geometric increments. -/
private lemma gcd_layers (p k l j : ℕ) [Fact p.Prime] (hk : 0 < k)
    (hl : l < j) (hj : j < dirs p k) :
    Nat.gcd (p^k) (det (normal p (p^k) l) (normal p (p^k) j)).val =
    1 + (p-1) * ∑ h ∈ range (k-1), if l ≡ j [MOD (p+1) * p^h] then p^h else 0 := by
  have hp := Fact.out (p := p.Prime)
  let d := (det (normal p (p^k) l) (normal p (p^k) j)).val
  obtain ⟨e, he, hg⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^k) d)
  have he' : e ≤ k - 1 := by
    by_contra h
    have hek : e = k := by omega
    have hd : p^k ∣ d := by rw [← hek, ← hg]; exact Nat.gcd_dvd_right _ _
    have hm := (det_dvd_iff p (p^k) (k-1) l j
      (by rw [Nat.sub_add_cancel hk])).mp (by rwa [Nat.sub_add_cancel hk])
    exact hl.ne (hm.eq_of_lt_of_lt (hl.trans hj) hj)
  have classify (h : ℕ) (hh : h ∈ range (k-1)) :
      l ≡ j [MOD (p+1) * p^h] ↔ h < e := by
    have hpow : p^(h+1) ∣ p^k := Nat.pow_dvd_pow p (by rw [mem_range] at hh; omega)
    rw [← det_dvd_iff p (p^k) h l j hpow]
    change p^(h+1) ∣ d ↔ h+1 ≤ e
    rw [← Nat.pow_dvd_pow_iff_le_right hp.one_lt, ← hg, Nat.dvd_gcd_iff, and_iff_right hpow]
  have hf : {h ∈ range (k-1) | l ≡ j [MOD (p+1) * p^h]} = range e := by
    ext h
    rw [mem_filter, mem_range (n := e)]
    constructor
    · exact fun ⟨h₁, h₂⟩ => (classify h h₁).mp h₂
    · intro hlt
      have hmem := mem_range.mpr (hlt.trans_le he')
      exact ⟨hmem, (classify h hmem).mpr hlt⟩
  rw [← sum_filter, hf, ← pow_as_sum hp.pos]
  exact hg

/-- A full index period contributes equally to all directions. A final incomplete
period contributes once more exactly for residues strictly below the next index. -/
private lemma cost_layers (p k : ℕ) [Fact p.Prime] (hk : 0 < k) {i j : ℕ}
    (hij : i ≤ j) (hj : j < dirs p k) :
    cost p (p^k) i j = i + (p-1) * ∑ h ∈ range (k-1),
      p^h * (i / ((p+1)*p^h) + if j % ((p+1)*p^h) < i % ((p+1)*p^h) then 1 else 0) := by
  have hp := (Fact.out (p := p.Prime)).pos
  unfold cost
  calc
    _ = ∑ l ∈ range i, (1 + (p-1) * ∑ h ∈ range (k-1),
          if l ≡ j [MOD (p+1)*p^h] then p^h else 0) :=
      sum_congr rfl fun l hl => gcd_layers p k l j hk ((mem_range.mp hl).trans_le hij) hj
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, ← mul_sum, sum_comm]
      congr 2
      refine sum_congr rfl fun h _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, ← Nat.count_eq_card_filter_range,
        Nat.count_modEq_card i (show 0 < (p+1)*p^h by positivity)]

/-- At any later direction, the cost is at least the indicated floor sum. -/
theorem cost_le (p k : ℕ) [Fact p.Prime] (hk : 0 < k) {i j : ℕ}
    (hij : i ≤ j) (hj : j < dirs p k) :
    weight p k i ≤ cost p (p^k) i j := by
  rw [weight, cost_layers p k hk hij hj]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_le_sum fun h _ =>
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _))) _

/-- Index i itself attains that minimum. -/
theorem cost_self (p k : ℕ) [Fact p.Prime] (hk : 0 < k) {i : ℕ}
    (hi : i < dirs p k) : cost p (p^k) i i = weight p k i := by
  simp [cost_layers p k hk (le_refl i) hi, weight]

end AffineRank
