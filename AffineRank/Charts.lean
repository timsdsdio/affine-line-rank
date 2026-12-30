import AffineRank.Basic

/-! # Normalization of the directions

The ordered list covers the two charts of primitive normals, with the second
chart restricted to slopes divisible by p.
-/

noncomputable section
namespace AffineRank

private lemma at_index (p q m s : ℕ) (hs : s < p + 1) :
    normal p q (s + (p + 1) * m) =
      if s < p then (1, ↑(p * m + s)) else (↑(p * m), 1) := by
  simp only [normal, Nat.add_mul_div_left _ _ (Nat.succ_pos p), Nat.div_eq_of_lt hs,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

private lemma quotient_lt (p k : ℕ) [Fact p.Prime] (hk : 0 < k) (a : ZMod (p^k)) :
    a.val / p < p^(k-1) := by
  rw [Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos, ← pow_succ, Nat.sub_add_cancel hk]
  exact a.val_lt

private lemma index_lt {p k m s : ℕ} (hm : m < p^(k-1)) (hs : s < p + 1) :
    s + (p + 1) * m < dirs p k := by
  unfold dirs
  calc
    _ < (p + 1) + (p + 1) * m := Nat.add_lt_add_right hs _
    _ = (p + 1) * (m + 1) := by rw [Nat.mul_succ, add_comm]
    _ ≤ _ := Nat.mul_le_mul_left (p + 1) hm

/-- The explicit ordering reaches precisely the two charts (1,a) and (b,1)
where the second chart requires p ∣ b. -/
theorem normal_image (p k : ℕ) [Fact p.Prime] (hk : 0 < k) (v : Pt (p^k)) :
    (∃ i : Fin (dirs p k), normal p (p^k) i.val = v) ↔
      (v.1 = 1 ∨ (v.2 = 1 ∧ p ∣ v.1.val)) := by
  constructor
  · rintro ⟨i, rfl⟩
    simp only [normal]
    split
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      change p ∣ (↑(p * (i.val / (p + 1))) : ZMod (p^k)).val
      rw [ZMod.val_natCast, Nat.dvd_iff_mod_eq_zero,
        Nat.mod_mod_of_dvd _ (dvd_pow_self p hk.ne')]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
  · rintro (h | ⟨h, hd⟩)
    · have hs := Nat.mod_lt v.2.val (Fact.out : p.Prime).pos
      have hi := index_lt (quotient_lt p k hk v.2) (Nat.lt_succ_of_lt hs)
      refine ⟨⟨_, hi⟩, ?_⟩
      rw [at_index _ _ _ _ (Nat.lt_succ_of_lt hs), if_pos hs, Nat.div_add_mod,
        ZMod.natCast_zmod_val]
      exact Prod.ext h.symm rfl
    · have hi := index_lt (quotient_lt p k hk v.1) (Nat.lt_succ_self p)
      refine ⟨⟨_, hi⟩, ?_⟩
      rw [at_index _ _ _ _ (Nat.lt_succ_self p), if_neg (Nat.lt_irrefl p),
        Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]
      exact Prod.ext rfl h.symm

end AffineRank
