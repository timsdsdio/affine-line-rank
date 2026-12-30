import AffineRank.Filters
import AffineRank.Fibers
import AffineRank.Ordering

/-! Projection onto one direction, with a simultaneous correction in all later directions. -/
noncomputable section
namespace AffineRank
open LinearMap Module

private theorem projection_dim {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] [AddCommGroup Y] [Module K Y]
    (W : Submodule K X) (π : X →ₗ[K] Y) :
    finrank K W = finrank K (W.map π) + finrank K (W ⊓ ker π : Submodule K X) := by
  have h := (π.domRestrict W).finrank_range_add_finrank_ker
  rw [range_domRestrict, ← Submodule.finrank_map_subtype_eq W (ker _),
      ker_domRestrict, Submodule.map_comap_eq, Submodule.range_subtype] at h
  exact h.symm

theorem normal_unit (p q i : ℕ) :
    (normal p q i).1 = 1 ∨ (normal p q i).2 = 1 := by
  simp only [normal]
  split <;> simp

variable (p k : ℕ) [Fact p.Prime]

abbrev Out (p k : ℕ) := Fin (dirs p k) → E p (p^k)

/-- At stage i each block has been differenced along the first i directions. -/
def B (i : ℕ) : V p (p^k) →ₗ[ZMod p] Out p k :=
  LinearMap.pi fun j => (Q p (p^k) i j.val).comp (block p (normal p (p^k) j.val))

theorem B_apply (i : ℕ) (f : V p (p^k)) (j : Fin (dirs p k)) :
    B p k i f j = Q p (p^k) i j.val (block p (normal p (p^k) j.val) f) := rfl

theorem B_step (i : ℕ) (f : V p (p^k)) :
    B p k (i+1) f = B p k i (H p (normal p (p^k) i) f) := by
  funext j
  rw [B_apply, B_apply, Q, Module.End.mul_apply, block_H]

def W (i : ℕ) := range (B p k i)
def pick (i : Fin (dirs p k)) : Out p k →ₗ[ZMod p] E p (p^k) := LinearMap.proj i

theorem pick_range (hk : 0 < k) (i : Fin (dirs p k)) :
    (W p k i.val).map (pick p k i) = range (N p (p^k) ^ weight p k i.val) := by
  obtain ⟨L, hL, _⟩ := exists_lift p _ (normal_unit p (p^k) i.val)
  rw [← cost_self p k hk i.isLt, ← Q_range, W, ← range_comp]
  change range ((Q p (p^k) i.val i.val).comp (block p (normal p (p^k) i.val))) = _
  apply range_comp_of_range_eq_top
  exact range_eq_top.mpr (fun y => ⟨L y, hL y⟩)

private theorem lift_preserves
    (L : E p (p^k) →ₗ[ZMod p] V p (p^k)) (w : Pt (p^k)) (d : ZMod (p^k))
    (hL : ∀ x, block p w (L (N p (p^k) x)) = diff p d (block p w (L x)))
    (r : ℕ) (x : E p (p^k)) (hx : x ∈ range (N p (p^k) ^ r)) :
    block p w (L x) ∈ range (N p (p^k) ^ r) := by
  obtain ⟨y, rfl⟩ := hx
  apply diff_pow_range_le p d r
  refine ⟨block p w (L y), ?_⟩
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', pow_succ' (N p _), Module.End.mul_apply,
      Module.End.mul_apply, ih, hL]

/-- If the i-th block is zero, subtract a lifted correction that is invisible
in every other block. The corrected input is a difference along the i-th fiber. -/
theorem pick_kernel (hk : 0 < k) (i : Fin (dirs p k)) :
    W p k i.val ⊓ ker (pick p k i) = W p k (i.val+1) := by
  let v := normal p (p^k) i.val
  have hv := normal_unit p (p^k) i.val
  apply le_antisymm
  · rintro y ⟨⟨f, rfl⟩, hz⟩
    obtain ⟨L, hL, hint⟩ := exists_lift p v hv
    let r := p^k - weight p k i.val
    have hx : block p v f ∈ range (N p (p^k) ^ r) := by
      unfold r
      rw [← cost_self p k hk i.isLt, ← Q_ker]
      exact hz
    have zero : B p k i.val (L (block p v f)) = 0 := by
      funext j
      rw [B_apply]
      by_cases hji : j.val < i.val
      · rw [Q_earlier _ _ _ _ hji]
        rfl
      obtain ⟨d, hd⟩ := hint (normal p (p^k) j.val)
      have hc := cost_le p k hk (Nat.le_of_not_gt hji) j.isLt
      exact Q_kills p k i.val j.val r (by unfold r; omega)
        (lift_preserves p k L _ d hd r _ hx)
    have corr : f - L (block p v f) ∈ range (H p v) := by
      rw [range_H p v hv, mem_ker, map_sub, hL, sub_self]
    obtain ⟨g, hg⟩ := corr
    refine ⟨g, ?_⟩
    rw [B_step, show H p (normal p (p^k) i.val) g = _ from hg, map_sub, zero, sub_zero]
  · rintro y ⟨f, rfl⟩
    constructor
    · exact ⟨_, (B_step p k i.val f).symm⟩
    · change B p k (i.val+1) f i = 0
      rw [B_apply, Q_earlier _ _ _ _ (Nat.lt_succ_self _)]
      rfl

theorem ordered_rank (hk : 0 < k) :
    finrank (ZMod p) (W p k 0) =
      ∑ i ∈ Finset.range (dirs p k), (p^k - weight p k i) := by
  have step (i : ℕ) (hi : i < dirs p k) :
      finrank (ZMod p) (W p k i) =
      (p^k - weight p k i) + finrank (ZMod p) (W p k (i+1)) := by
    let a : Fin (dirs p k) := ⟨i, hi⟩
    have h := projection_dim (W p k a.val) (pick p k a)
    rw [pick_range p k hk, pick_kernel p k hk, N_rank p k] at h
    exact h
  have partial_sum (n : ℕ) (hn : n ≤ dirs p k) :
      finrank (ZMod p) (W p k 0) =
      (∑ i ∈ Finset.range n, (p^k - weight p k i)) + finrank (ZMod p) (W p k n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih (by omega), step n hn, Finset.sum_range_succ, Nat.add_assoc]
  have final_zero : W p k (dirs p k) = ⊥ := by
    apply range_eq_bot.mpr
    apply LinearMap.ext
    intro f
    funext j
    rw [B_apply, Q_earlier _ _ _ _ j.isLt]
    rfl
  have h := partial_sum (dirs p k) (le_refl _)
  rw [final_zero, finrank_bot, Nat.add_zero] at h
  exact h

end AffineRank
