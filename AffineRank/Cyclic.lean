import AffineRank.Basic

/-! On a cycle of length a power of the characteristic, the first difference
has a single nilpotent Jordan block.  All step sizes can be compared to this
one operator by the subgroups of the cycle that they generate. -/

noncomputable section
namespace AffineRank

open LinearMap Module

variable (p : ℕ) {q : ℕ}

private theorem shift_zero : shift p (0 : ZMod q) = 1 := by
  apply LinearMap.ext
  intro f
  funext z
  change f (z - 0) = f z
  rw [sub_zero]

private theorem shift_add (a b : ZMod q) : shift p (a + b) = shift p a * shift p b := by
  apply LinearMap.ext
  intro f
  funext z
  change f (z - (a + b)) = f (z - a - b)
  rw [sub_sub]

private theorem shift_pow (a : ZMod q) (n : ℕ) : shift p a ^ n = shift p (a * (n : ZMod q)) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, mul_zero, shift_zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, shift_add]

theorem diff_commute (a b : ZMod q) : Commute (diff p a) (diff p b) := by
  have h : Commute (shift p a) (shift p b) := by
    show shift p a * shift p b = shift p b * shift p a
    rw [← shift_add, ← shift_add, add_comm]
  exact (h.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)

/-- Taking steps of size a multiple of a fixed step can only shrink the
image. The geometric sum expresses a large step as a sequence of small ones. -/
private theorem diff_multiple (d : ZMod q) (n r : ℕ) :
    range (diff p (d * (n : ZMod q)) ^ r) ≤ range (diff p d ^ r) := by
  let S := shift p d
  let T := ∑ i ∈ Finset.range n, S ^ i
  have h : Commute (S - 1) T := by
    show (S - 1) * T = T * (S - 1)
    unfold T
    rw [mul_geom_sum, geom_sum_mul]
  unfold diff
  rw [← shift_pow, ← mul_geom_sum]
  change range (((S - 1) * T) ^ r) ≤ range ((S - 1) ^ r)
  rw [h.mul_pow]
  exact LinearMap.range_comp_le_range _ _

theorem diff_pow_range_le [NeZero q] (d : ZMod q) (r : ℕ) :
    range (diff p d ^ r) ≤ range (N p q ^ r) := by
  simpa only [one_mul, ZMod.natCast_zmod_val, N] using diff_multiple p (1 : ZMod q) d.val r

/-- In the cyclic group the steps d and gcd(q,d) are multiples of each other. -/
private theorem diff_gcd [NeZero q] (d : ZMod q) :
    range (diff p d) = range (diff p (Nat.gcd q d.val : ZMod q)) := by
  apply le_antisymm
  · obtain ⟨n, hn⟩ := Nat.gcd_dvd_right q d.val
    have hm : (Nat.gcd q d.val : ZMod q) * (n : ZMod q) = d := by
      rw [← Nat.cast_mul, ← hn, ZMod.natCast_zmod_val]
    simpa only [hm, pow_one] using diff_multiple p (Nat.gcd q d.val : ZMod q) n 1
  · simpa only [pow_one, ZMod.natCast_zmod_val, ZMod.mul_inv_eq_gcd, Nat.gcd_comm d.val]
      using diff_multiple p d (d⁻¹).val 1

section Prime
variable [Fact p.Prime]

private theorem N_frobenius [NeZero q] (h : ℕ) :
    N p q ^ (p^h) = diff p (↑(p^h : ℕ) : ZMod q) := by
  letI : CharP (Module.End (ZMod p) (E p q)) p :=
    charP_of_injective_algebraMap' (ZMod p) p
  unfold N diff
  rw [sub_pow_char_pow_of_commute p h (Commute.one_right _), shift_pow, one_mul, one_pow]

variable (k : ℕ)

theorem N_nil : N p (p^k) ^ (p^k) = 0 := by
  rw [N_frobenius, ZMod.natCast_self, diff, shift_zero, sub_self]

theorem diff_range (d : ZMod (p^k)) :
    range (diff p d) = range (N p (p^k) ^ Nat.gcd (p^k) d.val) := by
  obtain ⟨h, _, he⟩ := (Nat.dvd_prime_pow (Fact.out : Nat.Prime p)).mp
    (Nat.gcd_dvd_left (p^k) d.val)
  rw [diff_gcd, he, N_frobenius]

/-- Every function fixed by one shift is constant. -/
private theorem N_constant [NeZero q] {f : E p q} (hf : N p q f = 0) (z : ZMod q) :
    f z = f 0 := by
  have hstep (a : ZMod q) : f (a + 1) = f a := by
    have h := congrFun hf (a + 1)
    change f (a + 1 - 1) - f (a + 1) = 0 at h
    rw [add_sub_cancel_right] at h
    exact (sub_eq_zero.mp h).symm
  have hc (n : ℕ) : f n = f 0 := by
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ, hstep, ih]
  simpa only [ZMod.natCast_zmod_val] using hc z.val

/-- Restricting the first difference to any subspace loses at most one
dimension, since evaluation at zero is injective on the kernel. -/
private theorem N_drop [NeZero q] (X : Submodule (ZMod p) (E p q)) :
    finrank (ZMod p) X ≤ finrank (ZMod p) (X.map (N p q)) + 1 := by
  let F := (N p q).domRestrict X
  let ev : ker F →ₗ[ZMod p] ZMod p :=
    { toFun := fun f => f.val.val 0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective ev := by
    intro f g he
    apply Subtype.ext
    apply Subtype.ext
    funext z
    have hf : N p q f.val.val = 0 := f.property
    have hg : N p q g.val.val = 0 := g.property
    rw [N_constant p hf, N_constant p hg]
    exact he
  have hk : finrank (ZMod p) (ker F) ≤ 1 := by
    simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hi
  rw [← F.finrank_range_add_finrank_ker]
  unfold F
  rw [LinearMap.range_domRestrict]
  exact Nat.add_le_add_left hk _

private theorem N_drop_iter [NeZero q] (a b : ℕ) :
    finrank (ZMod p) (range (N p q ^ a)) ≤
      finrank (ZMod p) (range (N p q ^ (a+b))) + b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h := N_drop p (range (N p q ^ (a+b)))
    rw [Nat.add_succ a b, pow_succ', Module.End.mul_eq_comp, range_comp]
    omega

/-- The full space has dimension q and the q-th image is zero.
The one-step bound applied on either side forces the rank at every step. -/
theorem N_rank (r : ℕ) :
    finrank (ZMod p) (range (N p (p^k) ^ r)) = p^k - r := by
  by_cases hr : r ≤ p^k
  · have hl := N_drop_iter (q := p^k) p 0 r
    rw [pow_zero, Module.End.one_eq_id, range_id, finrank_top, Module.finrank_pi,
        ZMod.card, zero_add] at hl
    have hu := N_drop_iter (q := p^k) p r (p^k-r)
    rw [Nat.add_sub_of_le hr, N_nil, range_zero, finrank_bot] at hu
    omega
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hr)
    rw [pow_add, N_nil, zero_mul, range_zero, finrank_bot]
    omega

end Prime
end AffineRank
