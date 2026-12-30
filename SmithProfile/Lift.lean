import AffineRank.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Duality and the lifting obstruction

The primitive module here models the finite quotient V / πᴺV. Values of the two
pairings lie in an additive group A, such as the fraction field modulo its
integers. Thus the zero in the pairing identities means integrality. The
sources F and H need not be finite.

The statements isolate the algebraic deductions from the analytic inputs of
the affine line argument. In particular the splitting identity (12), the
duality of the primitive lattices, the spanning claim (16), and the required
valuation estimates are hypotheses where used.
-/

namespace SmithLift

variable {F H V A : Type*} [AddCommGroup F] [AddCommGroup H]
  [AddCommGroup V] [AddCommGroup A]

/-- Left annihilator for an additive pairing. -/
def perp (B : V →+ V →+ A) (S : AddSubgroup V) : AddSubgroup V where
  carrier := {x | ∀ y ∈ S, B x y = 0}
  zero_mem' := by intro y _; simp
  add_mem' := by
    intro x y hx hy u hu
    simp [hx u hu, hy u hu]
  neg_mem' := by
    intro x hx u hu
    simp [hx u hu]

/-- The standard order formula for annihilators of a perfect symmetric
pairing. This form makes the duality input independent of any character or
trace formalism. -/
structure Perfect (B : V →+ V →+ A) : Prop where
  symm : ∀ x y, B x y = B y x
  card : ∀ S : AddSubgroup V, Nat.card S * Nat.card (perp B S) = Nat.card V

variable {B : V →+ V →+ A}

theorem perp_sup (B : V →+ V →+ A) (S U : AddSubgroup V) :
    perp B (S ⊔ U) = perp B S ⊓ perp B U := by
  ext x
  constructor
  · intro hx
    exact ⟨fun y hy => hx y ((le_sup_left : S ≤ S ⊔ U) hy),
      fun y hy => hx y ((le_sup_right : U ≤ S ⊔ U) hy)⟩
  · rintro ⟨hs, hu⟩ y hy
    obtain ⟨s, hs', u, hu', rfl⟩ := AddSubgroup.mem_sup.mp hy
    rw [map_add, hs s hs', hu u hu', add_zero]

theorem Perfect.double_perp [Finite V] (hB : Perfect B) (S : AddSubgroup V) :
    perp B (perp B S) = S := by
  have hle : S ≤ perp B (perp B S) :=
    fun x hx y hy => (hB.symm x y).trans (hy x hx)
  have hcard : Nat.card (perp B (perp B S)) = Nat.card S := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(perp B S)))
    rw [mul_comm, hB.card (perp B S), hB.card S]
  exact (AddSubgroup.eq_of_le_of_card_ge hle hcard.le).symm

/-- A change to a chosen coarse lift changes its primitive part by exactly
an element of P₀. -/
theorem change_lift (c : F →+ H) (z : F →+ V) (U : AddSubgroup V) (T : F) (v : V) :
    (∃ t, c t = c T ∧ v - z t ∈ U) ↔ v - z T ∈ c.ker.map z ⊔ U := by
  constructor
  · rintro ⟨t, ht, hv⟩
    have hker : t - T ∈ c.ker := by
      change c (t - T) = 0
      rw [map_sub, ht, sub_self]
    refine AddSubgroup.mem_sup.mpr ⟨z (t - T), ⟨t - T, hker, rfl⟩, v - z t, hv, ?_⟩
    rw [map_sub]
    abel
  · intro h
    obtain ⟨_, ⟨x, hx, rfl⟩, u, hu, heq⟩ := AddSubgroup.mem_sup.mp h
    change c x = 0 at hx
    refine ⟨x + T, by rw [map_add, hx, zero_add], ?_⟩
    have he : v - z (x + T) = u := by
      have hv : v = z x + u + z T := sub_eq_iff_eq_add.mp heq.symm
      rw [map_add, hv]
      abel
    exact he.symm ▸ hu

/-- Equivalence of (17) and (18). The map c is the coarse projection and z
is primitive evaluation. The target v incorporates the factor pʳ. The
hypothesis hsplit is (12) modulo integral values. -/
theorem lift_iff [Finite V] (hB : Perfect B)
    (c : F →+ H) (z : F →+ V) (C : H →+ H →+ A)
    (hc : Function.Surjective c)
    (hdual : perp B z.range = c.ker.map z)
    (hsplit : ∀ f g, C (c f) (c g) + B (z f) (z g) = 0)
    (U : AddSubgroup V) (t : H) (v : V) :
    (∃ T, c T = t ∧ v - z T ∈ U) ↔
      ∀ G, z G ∈ perp B U → C t (c G) + B v (z G) = 0 := by
  obtain ⟨T, rfl⟩ := hc t
  have hAnn : perp B (c.ker.map z ⊔ U) = z.range ⊓ perp B U := by
    rw [perp_sup, ← hdual, hB.double_perp]
  have hsum (G : F) : B (v - z T) (z G) = C (c T) (c G) + B v (z G) := by
    rw [map_sub, AddMonoidHom.sub_apply]
    calc
      _ = (C (c T) (c G) + B (z T) (z G)) + (B v (z G) - B (z T) (z G)) := by
        rw [hsplit, zero_add]
      _ = _ := by abel
  rw [change_lift, ← hB.double_perp (c.ker.map z ⊔ U), hAnn]
  constructor
  · intro h G hG
    rw [← hsum]
    exact h (z G) ⟨⟨G, rfl⟩, hG⟩
  · rintro h _ ⟨⟨G, rfl⟩, hG⟩
    rw [hsum]
    exact h G hG

/-- The two families in (16) include their allowed multiples. The first
coarse test follows from (12) using a single auxiliary lift whose primitive
part pairs integrally with the first family. Only the second family needs a
separate coarse estimate. -/
theorem lift_of_two_families [Finite V] (hB : Perfect B)
    (c : F →+ H) (z : F →+ V) (C : H →+ H →+ A)
    (hc : Function.Surjective c)
    (hdual : perp B z.range = c.ker.map z)
    (hsplit : ∀ f g, C (c f) (c g) + B (z f) (z g) = 0)
    (U : AddSubgroup V) (t : H) (v : V) (S₁ S₂ : Set F)
    (hgen : (perp B U).comap z ≤ AddSubgroup.closure (S₁ ∪ S₂))
    (haux : ∃ T, c T = t ∧ ∀ G ∈ S₁, B (z T) (z G) = 0)
    (hcoarse : ∀ G ∈ S₂, C t (c G) = 0)
    (htrace : ∀ G ∈ S₁ ∪ S₂, B v (z G) = 0) :
    ∃ T, c T = t ∧ v - z T ∈ U := by
  apply (lift_iff hB c z C hc hdual hsplit U t v).mpr
  let obs : F →+ A := (C t).comp c + (B v).comp z
  have hle : AddSubgroup.closure (S₁ ∪ S₂) ≤ obs.ker := by
    rw [AddSubgroup.closure_le]
    intro G hG
    change C t (c G) + B v (z G) = 0
    rw [htrace G hG, add_zero]
    rcases hG with h₁ | h₂
    · obtain ⟨T, hT, hp⟩ := haux
      have h := hsplit T G
      rw [hT, hp G h₁, add_zero] at h
      exact h
    · exact hcoarse G h₂
  intro G hG
  exact hle (hgen (show G ∈ (perp B U).comap z from hG))

variable {Y Z Q : Type*} [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup Q]

/-- The counting argument in Section 16. Take q to be the quotient by the
image of J. Choosing representatives gives a surjection from three finite
sets onto the fine line image. In particular this upper bound does not
require J to be injective. -/
theorem count_of_lifts [Finite Y] [Finite Z] [Finite Q]
    (c : F →+ H) (L : F →+ Y) (Lh : H →+ Z) (J : H →+ H) (q : H →+ Q)
    (hc : Function.Surjective c) (hq : Function.Surjective q)
    (hker : q.ker = J.range)
    (hlift : ∀ f, Lh f = 0 → ∃ T, c T = J f ∧ L T = 0) :
    Nat.card L.range ≤ Nat.card (c.ker.map L) * Nat.card Q * Nat.card Lh.range := by
  classical
  let sec (a : H) := (hc a).choose
  have hs (a : H) : c (sec a) = a := (hc a).choose_spec
  let rep (a : Q) := (hq a).choose
  have hr (a : Q) : q (rep a) = a := (hq a).choose_spec
  let src (b : Lh.range) := b.property.choose
  have hb (b : Lh.range) : Lh (src b) = b.val := b.property.choose_spec
  let wt (u : c.ker.map L) := u.property.choose
  have hw (u : c.ker.map L) : L (wt u) = u.val := u.property.choose_spec.2
  let out (a : Q) (b : Lh.range) := sec (rep a + J (src b))
  let Φ : (c.ker.map L) × Q × Lh.range → L.range :=
    fun d => L.rangeRestrict (wt d.1 + out d.2.1 d.2.2)
  have onto : Function.Surjective Φ := by
    rintro ⟨_, x, rfl⟩
    let a := q (c x)
    have hd : c x - rep a ∈ J.range := by
      rw [← hker]
      change q (c x - rep a) = 0
      rw [map_sub, hr]
      exact sub_self a
    obtain ⟨f, hf⟩ := hd
    let b : Lh.range := ⟨Lh f, f, rfl⟩
    have hl : Lh (f - src b) = 0 := by
      rw [map_sub, hb]
      exact sub_self (Lh f)
    obtain ⟨t, ht, hLt⟩ := hlift _ hl
    let t₀ := x - (out a b + t)
    have hzero : c t₀ = 0 := by
      dsimp only [t₀, out]
      rw [map_sub, map_add, hs, ht, map_sub, hf]
      abel
    let u : c.ker.map L := ⟨L t₀, t₀, hzero, rfl⟩
    refine ⟨(u, a, b), Subtype.ext ?_⟩
    change L (wt u + out a b) = L x
    rw [map_add, hw]
    change L t₀ + L (out a b) = L x
    dsimp only [t₀]
    rw [map_sub, map_add, hLt]
    abel
  simpa only [Nat.card_prod, mul_assoc] using Nat.card_le_card_of_surjective Φ onto

private theorem range_restrict (P : AddSubgroup V) (q : V →+ Y) :
    (q.comp P.subtype).range = P.map q := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The fibres of the map on a subgroup all have the order of its kernel. -/
private theorem card_image_mul_ker (P : AddSubgroup V) (q : V →+ Y) :
    Nat.card (P.map q) * Nat.card ↥(P ⊓ q.ker) = Nat.card P := by
  let e : (q.comp P.subtype).ker ≃ ↥(P ⊓ q.ker) :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← range_restrict, ← Nat.card_congr e, ← AddSubgroup.index_ker,
    AddSubgroup.index_mul_card]

/-- The same order can instead be computed by adding the kernel to P. -/
private theorem card_image_mul_full_ker (P : AddSubgroup V) (q : V →+ Y) :
    Nat.card (P.map q) * Nat.card q.ker = Nat.card ↥(P ⊔ q.ker) := by
  have he : (P ⊔ q.ker).map q = P.map q := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨u, hu, w, hw, rfl⟩ := AddSubgroup.mem_sup.mp hv
      refine ⟨u, hu, ?_⟩
      rw [map_add, show q w = 0 from hw, add_zero]
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, (le_sup_left : P ≤ P ⊔ q.ker) hv, rfl⟩
  have h := card_image_mul_ker (P ⊔ q.ker) q
  rw [he, inf_eq_right.mpr le_sup_right] at h
  exact h

/-- Multiplicative form of (14). Taking base-p logarithms subtracts the
orders of ker(qn) and P from the full length plus the small image length.
No division of natural numbers is needed. -/
theorem complementary_size [Finite V] (hB : Perfect B)
    (P : AddSubgroup V) (qn : V →+ Y) (qm : V →+ Z)
    (hcomp : qm.ker = perp B qn.ker) :
    Nat.card ((perp B P).map qn) * Nat.card qn.ker * Nat.card P =
      Nat.card V * Nat.card (P.map qm) := by
  have hv := hB.card (perp B P ⊔ qn.ker)
  rw [perp_sup, hB.double_perp, ← hcomp] at hv
  rw [card_image_mul_full_ker, ← hv, ← card_image_mul_ker P qm]
  ring

/-- On any subgroup, maps with equal kernels have equally many outputs. -/
theorem card_image_eq_of_ker (S : AddSubgroup F) (f : F →+ Y) (g : F →+ Z)
    (hk : ∀ x ∈ S, f x = 0 ↔ g x = 0) :
    Nat.card (S.map f) = Nat.card (S.map g) := by
  have he : (f.comp S.subtype).ker = (g.comp S.subtype).ker := by
    ext x
    exact hk x.val x.property
  rw [← range_restrict, ← range_restrict, ← AddSubgroup.index_ker,
    ← AddSubgroup.index_ker, he]

variable {N M : Type*} [AddCommGroup N] [AddCommGroup M]

/-- The upper bound from just the complementary image and the obstruction
tests. Here qn and qm are the two reductions of the primitive module. The
hypotheses hzero and htest supply the cyclic compatibility (6) first on
the zero coarse fibre and then on the targets for (17). The first conjunct
inside htest is exactly the integrality test (18). -/
theorem count_from_dual_tests [Finite V] [Finite Y] [Finite Z] [Finite Q]
    (hB : Perfect B) (c : F →+ H) (z : F →+ V) (C : H →+ H →+ A)
    (L : F →+ Y) (Lh : H →+ Z) (J : H →+ H) (q : H →+ Q)
    (qn : V →+ N) (qm : V →+ M)
    (hc : Function.Surjective c) (hq : Function.Surjective q)
    (hker : q.ker = J.range)
    (hdual : perp B z.range = c.ker.map z)
    (hsplit : ∀ f g, C (c f) (c g) + B (z f) (z g) = 0)
    (hcomp : qm.ker = perp B qn.ker)
    (hzero : ∀ x, c x = 0 → (L x = 0 ↔ qn (z x) = 0))
    (htest : ∀ f, Lh f = 0 → ∃ v,
      (∀ G, z G ∈ qm.ker → C (J f) (c G) + B v (z G) = 0) ∧
      (∀ T, c T = J f → v - z T ∈ qn.ker → L T = 0)) :
    Nat.card L.range * Nat.card qn.ker * Nat.card z.range ≤
      Nat.card V * Nat.card (z.range.map qm) * Nat.card Q * Nat.card Lh.range := by
  have hlift (f : H) (hf : Lh f = 0) : ∃ T, c T = J f ∧ L T = 0 := by
    obtain ⟨v, hobs, hgood⟩ := htest f hf
    rw [hcomp] at hobs
    obtain ⟨T, hT, hv⟩ := (lift_iff hB c z C hc hdual hsplit qn.ker (J f) v).mpr hobs
    exact ⟨T, hT, hgood T hT hv⟩
  have himage : Nat.card (c.ker.map L) = Nat.card ((perp B z.range).map qn) := by
    rw [hdual, AddSubgroup.map_map]
    exact card_image_eq_of_ker c.ker L (qn.comp z) hzero
  have h := count_of_lifts c L Lh J q hc hq hker hlift
  rw [himage] at h
  rw [← complementary_size hB z.range qn qm hcomp]
  calc
    _ ≤ (Nat.card ((perp B z.range).map qn) * Nat.card Q * Nat.card Lh.range) *
        Nat.card qn.ker * Nat.card z.range :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
    _ = _ := by ring

/-- Closing the count after the order substitutions in the preceding
theorem. The terms are the primitive image length from (13), the small
image length from (15), the reflection formula and the lower bound (7).
The index exponent d cancels. In the affine application d = Q². -/
theorem close_count {p D N n m d Rn Rm L Lh : ℕ} (hp : 0 < p)
    (hsum : n + m = N)
    (hreflect : Rn + N * D / 2 = n * D + Rm)
    (hupper : L * p ^ (m * D) * p ^ (N * D / 2 + d) ≤
      p ^ (N * D) * p ^ Rm * p ^ d * Lh)
    (hlower : p ^ Rn * Lh ≤ L) :
    L = p ^ Rn * Lh := by
  refine le_antisymm ?_ hlower
  have hpow : p ^ (N * D) * p ^ Rm * p ^ d =
      p ^ Rn * p ^ (m * D) * p ^ (N * D / 2 + d) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    have hn := congrArg (fun t => t * D) hsum
    dsimp only at hn
    rw [Nat.add_mul] at hn
    omega
  rw [hpow] at hupper
  have h : L * (p ^ (m * D) * p ^ (N * D / 2 + d)) ≤
      p ^ Rn * Lh * (p ^ (m * D) * p ^ (N * D / 2 + d)) := by
    calc
      _ = L * p ^ (m * D) * p ^ (N * D / 2 + d) := by ring
      _ ≤ _ := hupper
      _ = _ := by ring
  exact le_of_mul_le_mul_right h (by positivity)

section CharacterSums

open Finset

variable {X W I J R : Type*} [AddCommGroup X] [AddCommGroup W] [CommRing R]
  [Fintype X] [Fintype W] [Fintype I] [Fintype J]

/-- Evaluation of a group-ring element at a character. -/
def eval (χ : X → R) (f : X → R) : R := ∑ x, f x * χ x

/-- Identity coefficient of the product of two group-ring elements. -/
def coeff (f g : X → R) : R := ∑ x, f x * g (-x)

/-- Sum coefficients over the fibres of the board projection. -/
def push [DecidableEq W] (c : X → W) (f : X → R) (w : W) : R :=
  ∑ x, if c x = w then f x else 0

/-- Orthogonality applied to the convolution product. -/
theorem eval_sum [DecidableEq X] (χ : I → X → R) (d : R)
    (hχ : ∀ i x y, χ i (x + y) = χ i x * χ i y)
    (hortho : ∀ x, (∑ i, χ i x) = if x = 0 then d else 0)
    (f g : X → R) :
    (∑ i, eval (χ i) f * eval (χ i) g) = d * coeff f g := by
  unfold eval coeff
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  rw [sum_comm]
  calc
    _ = ∑ y, (f x * g y) * (∑ i, χ i (x + y)) := by
      refine sum_congr rfl ?_
      intro y _
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro i _
      rw [hχ]
      ring
    _ = _ := by
      rw [sum_eq_single (-x)]
      · rw [hortho, if_pos (add_neg_cancel x)]
        ring
      · intro y _ hy
        have hn : x + y ≠ 0 := by
          intro hz
          apply hy
          calc
            y = -x + (x + y) := by abel
            _ = -x := by rw [hz, add_zero]
        rw [hortho, if_neg hn, mul_zero]
      · simp

/-- Cleared-denominator version of (12), with the primitive characters
still listed individually. The coarse characters are indexed by I and the
primitive ones by J. On the two affine boards the orthogonality constants
d and e are q² and Q² respectively. The identification of the final sum
with a sum of field traces is a separate arithmetic step. -/
theorem split_characters [DecidableEq X] [DecidableEq W]
    (c : X → W) (χ : I ⊕ J → X → R) (ψ : I → W → R) (d e : R)
    (hχ : ∀ i x y, χ i (x + y) = χ i x * χ i y)
    (hψ : ∀ i x y, ψ i (x + y) = ψ i x * ψ i y)
    (hfine : ∀ x, (∑ i, χ i x) = if x = 0 then d else 0)
    (hsmall : ∀ w, (∑ i, ψ i w) = if w = 0 then e else 0)
    (hcompat : ∀ i x, χ (.inl i) x = ψ i (c x))
    (f g : X → R) :
    d * coeff f g = e * coeff (push c f) (push c g) +
      ∑ j, eval (χ (.inr j)) f * eval (χ (.inr j)) g := by
  have hp (i : I) (a : X → R) : eval (χ (.inl i)) a = eval (ψ i) (push c a) := by
    unfold eval push
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro x _
    rw [sum_eq_single (c x)]
    · rw [if_pos rfl, hcompat]
    · intro w _ hw
      rw [if_neg (Ne.symm hw), zero_mul]
    · simp
  rw [← eval_sum χ d hχ hfine, Fintype.sum_sum_type]
  simp_rw [hp]
  rw [eval_sum ψ e hψ hsmall]

end CharacterSums

end SmithLift
