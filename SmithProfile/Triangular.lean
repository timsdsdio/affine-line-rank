import AffineRank
import Mathlib.LinearAlgebra.Quotient.Card

/-!
# Section 2. Triangular reduction at arbitrary precision

Work over ZMod m with m independent of the prime defining the board.
The range of the actual matrix modulo m is compared with a product of
cyclic images. The inequality is unconditional. Equality uses an explicit
extension condition on the kernels of the cyclic operators.
-/

noncomputable section
namespace SmithTriangular
open AffineRank LinearMap

private theorem split_card {R X Y : Type} [CommRing R] [AddCommGroup X]
    [Module R X] [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y) :
    Nat.card X = Nat.card (ker f) * Nat.card (range f) := by
  rw [Submodule.card_eq_card_quotient_mul_card (ker f),
    Nat.card_congr f.quotKerEquivRange.toEquiv]

private theorem project_card {R X Y : Type} [CommRing R] [AddCommGroup X]
    [Module R X] [AddCommGroup Y] [Module R Y]
    (U : Submodule R X) (f : X →ₗ[R] Y) :
    Nat.card U = Nat.card (U.map f) * Nat.card ↥(U ⊓ ker f : Submodule R X) := by
  let e : ker (f.domRestrict U) ≃ ↥(U ⊓ ker f : Submodule R X) :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [split_card (f.domRestrict U), Nat.card_congr e, range_domRestrict, mul_comm]

variable (p k m : ℕ) [Fact p.Prime]

/-- Matrix entries over Z/m, with the same actual rows as the rank theorem. -/
def matrix : Matrix (Normal p k × ZMod (p^k)) (Pt (p^k)) (ZMod m) :=
  Matrix.of fun row x => if dot row.1.val x = row.2 then 1 else 0

/-- Product of the first i point differences as evaluated at direction j. -/
def filterAt : ℕ → ℕ → Module.End (ZMod m) (E m (p^k))
  | 0, _ => 1
  | i+1, j => filterAt i j * diff m (det (normal p (p^k) i) (normal p (p^k) j))

omit [Fact p.Prime] in
theorem earlier (i j : ℕ) (h : j < i) : filterAt p k m i j = 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [filterAt]
    by_cases e : i = j
    · subst j
      have hd (v : Pt (p^k)) : det v v = 0 := by unfold det; ring
      have hs : shift m (0 : ZMod (p^k)) = 1 := by
        apply LinearMap.ext
        intro f
        funext z
        change f (z - 0) = f z
        rw [sub_zero]
      rw [hd, diff, hs, sub_self, mul_zero]
    · rw [ih (by omega), zero_mul]

abbrev Lines := Fin (dirs p k) → E m (p^k)

/-- At stage i each block has been differenced along the first i directions. -/
def measure (i : ℕ) : V m (p^k) →ₗ[ZMod m] Lines p k m :=
  LinearMap.pi fun j => (filterAt p k m i j.val).comp (block m (normal p (p^k) j.val))

theorem measure_apply (i : ℕ) (f : V m (p^k)) (j : Fin (dirs p k)) :
    measure p k m i f j = filterAt p k m i j.val (block m (normal p (p^k) j.val) f) := rfl

theorem step (i : ℕ) (f : V m (p^k)) :
    measure p k m (i+1) f = measure p k m i (H m (normal p (p^k) i) f) := by
  funext j
  rw [measure_apply, measure_apply, filterAt, Module.End.mul_apply, block_H]

def imageAt (i : ℕ) := range (measure p k m i)
def select (i : Fin (dirs p k)) : Lines p k m →ₗ[ZMod m] E m (p^k) := LinearMap.proj i

def cyclic (i : ℕ) := range (filterAt p k m i i)
def invisible (i : Fin (dirs p k)) :=
  imageAt p k m i.val ⊓ ker (select p k m i)

theorem split (i : Fin (dirs p k)) :
    Nat.card (imageAt p k m i.val) =
    Nat.card (cyclic p k m i.val) * Nat.card (invisible p k m i) := by
  obtain ⟨L, hL, _⟩ := exists_lift m _ (normal_unit p (p^k) i.val)
  have h : (imageAt p k m i.val).map (select p k m i) = cyclic p k m i.val := by
    rw [imageAt, ← range_comp]
    change range ((filterAt p k m i.val i.val).comp (block m (normal p (p^k) i.val))) = _
    apply range_comp_of_range_eq_top
    exact range_eq_top.mpr (fun y => ⟨L y, hL y⟩)
  rw [project_card _ (select p k m i), h]
  rfl

theorem included (i : Fin (dirs p k)) :
    imageAt p k m (i.val+1) ≤ invisible p k m i := by
  rintro _ ⟨f, rfl⟩
  constructor
  · exact ⟨_, (step p k m i.val f).symm⟩
  · change measure p k m (i.val+1) f i = 0
    rw [measure_apply, earlier _ _ _ _ _ (Nat.lt_succ_self _)]
    rfl

/-- A lift of an annihilated cyclic input at i to a source having zero
filtered output everywhere. The paper's extension condition plus the
divisibility of the later filters by the diagonal one imply this property. -/
def Extension : Prop :=
  ∀ (i : Fin (dirs p k)) (g : E m (p^k)), filterAt p k m i.val i.val g = 0 →
    ∃ G : V m (p^k), block m (normal p (p^k) i.val) G = g ∧ measure p k m i.val G = 0

theorem exact_step (lift : Extension p k m) (i : Fin (dirs p k)) :
    invisible p k m i = imageAt p k m (i.val+1) := by
  apply le_antisymm _ (included p k m i)
  rintro _ ⟨⟨f, rfl⟩, hz⟩
  let v := normal p (p^k) i.val
  obtain ⟨G, hG, hzero⟩ := lift i (block m v f) hz
  have corr : f - G ∈ range (H m v) := by
    rw [range_H m v (normal_unit p (p^k) i.val), mem_ker, map_sub, hG, sub_self]
  obtain ⟨g, hg⟩ := corr
  refine ⟨g, ?_⟩
  rw [step, show H m (normal p (p^k) i.val) g = _ from hg, map_sub, hzero, sub_zero]

theorem matrix_apply (f : V m (p^k)) (v : Normal p k) (z : ZMod (p^k)) :
    (matrix p k m).mulVecLin f (v, z) = block m v.val f z := by
  simp [Matrix.mulVec, dotProduct, matrix, block, ite_mul]

/-- The ordered blocks and the literal incidence matrix give exactly the
same zero measurements. This avoids assuming a preferred order of the rows. -/
theorem matrix_ker (hk : 0 < k) :
    ker (matrix p k m).mulVecLin = ker (measure p k m 0) := by
  ext f
  rw [mem_ker, mem_ker]
  constructor
  · intro hf
    funext i z
    let v := normal p (p^k) i.val
    have hv := (normal_image p k hk v).mp ⟨i, rfl⟩
    change block m v f z = 0
    rw [← matrix_apply p k m f ⟨v, hv⟩ z, hf]
    rfl
  · intro hf
    funext r
    obtain ⟨v, z⟩ := r
    obtain ⟨i, hi⟩ := (normal_image p k hk v.val).mpr v.property
    rw [matrix_apply, ← hi]
    exact congrFun (congrFun hf i) z

theorem matrix_card (hk : 0 < k) :
    Nat.card (range (matrix p k m).mulVecLin) = Nat.card (imageAt p k m 0) := by
  rw [← Nat.card_congr (matrix p k m).mulVecLin.quotKerEquivRange.toEquiv,
    matrix_ker p k m hk]
  exact Nat.card_congr (measure p k m 0).quotKerEquivRange.toEquiv

theorem terminal : imageAt p k m (dirs p k) = ⊥ := by
  apply range_eq_bot.mpr
  apply LinearMap.ext
  intro f
  funext j
  rw [measure_apply, earlier _ _ _ _ _ j.isLt]
  rfl

/-- Equation (4) before taking logarithms. Use m = p^r for any r. -/
theorem lower_bound [NeZero m] (hk : 0 < k) :
    (∏ i ∈ Finset.range (dirs p k), Nat.card (cyclic p k m i)) ≤
      Nat.card (range (matrix p k m).mulVecLin) := by
  have partial_bound (n : ℕ) (hn : n ≤ dirs p k) :
      (∏ i ∈ Finset.range n, Nat.card (cyclic p k m i)) * Nat.card (imageAt p k m n) ≤
      Nat.card (imageAt p k m 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      let a : Fin (dirs p k) := ⟨n, hn⟩
      apply le_trans _ (ih (by omega))
      rw [Finset.prod_range_succ, mul_assoc]
      apply Nat.mul_le_mul_left
      rw [show Nat.card (imageAt p k m n) = _ from split p k m a]
      apply Nat.mul_le_mul_left
      exact Nat.card_le_card_of_injective (Submodule.inclusion (included p k m a))
        (Submodule.inclusion_injective _)
  rw [matrix_card p k m hk]
  have h := partial_bound (dirs p k) le_rfl
  rw [terminal, Nat.card_unique, mul_one] at h
  exact h

/-- The matching upper bound conditional on the extension step. -/
theorem equality_of_extension (hk : 0 < k) (lift : Extension p k m) :
    Nat.card (range (matrix p k m).mulVecLin) =
      ∏ i ∈ Finset.range (dirs p k), Nat.card (cyclic p k m i) := by
  have partial_eq (n : ℕ) (hn : n ≤ dirs p k) :
      Nat.card (imageAt p k m 0) =
      (∏ i ∈ Finset.range n, Nat.card (cyclic p k m i)) * Nat.card (imageAt p k m n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      let a : Fin (dirs p k) := ⟨n, hn⟩
      rw [ih (by omega), show Nat.card (imageAt p k m n) = _ from split p k m a,
        exact_step p k m lift a, Finset.prod_range_succ, mul_assoc]
  rw [matrix_card p k m hk, partial_eq (dirs p k) le_rfl, terminal, Nat.card_unique, mul_one]

end SmithTriangular
