import AffineRank.Basic

/-! # Fiber sums, tangential differences, and sections

Point masses give all the identities below by linearity. Along a single fiber,
telescoping consecutive point-mass differences reaches every point of that fiber.
This argument uses no division by the fiber size.
-/

noncomputable section
namespace AffineRank
open LinearMap

variable {p q : ℕ}

private lemma move_single (u x : Pt q) (a : ZMod p) :
    move p u (Pi.single x a) = Pi.single (x + u) a := by
  funext y
  change (Pi.single x a : V p q) (y - u) = _
  simp only [Pi.single_apply, sub_eq_iff_eq_add]

private lemma shift_single (d z : ZMod q) (a : ZMod p) :
    shift p d (Pi.single z a) = Pi.single (z + d) a := by
  funext y
  change (Pi.single z a : E p q) (y - d) = _
  simp only [Pi.single_apply, sub_eq_iff_eq_add]

private lemma choose_section {v : Pt q} (hv : v.1 = 1 ∨ v.2 = 1) :
    ∃ u : Pt q, dot v u = 1 := by
  rcases hv with h | h
  · exact ⟨(1, 0), by simp [dot, h]⟩
  · exact ⟨(0, 1), by simp [dot, h]⟩

variable [NeZero q]

private lemma block_single (v x : Pt q) (a : ZMod p) :
    block p v (Pi.single x a) = Pi.single (dot v x) a := by
  funext z
  change (∑ y : Pt q, if dot v y = z then (Pi.single x a : V p q) y else 0) = _
  rw [Finset.sum_eq_single x]
  · simp [Pi.single_apply, eq_comm]
  · intro y _ hy
    simp [hy]
  · simp

private lemma block_move (p : ℕ) (v u : Pt q) (f : V p q) :
    block p v (move p u f) = shift p (dot v u) (block p v f) := by
  induction f using Pi.single_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single x a =>
    rw [move_single, block_single, block_single, shift_single]
    have hd : dot v (x + u) = dot v x + dot v u := by
      simp only [dot, Prod.fst_add, Prod.snd_add]
      ring
    rw [hd]

/-- Translating along a line with normal v shifts the w-block by det(v,w). -/
theorem block_H (p : ℕ) (v w : Pt q) (f : V p q) :
    block p w (H p v f) = diff p (det v w) (block p w f) := by
  change block p w (move p (-v.2, v.1) f - f) =
    shift p (det v w) (block p w f) - block p w f
  have hd : dot w (-v.2, v.1) = det v w := by
    simp only [dot, det]
    ring
  rw [map_sub, block_move, hd]

/-- Linear extension of the map sending a point mass at z to one at z • u. -/
private def sectionMap (p : ℕ) (u : Pt q) : E p q →ₗ[ZMod p] V p q :=
  LinearMap.lsum (ZMod p) (fun _ : ZMod q => ZMod p) (ZMod p)
    (fun z => LinearMap.single (ZMod p) (fun _ : Pt q => ZMod p) (z • u))

private lemma section_single (u : Pt q) (z : ZMod q) (a : ZMod p) :
    sectionMap p u (Pi.single z a) = Pi.single (z • u) a := by
  unfold sectionMap
  rw [LinearMap.lsum_piSingle]
  rfl

private lemma section_right_inv (v u : Pt q) (hu : dot v u = 1) (f : E p q) :
    block p v (sectionMap p u f) = f := by
  induction f using Pi.single_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single z a =>
    have hd : dot v (z • u) = z := by
      calc
        dot v (z • u) = z * dot v u := by
          simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        _ = z := by rw [hu, mul_one]
    rw [section_single, block_single, hd]

private lemma section_shift (u : Pt q) (f : E p q) :
    sectionMap p u (shift p 1 f) = move p u (sectionMap p u f) := by
  induction f using Pi.single_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single z a => rw [shift_single, section_single, section_single, move_single, add_smul, one_smul]

/-- The chosen section respects differences in every output block, even if the
induced shift in that block is by a nonunit. -/
theorem exists_lift (p : ℕ) (v : Pt q) (hv : v.1 = 1 ∨ v.2 = 1) :
    ∃ L : E p q →ₗ[ZMod p] V p q, (∀ f, block p v (L f) = f) ∧
      ∀ w : Pt q, ∃ d : ZMod q, ∀ f, block p w (L (N p q f)) = diff p d (block p w (L f)) := by
  obtain ⟨u, hu⟩ := choose_section hv
  refine ⟨sectionMap p u, section_right_inv v u hu, fun w => ⟨dot w u, fun f => ?_⟩⟩
  change block p w (sectionMap p u (shift p 1 f - f)) =
    shift p (dot w u) (block p w (sectionMap p u f)) - block p w (sectionMap p u f)
  rw [map_sub, map_sub, section_shift, block_move]

omit [NeZero q] in
private lemma steps_mem (v x : Pt q) (a : ZMod p) (n : ℕ) :
    (Pi.single (x + (n : ZMod q) • (-v.2, v.1)) a - Pi.single x a : V p q) ∈
      LinearMap.range (H p v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let y := x + (n : ZMod q) • (-v.2, v.1)
    have hstep : (Pi.single (y + (-v.2, v.1)) a - Pi.single y a : V p q) ∈
        LinearMap.range (H p v) := by
      refine ⟨Pi.single y a, ?_⟩
      change move p (-v.2, v.1) (Pi.single y a) - Pi.single y a = _
      rw [move_single]
    rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]
    have hsum := (LinearMap.range (H p v)).add_mem hstep ih
    dsimp only [y] at hsum
    rw [sub_add_sub_cancel] at hsum
    exact hsum

private lemma residual_mem (v u : Pt q) (hu : dot v u = 1) (f : V p q) :
    f - sectionMap p u (block p v f) ∈ LinearMap.range (H p v) := by
  induction f using Pi.single_induction with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    exact (LinearMap.range (H p v)).add_mem hf hg
  | single x a =>
    have hx : dot v x • u + det u x • (-v.2, v.1) = x := by
      unfold dot at hu
      apply Prod.ext
      · simp only [dot, det, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination x.1 * hu
      · simp only [dot, det, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination x.2 * hu
    rw [block_single, section_single]
    have hs := steps_mem v (dot v x • u) a (det u x).val
    rw [ZMod.natCast_zmod_val, hx] at hs
    exact hs

/-- On each fiber, differences along the tangent span all weights of sum zero. -/
theorem range_H (p : ℕ) (v : Pt q) (hv : v.1 = 1 ∨ v.2 = 1) :
    LinearMap.range (H p v) = LinearMap.ker (block p v) := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker, block_H]
    have hd : det v v = 0 := by
      unfold det
      ring
    rw [hd]
    change shift p 0 (block p v f) - block p v f = 0
    apply sub_eq_zero.mpr
    funext z
    exact congrArg (block p v f) (sub_zero z)
  · intro f hf
    obtain ⟨u, hu⟩ := choose_section hv
    rw [LinearMap.mem_ker] at hf
    simpa only [hf, map_zero, sub_zero] using residual_mem v u hu f

end AffineRank
