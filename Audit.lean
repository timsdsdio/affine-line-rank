import AffineRank

/-!
A reader can check the statement below directly against the paper.
It uses only Mathlib vocabulary. None of the project definitions occur in the
statement, and the proof has to match it by definitional equality.
-/

theorem rank_as_printed (p k : ℕ) [Fact p.Prime] (hk : 0 < k) :
    let q := p^k
    let rows := {v : ZMod q × ZMod q // v.1 = 1 ∨ (v.2 = 1 ∧ p ∣ v.1.val)}
    let A : Matrix (rows × ZMod q) (ZMod q × ZMod q) (ZMod p) :=
      Matrix.of fun ⟨⟨(a,b),_⟩,z⟩ (x,y) => if a*x + b*y = z then 1 else 0
    A.rank =
      ∑ i ∈ Finset.range ((p+1) * p^(k-1)),
        (q - (i + (p-1) * ∑ h ∈ Finset.range (k-1), p^h * (i / ((p+1)*p^h)))) :=
  AffineRank.affine_line_rank p k hk

example : (AffineRank.incidence 2 3).rank = 30 := by
  rw [AffineRank.affine_line_rank 2 3 (by decide)]
  decide

example : (AffineRank.incidence 3 2).rank = 36 := by
  rw [AffineRank.affine_line_rank 3 2 (by decide)]
  decide

#print axioms AffineRank.affine_line_rank
#print axioms rank_as_printed

open Lean in
run_cmd do
  for decl in [``AffineRank.affine_line_rank, ``rank_as_printed] do
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
