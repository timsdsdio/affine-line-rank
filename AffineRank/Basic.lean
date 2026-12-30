import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# Point weights, intercept arrays and translations

Here q is the size of the coordinate ring. The coefficients of all linear
maps lie in ZMod p. Later modules specialize q to p^k for a prime p.
-/

noncomputable section
namespace AffineRank
open LinearMap Module
abbrev Pt (q : ℕ) := ZMod q × ZMod q
abbrev E (p q : ℕ) := ZMod q → ZMod p
abbrev V (p q : ℕ) := Pt q → ZMod p

/-- Number of normalized directions at depth k. -/
def dirs (p k : ℕ) := (p+1) * p^(k-1)

/-- The h = 0 term here corresponds to h = 1 in the printed formula. -/
def weight (p k i : ℕ) :=
  i + (p-1) * ∑ h ∈ Finset.range (k-1), p^h * (i / ((p+1)*p^h))

/-- Interleave the p first-chart residues and one second-chart residue. -/
def normal (p q i : ℕ) : Pt q :=
  let m := i / (p+1)
  let s := i % (p+1)
  if s < p then (1, ↑(p*m+s)) else (↑(p*m), 1)

variable {p q : ℕ}

def det (v w : Pt q) := v.1 * w.2 - v.2 * w.1
def dot (v x : Pt q) := v.1 * x.1 + v.2 * x.2

/-- Total determinant cost paid by block j after processing i blocks. -/
def cost (p q i j : ℕ) :=
  ∑ l ∈ Finset.range i, Nat.gcd q (det (normal p q l) (normal p q j)).val

/-- Shift point masses forward by d, hence evaluate the weights at z - d. -/
def shift (p : ℕ) (d : ZMod q) : Module.End (ZMod p) (E p q) where
  toFun f z := f (z - d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diff (p : ℕ) (d : ZMod q) := shift p d - 1
def N (p q : ℕ) := diff p (1 : ZMod q)
def move (p : ℕ) (u : Pt q) : Module.End (ZMod p) (V p q) where
  toFun f x := f (x - u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Difference along the direction perpendicular to the normal v. -/
def H (p : ℕ) (v : Pt q) := move p (-v.2, v.1) - 1

variable [NeZero q]

/-- For each intercept, sum the point weights on its line. -/
def block (p : ℕ) (v : Pt q) : V p q →ₗ[ZMod p] E p q where
  toFun f z := ∑ x : Pt q, if dot v x = z then f x else 0
  map_add' f g := by
    ext z
    simp [ite_add_ite, ← Finset.sum_add_distrib]
  map_smul' a f := by
    ext z
    simp [Finset.mul_sum]

end AffineRank
