module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# The trace norm for real symmetric 2×2 matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

/-- Spectral diameter of the matrix with diagonal x,y and off-diagonal 2k. -/
def spread2 (x y k : ℝ) : ℝ := √((x - y)^2 + (4*k)^2)

/-- Nuclear norm of the same matrix. See `pauli_spec`. -/
def pauli (x y k : ℝ) : ℝ := max |x+y| (spread2 x y k)

lemma spread2_sq (x y k : ℝ) : spread2 x y k ^ 2 = (x - y)^2 + (4*k)^2 :=
  Real.sq_sqrt (by positivity)

lemma pauli_ge (x y k : ℝ) : 4 * k ≤ pauli x y k := by
  refine le_trans ?_ (le_max_right ..)
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
private lemma norm2 (u v : ℝ) (h : v ≤ u) :
    |u| + |v| = max |u + v| (u - v) := by
  rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg]
  grind

/-- `pauli` equals the sum of absolute roots (with multiplicity) of the
characteristic polynomial. Here nuclear norm for a real symmetric matrix
has the usual definition "sum of absolute eigenvalues". -/
theorem pauli_spec (x y k : ℝ) :
    ∃ u v : ℝ, (∀ t, (t-x)*(t-y) - (2*k)^2 = (t-u)*(t-v)) ∧ |u| + |v| = pauli x y k := by
  let s := spread2 x y k
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have e : s^2 = (x-y)^2 + (4*k)^2 := spread2_sq ..
  refine ⟨(x+y+s)/2, (x+y-s)/2, fun t => ?_, ?_⟩
  · linear_combination e / 4
  · rw [norm2 _ _ (by linarith)]
    unfold pauli
    change _ = max |x+y| s
    ring_nf


/-- Two rational pins in the test disc of radius 2. Their direction
varies; near full radius, the resulting projection sweeps the traceless
unit circle in testing the nuclear norm. -/
structure Jet.Dial where
  a : ℚ
  b : ℚ
  small : a^2 + b^2 < 4

end OAI.NumberTheory.Langlands.HeckeLFunctions
