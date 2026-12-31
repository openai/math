module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.CanBound

/-!
# Coefficient sum cost
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Subunion
open Collapse MvPolynomial

/-- Sum of absolute values of coefficients (over ℚ).
Written explicitly to avoid norm instances. -/
def dot {σ : Type*} (p : MvPolynomial σ ℚ) : ℝ :=
  ∑ d ∈ p.support, ‖((p.coeff d : ℚ) : ℂ)‖

lemma dot_nonneg {σ : Type*} (p : MvPolynomial σ ℚ) : 0 ≤ dot p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

end OAI.NumberTheory.Langlands.LatticeModifications.Subunion
