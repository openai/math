module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Permit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.DD
public import OAI.NumberTheory.Langlands.Panel.PanelBundle

/-! # Realized two-scale requests -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

/-- Required precision for arena grading errors, as a function of scale. -/
def tol (n : ℕ) : ℝ := ((n : ℝ) ^ 100)⁻¹

/-- Incidence realization compatible with Gaussian pages. -/
structure PanelData (Ω : Type) [Finite Ω] (n : ℕ) {s b : Board} (link : Link s b)
    extends Panel.Bundle Ω where
  sparse : panel.Sparse
  dd : DD (len C) link (tol n) (tol (2 ^ n))

/-- Statement of realizability, with arbitrary finite alphabet and positive rate. -/
def PanelPermit : Permit :=
  fun n _ _ link => ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (rate : ℝ),
    0 < rate → ∃ d : PanelData Ω n link, d.panel.rate = rate

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
