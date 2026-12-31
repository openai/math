module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Algebra
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Numerical contact volume
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vol

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Closed integrating simplex (contrast strict `simplex`). -/
def region (w : ι → ℝ) (j : ℝ) : Set (ι → ℝ) :=
  {g | 0 ≤ g ∧ ∑ i, w i * g i ≤ j}

/-- Integrand of vol:integral, in terms of a degree functional `deg`.
Here `p` are the **hyperplane** classes (negative of the subline classes),
`r` is dimension of the product of projective bundles. -/
def integrand (r : ℕ) (deg : R →ₗ[ℝ] ℝ) (H : R) (p : ι → R) (g : ι → ℝ) : ℝ :=
  deg (dp r (H + ∑ i, g i • p i))

/-- Contact volume vol:integral. -/
def contact (r : ℕ) (deg : R →ₗ[ℝ] ℝ) (H : R) (p : ι → R)
    (w : ι → ℝ) (j : ℝ) : ℝ :=
  ∫ g in region w j, integrand r deg H p g

/-- Dimension of the product of projective bundles. -/
def dirDim (n : ι → ℕ) (d : ℕ) := d + ∑ i, (n i - 1)

end OAI.NumberTheory.Langlands.LatticeModifications.Vol
