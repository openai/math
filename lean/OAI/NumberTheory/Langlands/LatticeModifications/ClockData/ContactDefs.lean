module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.WidthDefs

/-!
# Numerical contact volume

Paper 4 `vol:sum`, `ct:nominal` (two slots; rank-one modifications).

In `vol:sum`, specializing to one panel per leg (also auxiliary projective panels),
use the ordinary product integral and substitute for the tangent Segre class by the
Euler sequence. Thus with panel hyperplane class `x` and dimension `n`, the index-`a`
class contributes `(-x)^a choose(n+a,a)`. The top power has degree 1. This gives our
formula `ClockData.contact`. It takes speeds and **signed** widths as input. The
normalized numerical volume is `ClockData.ctRR`, dividing out the squared scanner
volume and taking lengths as input.

Only numerical formulas here; interpreting degrees done elsewhere. See also
`WidthDefs` for the width convention.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

variable {Leg : Type} (c : ClockData Leg)

abbrev ContactIndex := (i : c.Panel) → Fin (c.dim i + 1)

variable [Fintype Leg] {R : Type*} [Field R]

/-- Sum of multi-indices. -/
def ctOrder (a : c.ContactIndex) := ∑ i, (a i).val

/-- Coefficient for one multi-index, per panel. -/
def ctPanel (n a : ℕ) (w H : R) : R :=
  w⁻¹ ^ (n + a) * (H ^ (n - a) / (n - a).factorial) * ((-1) ^ a * (n + a).choose a)

/-- Coefficient for one multi-index. -/
def ctCoeff (a : c.ContactIndex) (w H : c.Panel → R) : R :=
  ((c.totalDim + c.ctOrder a).factorial : R)⁻¹ * ∏ i, ctPanel (c.dim i) (a i) (w i) (H i)

/-- Contact volume, omitting overall `j^d` factor. `H` is signed width. -/
def contactRed (w H : c.Panel → R) (j : R) : R := by
  classical
  exact ∑ a : c.ContactIndex, j ^ c.ctOrder a * c.ctCoeff a w H

/-- Contact volume. `H` is signed width. -/
def contact (w H : c.Panel → R) (j : R) : R :=
  j ^ c.totalDim * c.contactRed w H j

variable [Algebra ℝ R]

/-- Normalized contact volume, omitting overall `j^d` factor. -/
def ctRed (r : Leg → ℝ) (w : c.Panel → R) (x : c.Jump → R) (j : R) : R :=
  c.contactRed w (c.signed (c.span x)) j / algebraMap ℝ R (c.vol r) ^ 2

/-- Normalized contact volume. -/
def ctRR (r : Leg → ℝ) (w : c.Panel → R) (x : c.Jump → R) (j : R) : R :=
  c.contact w (c.signed (c.span x)) j / algebraMap ℝ R (c.vol r) ^ 2

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
