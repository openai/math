module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import OAI.Yamabe.Manifolds.TorusQuotient

namespace OAI

/-!
Hartley Fourier series on the flat torus. This uses **real** coefficients and the
orthonormal system of sine-plus-cosine waves.
-/

public section

noncomputable section

open Filter MeasureTheory Yamabe.Manifolds
open scoped Topology Real

namespace Yamabe.Sobolev

variable {ι : Type*} [Fintype ι]

/-- Hartley wave in mode `n`. -/
@[expose]
def cas (n : ι → ℤ) (t : UnitAddTorus ι) : ℝ :=
  (UnitAddTorus.mFourier n t).re + (UnitAddTorus.mFourier n t).im

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Hartley coefficient. -/
@[expose]
def hartleyCoefficient (f : UnitAddTorus ι → E) (n : ι → ℤ) : E :=
  ∫ x, cas n x • f x

/-- Hartley synthesis. -/
@[expose]
def synthesize (a : (ι → ℤ) → E) (t : UnitAddTorus ι) : E :=
  ∑' n, cas n t • a n

end Yamabe.Sobolev

end

end

end OAI
