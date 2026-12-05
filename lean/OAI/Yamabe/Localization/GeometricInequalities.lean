module

public import OAI.Yamabe.Localization.HybridGeometry
public import OAI.Yamabe.Localization.SignDef
public import OAI.Yamabe.Localization.TransitionEstimate
public import OAI.Yamabe.Manifolds.Riemannian.Christoffel

namespace OAI

/-!
The geometric assumptions control the mass of the calibrated region and the errors introduced
by the cutoffs.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Localization

open Manifolds Monopole MeasureTheory Set
open scoped Yamabe.NormedInstances

/-- Volume in the exact geometry. -/
def Energy.volumeTarget : ℝ := 8 * Real.pi ^ 2

namespace HybridGeometry

open Energy (volumeTarget)

venues X E

/-- Alternatives allowed at a point with small marker. -/
def ControlledAt (b : HybridGeometry X) (ν C : ℝ) (x : X) (d r : ℝ) : Prop :=
  (b.σ x = 1 ∧ ((TwistedAlmostKahler.torsion (b.g x) (b.kahlerData x)).norm ≤ ν ∨ r = 1)) ∨
  (b.σ x = 0 ∧ (max 0 (-b.g.scalar x)) ^ 2 ≤ C * d)

/-- Marker hypotheses concerning splicing; no smallness or propagation conditions. -/
structure CutoffControl (b : HybridGeometry X) (ν C : ℝ) (d r : X → ℝ) : Prop where
  inside (x) : 0 < b.σ x → Inside x
  d_nonneg (x) : 0 ≤ d x
  d_integrable : Integrable d b.g.volumeMeasure
  r_mem (x) : r x ∈ Icc (0 : ℝ) 1
  r_measurable : Measurable r
  clear (x) : d x < 1 → b.ControlledAt ν C x (d x) (r x)

/--
Quantitative intrinsic hypotheses for the energy estimates.

* ν: maximum torsion allowed outside ramp and dark
* C: geometry bound
* ε: tiny positive guard (typically site-dependent, e.g. varies as exp(−DR) with D)
* e: tiny nonnegative slack
-/
structure CutoffEstimates (b : HybridGeometry X) (ν C ε e : ℝ) (d r : X → ℝ) : Prop
    extends CutoffControl b ν C d r where
  mass_lo : volumeTarget / 2 ≤ ∫ x, b.energyCutoff x ∂b.g.volumeMeasure
  mass_hi : (∫ x, b.energyCutoff x ∂b.g.volumeMeasure) ≤ volumeTarget + e * ε
  errorBound : (∫ x, d x ∂b.g.volumeMeasure) ≤ e * ε
  transitionEstimate : TransitionSobolev b.g r (e / ε)
  signInequality : SignInequality b.g {x | 0 < b.σ x} (fun x => (b.kahlerData x).axis) C ε

/-- Dirty calibrated geometry. -/
def GeometricEstimates (b : HybridGeometry X) (ν C ε e : ℝ) : Prop :=
  ∃ d r, b.CutoffEstimates ν C ε e d r

/-- Dirty calibrated geometry for releasing the guard. -/
def VanishingTransitionMarker (b : HybridGeometry X) (ν C ε e : ℝ) : Prop :=
  ∃ d, b.CutoffEstimates ν C ε e d 0

/-- FullyCalibrated calibrated geometry for the initial evaluation. -/
structure FullyCalibrated (b : HybridGeometry X) (ν C ε e : ℝ) : Prop where
  σ (x) : b.σ x = 1
  vol : (∫ _x, (1 : ℝ) ∂b.g.volumeMeasure) = volumeTarget
  strong_zero : ∃ r, b.CutoffEstimates ν C ε e 0 r

end HybridGeometry
end Yamabe.Localization

end

end OAI
