module

public import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace OAI

/-!
# Continuous families of smooth Banach-space equations

In a parameter homotopy we require only the equation and its vertical first
derivative to depend continuously on the parameters. Sufficient regularity in the
*variable* for Sard etc. comes from smoothness on each fiber.

As with `ContinuousAt`, `SmoothFamilyAt` is a pointwise property; to assert it in
a neighborhood, use `∀ᶠ w in 𝓝 (p,x), SmoothFamilyAt f w.1 w.2`.
-/

@[expose] public section

open scoped ContDiff

namespace Yamabe.Degree

variable {P X Y : Type*} [TopologicalSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def SmoothFamilyAt (f : P → X → Y) (p : P) (x : X) : Prop :=
  ContDiffAt ℝ ∞ (f p) x ∧
    ContinuousAt (fun w : P × X => f w.1 w.2) (p,x) ∧
    ContinuousAt (fun w : P × X => fderiv ℝ (f w.1) w.2) (p,x)

end Yamabe.Degree

end

end OAI
