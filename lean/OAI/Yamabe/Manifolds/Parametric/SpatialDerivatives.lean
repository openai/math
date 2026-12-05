module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace OAI

/-!
# Smooth dependence on a vector variable; continuous dependence on parameters

`Parametric n f p x` says that, near `(p,x)`, all *spatial* derivatives up to
order `n` exist and are jointly continuous in space and the parameter.
This is a building block for defining smooth spaces in the project.
-/

public section

open Filter
open scoped Topology

namespace Yamabe.Manifolds

variable {P E F : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Parameter-continuous, spatially smooth near the given point. -/
@[expose]
def Parametric (n : ℕ∞) (f : P → E → F) (p : P) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 (p, x), ContDiffAt ℝ n (f y.1) y.2 ∧
    ∀ m : ℕ, ↑m ≤ n →
      ContinuousAt (fun z : P × E => iteratedFDeriv ℝ m (f z.1) z.2) y

end Yamabe.Manifolds

end

end OAI
