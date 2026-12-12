module

public import OAI.Yamabe.LowerBound.AngularSubspace
public import OAI.Yamabe.MetricCollapse.CometricFamily
public import OAI.Yamabe.Surgery.Pants.CollarData
public import OAI.Yamabe.Surgery.Pants.SurfaceModel
public import OAI.Yamabe.Manifolds.Riemannian.Christoffel
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity

/-!
Conditions on a family of cometrics that stretches the cusp ends of a pair of pants.
-/

namespace OAI

public section
noncomputable section

open Yamabe.Manifolds Filter Topology Set
open scoped Yamabe.NormedInstances

namespace Yamabe.LowerBound

open MetricCollapse Surgery Pants Klein

/-- A family of hyperbolic metrics extending beyond the cuffs. Collapse is angular in the
collar of radius ρ and active up to radius 2δ. Beyond radius 3δ the decomposition uses
no vertical directions. -/
structure StretchedFamily (ρ δ : ℝ) (s : FamilyField Pants) : Prop where
  ρ_lt : ρ < width
  δ_pos : 0 < δ
  δ_lt : 3 * δ < ρ
  initiallyPositive (x) : InitiallyPositive (s x)
  collapse_on_cuff (i) {z : ℝ × ℝ} (h : -width < z.1) (h' : z.1 < ρ) :
    LocalDecomposition angularSubspace (s.pull (cuffL i)) z (z.1 ≤ 2 * δ)
  decomposition_interior {f : ℝ × ℝ → Pants} {z} (hf : LocalDiffeomorphismAt ⊤ f z) (h : 3 * δ < boundary (f z)) :
    LocalDecomposition ⊥ (s.pull f) z False
  decomposition_frozen {f : ℝ × ℝ → Pants} {z} (hf : LocalDiffeomorphismAt ⊤ f z) :
    LocalDecomposition ⊥ (s.freeze.pull f) z False
  eval_zero (x N) : s x N 0 = 0
  initial_scaling (x t) : s x 0 t = t • s x 0 1
  regular_metric (N) : (s.metric N).SmoothMetric ⊤
  volume_le (N) : (s.metric N).volumeMeasure univ ≤ ENNReal.ofReal (2 * Real.pi)
  scalar_eq (N x) : (s.metric N).scalar x = -2

/-- We can choose `δ` arbitrarily small after fixing `ρ`. -/
@[expose] def AdmitsStretch : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ρ < width ∧
    ∀ δ : ℝ, 0 < δ → 3 * δ < ρ → ∃ s, StretchedFamily ρ δ s

end Yamabe.LowerBound

end

end

end OAI
