module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyEstimates

/-!
# Pointwise energy-density transformation input
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open scoped ContDiff
universe u

class Sway : Prop where
  dir {X : Type u} [MetricSpace X] (f : ℂ → X)
    {e : ℂ → ℂ} {z} (he : ContDiffAt ℝ 1 e z) (hd : (fderiv ℝ e z).det ≠ 0)
    {g g' : ℂ → Op} (hg : (g z).det ≠ 0) (hg' : (g' (e z)).det ≠ 0)
    {a : ℝ} (ha : 0 < a)
    (h : ∀ v, ‖g' (e z) (fderiv ℝ e z v)‖ = a * ‖g z v‖) :
    dirichlet g (f ∘ e) z = dirichlet g' f (e z) * |(fderiv ℝ e z).det|
  jac {X : Type u} [MetricSpace X] (f : ℂ → X)
    {e : ℂ → ℂ} {z} (he : ContDiffAt ℝ 1 e z) (hd : (fderiv ℝ e z).det ≠ 0) :
    mapJac (f ∘ e) z = mapJac f (e z) * |(fderiv ℝ e z).det|

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
