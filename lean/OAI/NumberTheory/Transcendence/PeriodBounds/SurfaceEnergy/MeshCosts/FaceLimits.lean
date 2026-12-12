module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceConvergence

/-!
# Limits on one face
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology
universe u v

variable {κ : Type u} {X : κ → Type v} [∀ i, MetricSpace (X i)]
  {U : Ultrafilter κ} {o : ∀ i, X i}

structure FaceLimits (B : ∀ i, Form (X i)) (d : (ℂ → UL U o) → ℝ) : Prop where
  limit {f : ℂ → UL U o} {A : ∀ i, ℂ → X i} (h : PanelConvergence A f) :
    Tendsto (fun i => (B i).total (A i) patch) U (𝓝 (d f))
  lsc {f : ℂ → UL U o} {A : ∀ i, ℂ → X i} (h : Tow A f)
    (b : Bool) {g} (hg : Good g) :
    ∃ r, energy g f patch + (if b then -d f else d f) ≤ r ∧
      Tendsto (fun i => (B i).faceJ b g (A i)) U (𝓝 r)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
