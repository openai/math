module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.TriangleSurface

/-!
# Face charts lifted through a covering map
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set

variable {ι J S T : Type} [TopologicalSpace T]

/-- Facewise lift of `p` along `q`. -/
structure Lifts (p : ι → ℂ → S) (q : T → S) (ℓ : ι → ℂ → T) : Prop where
  continuous (i) : ContinuousOn (ℓ i) patch
  eq (i) : EqOn (q ∘ ℓ i) (p i) patch

/-- A full set of lifts of each face, indexed by `J`. -/
structure Sheets (p : ι → ℂ → S) (q : T → S) (ℓ : ι × J → ℂ → T) : Prop where
  lifts : Lifts (p ∘ Prod.fst) q ℓ
  bij (i) {z} : z ∈ patch → BijOn (fun j => ℓ (i,j) z) univ (q ⁻¹' {p i z})

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
