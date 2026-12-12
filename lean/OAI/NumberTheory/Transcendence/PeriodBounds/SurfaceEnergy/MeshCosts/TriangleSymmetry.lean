module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DyadicDensities

/-!
# Turning triangles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology ContDiff

universe u

/-- Reparameterizing diffeomorphism; induces an edge permutation. -/
structure Tilt where
  φ : ℂ ≃ₜ ℂ
  neg : Bool
  perm : Equiv.Perm (Fin 3)
  image : φ '' patch = patch
  smooth : ContDiff ℝ ∞ φ
  smooth_inv : ContDiff ℝ ∞ φ.symm
  pos (z) : 0 < (if neg then -1 else 1) * (fderiv ℝ φ z).det
  side (j) : ∀ t ∈ Icc (0 : ℝ) 1,
    φ (edge j (if neg then 1-t else t)) = edge (perm j) t

class Swivel : Prop where
  extend {z} (hz : z ∈ interior patch) {s : Set ℂ} (hs : s ∈ 𝓝 z)
    {e : ℂ → ℂ} (he : ContDiffOn ℝ ∞ e s) (hz' : e z ∈ interior patch)
    (hd : (fderiv ℝ e z).det ≠ 0) :
    ∃ p : Tilt, p.φ =ᶠ[𝓝 z] e

class InvariantDensities : Prop where
  fit {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    {B : Form X} (h : Ink B) : Fit B

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
