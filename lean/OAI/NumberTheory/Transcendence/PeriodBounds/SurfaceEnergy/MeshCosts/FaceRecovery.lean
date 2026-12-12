module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.RecoveryEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Double

/-!
# Single-face recovery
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

lemma FaceRecovery.single (k : FaceRecovery U o) {f : ℂ → UL U o} (hf : Thick f) :
    ∃ A, PanelConvergence A f := by
  obtain ⟨_,lip⟩ := hf
  obtain ⟨A,-,-,a⟩ := k.piece (Mesh.fits_pair false f) (fun _ => lip)
  exact ⟨_,a false⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
