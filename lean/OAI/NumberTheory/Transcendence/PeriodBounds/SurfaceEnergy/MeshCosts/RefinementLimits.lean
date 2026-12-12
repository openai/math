module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceLimits
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PanelEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DensityRefinement
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.RecoveryEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceRecovery
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UniformUltralimits
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SmoothMetrics

/-!
# Refinement compatibility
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
  [∀ i, Space (X i)] [∀ i, CompleteSpace (X i)] [CompleteSpace (UL U o)]
  [Pan.{v}] [Pan.{max u v}]

lemma PanelConvergence.panel (k : FaceRecovery U o) {f : ℂ → UL U o}
    {A : ∀ i, ℂ → X i} (h : PanelConvergence A f) {n : ℕ} (p : Panel n) :
    PanelConvergence (fun i => A i ∘ p.map) (f ∘ p.map) := by
  have ne (i : κ) : Nonempty (X i) := ⟨o i⟩
  have e : Ends (fun i (p : Panel n) => A i ∘ p.map) (fun p => f ∘ p.map) := by
    obtain ⟨L,hL⟩ := h.lip
    exact ⟨⟨_,hL.mono fun _ hi p => hi.comp p.lipschitz.lipschitzOnWith p.mapsTo⟩,
      fun p _ hz => h.point _ (p.mapsTo hz)⟩
  refine k.simultaneous e smooth_flat ?_ p
  simp only [tsum_fintype]
  rw [show (∑ p : Panel n, SurfaceEnergy.energy (fun _ => 1) (f ∘ p.map) patch) =
    SurfaceEnergy.energy (fun _ => 1) f patch from Pan.energy good_one h.toTow.thick n]
  refine (h.energy good_one).congr' (h.toTow.thick_ev.mono fun i hi => ?_)
  exact (Pan.energy good_one hi n).symm

lemma FaceLimits.stays [Comb.{v}] {B : ∀ i, Form (X i)} {d : (ℂ → UL U o) → ℝ}
    (s : FaceLimits B d) (k : FaceRecovery U o) (hB : ∀ i, (B i).Local) :
    Stays d := by
  have ne (i : κ) : Nonempty (X i) := ⟨o i⟩
  intro n f hf
  obtain ⟨A,h⟩ := k.single hf
  have t : Tendsto (fun i => shower (old (B i)) n (A i)) U (𝓝 (shower d n f)) :=
    tendsto_finsetSum _ fun p _ => s.limit (h.panel k p)
  exact tendsto_nhds_unique t ((s.limit h).congr' (h.toTow.thick_ev.mono fun i hi =>
    (Comb.stays (hB i) n _ hi).symm))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
