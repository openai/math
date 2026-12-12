module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceLimits
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.RecoveryEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshSemicontinuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceRecovery
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DoubledEstimate
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UniformUltralimits

/-!
# Canonicity of one-face limit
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
  [CuspComparison.{v}] [∀ i, Space (X i)] [∀ i, CompleteSpace (X i)]
  {B : ∀ i, Form (X i)} {C : Form (UL U o)}
  {A K : ∀ i, ℂ → X i} {f : ℂ → UL U o}

private lemma weak (h : Pitch B C) (hK : PanelConvergence K f) {y}
    (hy : Tendsto (fun i => (B i).total (K i) patch) U (𝓝 y))
    (hA : Tow A f) (b : Bool) {g} (hg : Good g) {x}
    (hx : Tendsto (fun i => (B i).faceJ b g (A i)) U (𝓝 x)) :
    energy g f patch + (if b then -y else y) ≤ x := by
  cases b
  · have e := h.double false hg hA hK.toTow hx ((hK.energy hg).add hy.neg)
    simp
    linarith only [e]
  · have e := h.double true hg hA hK.toTow hx ((hK.energy hg).add hy)
    simp
    linarith only [e]

lemma Pitch.smoke (h : Pitch B C) (k : FaceRecovery U o) :
    ∃ d : (ℂ → UL U o) → ℝ, FaceLimits B d := by
  have H {f : ℂ → UL U o} {A : ∀ i, ℂ → X i} (hA : PanelConvergence A f) :
      ∃ y, Tendsto (fun i => (B i).total (A i) patch) U (𝓝 y) := by
    obtain ⟨x,hx⟩ := hA.toTow.face_bound h.stage false good_one
    exact ⟨x-energy (fun _ => 1) f patch, by simpa [Form.faceJ] using hx.sub (hA.energy good_one)⟩
  choose d hd using show ∀ f : ℂ → UL U o, ∃ y, Thick f →
      ∃ K, PanelConvergence K f ∧ Tendsto (fun i => (B i).total (K i) patch) U (𝓝 y) from by
    intro f
    by_cases hf : Thick f
    · obtain ⟨K,hK⟩ := k.single hf
      obtain ⟨y,hy⟩ := H hK
      exact ⟨y, fun _ => ⟨K,hK,hy⟩⟩
    exact ⟨0,fun h => (hf h).elim⟩
  refine ⟨d,?_,?_⟩
  · intro f A hA
    obtain ⟨K,hK,hy⟩ := hd f hA.toTow.thick
    obtain ⟨x,hx⟩ := H hA
    have h₁ := weak h hK hy hA.toTow false good_one ((hA.energy good_one).add hx)
    have h₂ := weak h hK hy hA.toTow true good_one ((hA.energy good_one).add hx.neg)
    simp at h₁ h₂
    rwa [show d f = x by linarith only [h₁,h₂]]
  · intro f A hA b g hg
    obtain ⟨K,hK,hy⟩ := hd f hA.thick
    obtain ⟨x,hx⟩ := hA.face_bound h.stage b hg
    exact ⟨x,weak h hK hy hA b hg hx,hx⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
