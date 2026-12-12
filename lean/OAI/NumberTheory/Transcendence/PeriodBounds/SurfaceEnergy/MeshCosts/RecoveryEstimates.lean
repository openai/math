module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceConvergence
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UltralimitInequalities
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.LocalDensity

/-!
# Recovery inputs wanted from MetricVelocity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology
universe u v

structure FaceRecovery {κ : Type u} {X : κ → Type v} [∀ i, MetricSpace (X i)]
    (U : Ultrafilter κ) (o : ∀ i, X i) : Prop where
  piece {ι : Type} [Finite ι] {M : Mesh ι} {f : ι → ℂ → UL U o} {L} :
    M.Fits f → FaceLip L f →
    ∃ A : ∀ i, ι → ℂ → X i, Ends A f ∧ (∀ᶠ i in U, M.Fits (A i)) ∧
      ∀ j, PanelConvergence (fun i => A i j) (f j)
  bundle
    {S T : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace T]
    {q : T → S} (hq : Reg q) {ρ : ∀ i, deck q →* (X i ≃ᵢ X i)}
    {ψ : deck q →* (UL U o ≃ᵢ UL U o)} (h : Induces ρ ψ)
    {ι : Type} [Finite ι] {M : Mesh ι} {p : ι → ℂ → S} (hp : M.Presents p)
    {ℓ : ι → ℂ → T} (hℓ : Lifts p q ℓ)
    {f : T → UL U o} (he : Equivariant ψ f) {L} (hf : FaceLip L (fun j => f ∘ ℓ j)) :
    ∃ a : ∀ i, T → X i, (∀ᶠ i in U, Equivariant (ρ i) (a i)) ∧
      Ends (fun i j => a i ∘ ℓ j) (fun j => f ∘ ℓ j) ∧
      ∀ j, PanelConvergence (fun i => a i ∘ ℓ j) (f ∘ ℓ j)
  simultaneous
    {ι : Type} [Finite ι] {f : ι → ℂ → UL U o} {A : ∀ i, ι → ℂ → X i}
    (hf : Ends A f) {g : Cloth ι} (hg : Cloth.Smooth g)
    (he : Tendsto (fun i => ∑' j, energy (g j) (A i j) patch)
      U (𝓝 (∑' j, energy (g j) (f j) patch))) (j : ι) :
    PanelConvergence (fun i => A i j) (f j)
  lsc {f : ℂ → UL U o} {A : ∀ i, ℂ → X i} (hf : Tow A f)
    {g} (hg : Good g) {r : ℝ} (hr : r < energy g f patch) :
    ∀ᶠ i in U, r < energy g (A i) patch

class RecoveryEstimates : Prop where
  light
    {κ : Type u} {X : κ → Type v}
    [∀ i, MetricSpace (X i)] [∀ i, Space (X i)]
    [∀ i, CompleteSpace (X i)]
    (U : Ultrafilter κ) (o : ∀ i, X i) [CompleteSpace (UL U o)] :
    FaceRecovery U o

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
