module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.OrientedCost

/-!
# Cost densities and measures on surfaces

*Arithmetic estimates* §C.8–9. Basic properties wanted for a local primitive `B`
(or more precisely, even before checking closed totals).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory
open scoped ENNReal NNReal

namespace MeshCosts
variable {X : Type*} [MetricSpace X]

structure Bills (B : Form X) : Prop where
  measurable {s : Set ℂ} {f : ℂ → X} :
    IsOpen s → LocallyLipschitzOn s f → AEMeasurable (B.cost f) (volume.restrict s)
  integral {s : Set ℂ} {f : ℂ → X} :
    IsOpen s → LocallyLipschitzOn s f → LocallyIntegrableOn (B.cost f) s
  range {s : Set ℂ} {f : ℂ → X} :
    IsOpen s → LocallyLipschitzOn s f → ∀ᵐ z ∂volume.restrict s,
      B.cost f z ∈ Icc 0 (2 * dirichlet (fun _ => 1) f z)
  hasPaste
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {p : T → S} {ρ : deck p →* (X ≃ᵢ X)} {f : T → X} :
    Reg p → Hol p → (∀ γ, B.MapsTo B (ρ γ)) → Equivariant ρ f → Lip f →
    HasPaste B.cost p f (B.bill p f) ∧ IsLocallyFiniteMeasure (B.bill p f)
  hasPasteId
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S] {f : S → X} :
    Lip f → HasPaste B.cost id f (B.bill id f) ∧ IsLocallyFiniteMeasure (B.bill id f)

universe u

class Wash : Prop where
  bills
    {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
    {B : Form X} (h : B.Local) : Bills B

end MeshCosts
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
