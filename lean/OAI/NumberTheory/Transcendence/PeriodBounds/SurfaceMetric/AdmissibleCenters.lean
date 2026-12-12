module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BallEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.LipschitzFields

/-! Admissibility for the W submean property.

Compare StateSpace.Beta.{Budget,FiniteProof}, packaging here
directly with SurfaceMetric estimates.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT

theorem admCenter
    {S U : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [TopologicalSpace U]
    {p : U → S} {g : ConformalMetric S} (hp : Reg p)
    {X : Type*} [MetricSpace X] [WSpace X]
    {ρ : deck p →* (X ≃ᵢ X)} (w : ∀ γ, WMap (ρ γ))
    (f : U → C(Circle, X)) (hf : ∀ z, Equivariant ρ (fun x => f x z))
    (d : Depth S) (hs : ∀ z, d.Span g p (fun x => f x z)) :
    Admissible g ρ (fun x => wCenter (f x)) := by
  have := hp.base_connected
  exact ⟨CoverCosts.centerEquivariant w hf, d,
    ((Depth.span_continuousMap hp.cover.isLocalHomeomorph).mpr hs).nonexp
      (F := wCenter) (fun a b => by simpa using lipschitz_wCenter.dist_le_mul a b)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
