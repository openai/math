module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatL2Fields
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.OrientedCost

/-!
# Tail estimate for comparing fields

Assembly interface toward *Arithmetic estimates* §F.14.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open SurfaceEnergy Heat OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set

universe u

class TailMetricEstimates : Prop where
  triple
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S] {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
    (hp : Fleet k p) (hg : Fits k p g) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set k.Plane, IsCompact K ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {X : Type u} [MetricSpace X] [WSpace X] [Space X]
        [CompleteSpace X] [DiskSpace X] [PureSpace X]
        {B : Form X} {ρ : deck p →* (X ≃ᵢ X)},
      B.Valid → (∀ γ, WMap (ρ γ)) → (∀ γ, B.MapsTo B (ρ γ)) →
      (range ρ).Finite →
      ∀ {b f h : k.Plane → X},
      Admissible g ρ b → Admissible g ρ f → Admissible g ρ h →
      ∀ {M N : ℝ}, 0 ≤ M → 0 ≤ N →
      (∀ x, dist (b x) (f x) ≤ M) → (∀ x ∈ K, dist (f x) (h x) ≤ N) →
      d₂ g p f h ^ 2 ≤ ε * M ^ 2 + C * (B.J p b + B.J p h + N ^ 2)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
