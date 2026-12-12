module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatDiskWalk
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatL2Fields
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.OrientedCost

/-!
# Setup for heat flow

Vocabulary for *Arithmetic estimates* §C.10.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter
open scoped ENNReal unitInterval Topology

variable {k : Kind} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  {p : k.Plane → S} {X : Type*} [MetricSpace X]

/-- Contextual assumptions; use with `[IsSurface S] [BorelSpace S]`
and `[CompleteSpace X] [DiskSpace X] [PureSpace X]`.
Admissibility is independent of target form. -/
structure Ready [WSpace X] [Space X]
    (g : ConformalMetric S) (B : Form X) (ρ : deck p →* (X ≃ᵢ X)) : Prop where
  fleet : Fleet k p
  fits : Fits k p g
  valid : B.Valid
  maps (γ : deck p) : WMap (ρ γ)
  preserves (γ : deck p) : B.MapsTo B (ρ γ)
  convex : ∀ ⦃f h : k.Plane → X⦄, Admissible g ρ f → Admissible g ρ h → ∀ t : I,
    B.J p (fun x => chord (f x) (h x) t) ≤ (1 - (t : ℝ)) * B.J p f + (t : ℝ) * B.J p h

variable (g : ConformalMetric S) (B : Form X) (ρ : deck p →* (X ≃ᵢ X))

/-- Relaxed cost. Use on L² (`Square g ρ`). -/
def relax (f : k.Plane → X) : ℝ≥0∞ :=
  ⨅ (a : ℕ → k.Plane → X) (_ : ∀ i, Admissible g ρ (a i))
    (_ : Tendsto (fun i => d₂ g p (a i) f) atTop (𝓝 0)),
    liminf (fun i => B.bill p (a i) univ) atTop

/-- Field in L² with finite relaxed cost. -/
structure Test (f : k.Plane → X) : Prop extends Square g ρ f where
  finite : relax g B ρ f < ∞

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
