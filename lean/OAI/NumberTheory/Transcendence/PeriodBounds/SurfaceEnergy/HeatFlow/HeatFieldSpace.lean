module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatL2Fields
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

/-!
# Field space — *Arithmetic estimates* §C.10 (prose)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

section
variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  {T : Type} [TopologicalSpace T]
  {p : T → S} (g : ConformalMetric S)
  {X : Type u} [MetricSpace X] [Space X] (ρ : deck p →* (X ≃ᵢ X))

/-- The field space itself (quotient description). -/
structure FieldSpace where
  adm ⦃f : T → X⦄ (hf : Admissible g ρ f) : Square g ρ f
  gap_apply ⦃f h : T → X⦄ (hf : Square g ρ f) (hh : Square g ρ h) (x : T) :
    gap p f h (p x) = dist (f x) (h x)
  integrable ⦃f h : T → X⦄ (hf : Square g ρ f) (hh : Square g ρ h) :
    Integrable (fun x => gap p f h x ^ 2) g.area
  chord_adm ⦃f h : T → X⦄ (hf : Admissible g ρ f) (hh : Admissible g ρ h) (t : I) :
    Admissible g ρ (fun x => chord (f x) (h x) t)
  chord_sq ⦃f h : T → X⦄ (hf : Square g ρ f) (hh : Square g ρ h) (t : I) :
    Square g ρ (fun x => chord (f x) (h x) t)
  Q : Type u
  [metric : MetricSpace Q]
  [cat : Space Q]
  [complete : CompleteSpace Q]
  pt ⦃f : T → X⦄ (hf : Square g ρ f) : Q
  surj (x : Q) : ∃ f, ∃ hf : Square g ρ f, pt hf = x
  pt_eq ⦃f h : T → X⦄ (hf : Square g ρ f) (hh : Square g ρ h) :
    pt hf = pt hh ↔ ∀ᵐ x ∂g.area, ∀ y, p y = x → f y = h y
  dist_pt ⦃f h : T → X⦄ (hf : Square g ρ f) (hh : Square g ρ h) :
    dist (pt hf) (pt hh) = d₂ g p f h
  chord_pt ⦃f h : T → X⦄ (hf : Square g ρ f) (hh : Square g ρ h) (t : I) :
    chord (pt hf) (pt hh) t = pt (chord_sq hf hh t)

attribute [instance] FieldSpace.metric FieldSpace.cat FieldSpace.complete

end

/-- Complete CAT(0) L² fields. -/
class Fields : Prop where
  patch_iff
      {S : Type} [MeasurableSpace S] (μ : Measure S)
      {X : Type u} [MetricSpace X] (f : S → X) :
    letI := borel X
    AEStronglyMeasurable f μ ↔
      NullMeasurable f μ ∧ ∃ t : Set X, TopologicalSpace.IsSeparable t ∧ ∀ᵐ x ∂μ, f x ∈ t
  space
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {p : T → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X]
      (ρ : deck p →* (X ≃ᵢ X)) (hc : Coast g p) :
    Nonempty (FieldSpace g ρ)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
