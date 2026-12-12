module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.ScalarCosts

/-! # Simpler formulations of the two comparisons -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

structure EnergyInequalities (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
    {ι : Type} (P : ι → Port S) (X : Type*) [MetricSpace X] [WSpace X] [Space X] :
    Prop where
  monotone (a : ι → X) {κ : Type} [Finite κ] {k : κ → ι} (hk : Function.Injective k) :
    Legal (P ∘ k) ∧ fee (P ∘ k) (a ∘ k) ≤ fee P a
  circles {i : ι} {w : ℝ} (hw : Width P i w) (h : ℝ) (hh : 0 ≤ h) :
    Legal (drain P {i} h) ∧
    (∀ z, (P i).read w z ∈ sea (drain P {i} h) ∩ bay (drain P {i} h))
  insert (a : ι → X) {κ : Type} [Finite κ] {k : κ → ι} (hk : Function.Injective k)
    {i : ι} (hi : (range k)ᶜ = {i}) {w D : ℝ} (hw : Width P i w)
    (h : ∀ h : ℝ, 0 ≤ h → ∃ f, Filled (drain P {i} h) a f ∧
      ∀ z, dist (a i) (f ((P i).read w z)) ≤ D) :
    fee P a ≤ fee (P ∘ k) (a ∘ k) + Real.pi * D ^ 2 / w
  symmetric (a b : ι → X) (t : ι → I) (ht : ∀ i, (t i : ℝ) ≤ 1 / 2) :
    let c i := chord (a i) (b i) (t i)
    let d i := chord (b i) (a i) (t i)
    fee P c + fee P d - fee P a - fee P b ≤
      (fee P (fun i => dist (c i) (d i)) - fee P (fun i => dist (a i) (b i))) / 2

def BoundaryInequalities.{u} : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S}, Legal P →
    ∀ (X : Type u) [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
    [DiskSpace X] [Nonempty X] [PureSpace X], EnergyInequalities S P X

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
