module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.ConfigurationCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLift

/-!
# Carrying the signal across the cap

`Relay` (used in `Ticket`) means an all-lifts family. This short
statement module, for assembly/Comparator, records that it works
exactly as `Broadcast` on compactifications.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open SurfaceEnergy Metric

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Represent ports in the compactification. -/
structure Inlet {I : Type} (c : Cap S) (P : I → Port S) (R : I → Port c.X) : Prop where
  legal : Legal R
  level : ∀ i, (R i).level = (P i).level
  disk : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (P i).radius, (R i).tile z = c.ι ((P i).tile z)

end

class CompactifiedLifts : Prop where
  inlet
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {I : Type} {P : I → Port S} :
    Legal P → ∀ c : Cap S, ∃ R, Inlet c P R
  relay
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {b : T → S} {a : Cap T} {c : Cap S} {z : a.X → c.X}
      {I K : Type} {P : I → Port S} {R : I → Port c.X}
      {Q : K → Port a.X} {σ : K → I} :
    Prolong a c b z → Inlet c P R →
    (Relay a b P Q σ ↔ DiskLifts z R Q σ)
  cover
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {b : T → S} {a : Cap T} {c : Cap S} {z : a.X → c.X}
      {I : Type} {P : I → Port S} {R : I → Port c.X} :
    FiniteHol b → Prolong a c b z → Inlet c P R →
    (∀ i, Disjoint (P i).disk (branchValues b)) →
    ∀ i, IsCoveringMapOn z (R i).disk
  loaded
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [ConnectedSpace S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {b : T → S} {a : Cap T}
      {I K : Type} [Nonempty I] {P : I → Port S} {Q : K → Port a.X} {σ : K → I} :
    FiniteHol b → Relay a b P Q σ → Loaded Q

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
