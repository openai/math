module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.EnergyLaws

/-!
# Lifting disks

`Signal` lifts legal ports (labeled coordinate disks) on a surface through
a holomorphic map which is a covering over a neighborhood of the disks.
Supporting e.g. *Arithmetic estimates* §C, hole costs and field cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open SurfaceEnergy Metric Set Filter Topology

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] {I K : Type}

abbrev Landing (b : T → S) (P : I → Port S) :=
  (i : I) × {t // b t = (P i).center}

/-- All lifts of some disks through b, minimally. -/
structure DiskLifts (b : T → S) (P : I → Port S) (Q : K → Port T) (σ : K → I) : Prop where
  legal : Legal Q
  level : ∀ j, (Q j).level = (P (σ j)).level
  disk : ∀ j, ∀ z ∈ closedBall (0 : ℂ) (Q j).radius, b ((Q j).tile z) = (P (σ j)).tile z
  complete : ∀ i t, b t = (P i).center → ∃ j, σ j = i ∧ (Q j).center = t

/-- All lifts of some disks through b. -/
structure Broadcast (b : T → S) (P : I → Port S) (Q : K → Port T) (σ : K → I) : Prop
    extends DiskLifts b P Q σ where
  germ : ∀ j, ∀ z ∈ closedBall (0 : ℂ) (Q j).radius,
    b ∘ (Q j).tile =ᶠ[𝓝 z] (P (σ j)).tile
  bij : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (P i).radius,
    BijOn (fun j => (Q j).tile z) (σ ⁻¹' {i}) (b ⁻¹' {(P i).tile z})
  ocean : b ⁻¹' ocean P = ocean Q

end

class Signal : Prop where
  lift
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {I : Type} {b : T → S} {P : I → Port S} :
    Hol b → Legal P → (∀ i, IsCoveringMapOn b (P i).disk) →
    ∃ Q : Landing b P → Port T,
      Broadcast b P Q Sigma.fst ∧ (∀ j, (Q j).center = j.2) ∧
      (∀ j, (Q j).tile.source ⊆ (P j.1).tile.source ∧
        EqOn (b ∘ (Q j).tile) (P j.1).tile (Q j).tile.source)
  upgrade
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {I K : Type} {b : T → S} {P : I → Port S} {Q : K → Port T} {σ : K → I} :
    Hol b → Legal P → (∀ i, IsCoveringMapOn b (P i).disk) →
    DiskLifts b P Q σ → Broadcast b P Q σ
  puff
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
      {I K : Type} {b : T → S} {P : I → Port S} {Q : K → Port T} {σ : K → I} {s : ℝ} :
    Legal P → Broadcast b P Q σ → s ≤ 0 → Broadcast b (puff P s) (puff Q s) σ
  reads
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
      {I K : Type} {b : T → S} {P : I → Port S} {Q : K → Port T} {σ : K → I} :
    Hol b → Broadcast b P Q σ → Reads Q P b σ

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
