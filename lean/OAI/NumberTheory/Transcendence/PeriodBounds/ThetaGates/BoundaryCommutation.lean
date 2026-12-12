module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CenterLimits

/-!
# Commutation of measurable-boundary disk construction

Whole-disk versions of `CenterMap` and `CenterLim`. Limit statement
even locally uniform (traverse converging arguments).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.NumberTheory.Transcendence.Schanuel CAT Metric Filter
open scoped Topology

universe u v w

class CircleMap : Prop where
  map {X : Type u} {Y : Type v}
      [MetricSpace X] [Space X] [WSpace X] [DiskSpace X] [CompleteSpace X]
      [MetricSpace Y] [Space Y] [WSpace Y] [DiskSpace Y] [CompleteSpace Y]
      {f : X → Y} (hf : WMap f) {b} (hb : Simple b) {z} (hz : z ∈ ball 0 1) :
    f (disk b z) = disk (fun ζ => f (b ζ)) z

class CircleLim : Prop where
  lim {ι : Type u} {X : ι → Type v} [∀ i, MetricSpace (X i)]
      [∀ i, Space (X i)] [∀ i, WSpace (X i)] [∀ i, DiskSpace (X i)]
      [∀ i, CompleteSpace (X i)] {o : ∀ i, X i} {U} [UL.Free U]
      {D : Type w} {c : Circle → D} (hc : Partition c)
      {b : ∀ i, D → X i} {a : D → UL U o}
      (h : ∀ d, UL.Lim (fun i => b i d) (a d))
      {z w} (hz : ∀ i, z i ∈ ball 0 1) (hw : w ∈ ball 0 1)
      (ht : Tendsto z U (𝓝 w)) :
    UL.Lim (fun i => disk (fun ζ => b i (c ζ)) (z i)) (disk (fun ζ => a (c ζ)) w)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
