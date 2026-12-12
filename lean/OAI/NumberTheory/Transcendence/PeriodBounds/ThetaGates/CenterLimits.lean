module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MeasurableBoundary
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Ultralimit

/-!
# Limits of centers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory OAI.Analysis.Harmonic

/-- Finite partition up to null sets. -/
structure Partition {D : Type*} (c : Circle → D) : Prop where
  finite : (Set.range c).Finite
  meas (d) : NullMeasurableSet (c ⁻¹' {d}) OAI.Analysis.Harmonic.circleMeasure

universe u v w

class CenterMap : Prop where
  map {X : Type u} {Y : Type v}
      [MetricSpace X] [Space X] [WSpace X] [DiskSpace X] [CompleteSpace X]
      [MetricSpace Y] [Space Y] [WSpace Y] [DiskSpace Y] [CompleteSpace Y]
      {f : X → Y} (hf : WMap f) {b} (hb : Simple b) :
    f (center b) = center (fun ζ => f (b ζ))

class CenterLim : Prop where
  lim {ι : Type u} {X : ι → Type v} [∀ i, MetricSpace (X i)]
      [∀ i, Space (X i)] [∀ i, WSpace (X i)] [∀ i, DiskSpace (X i)]
      [∀ i, CompleteSpace (X i)] {o : ∀ i, X i} {U} [UL.Free U]
      {D : Type w} {c : Circle → D} (hc : Partition c)
      {b : ∀ i, D → X i} {a : D → UL U o}
      (h : ∀ d, UL.Lim (fun i => b i d) (a d)) :
    UL.Lim (fun i => center (fun ζ => b i (c ζ))) (center (fun ζ => a (c ζ)))

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
