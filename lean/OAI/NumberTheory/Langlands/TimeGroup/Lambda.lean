module

public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Contact intensity from a wave -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.TimeGroup

open _root_.MeasureTheory

variable {G : Type*} [MeasurableSpace G]

/-- The measure Λ = √R Ω (Paper 2) weighting the punctured-wave measure Ω,
both viewed on the ambient group as in `FiniteOffOne`. -/
def lambda (Ω : Measure (TimeGroup G)) : Measure (TimeGroup G) :=
  Ω.withDensity fun z ↦ ENNReal.ofReal (Real.exp (z.1.toAdd / 2))

end OAI.NumberTheory.Langlands.TimeGroup
