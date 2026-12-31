module

public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The two archimedean contact colors

Paper II `fc:O10:measure` item 2.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.TimeGroup

open _root_.MeasureTheory Multiplicative

/-- Density of archimedean contact, identity color. -/
def plusDensity (t : ℝ) : ℝ := 1 / (2 * |1 - Real.exp (-t)|)

/-- Density of archimedean contact, conjugation color. -/
def minusDensity (t : ℝ) : ℝ := 1 / (2 * (1 + Real.exp (-t)))

def plusMeasure : Measure ℝ :=
  volume.withDensity fun t => ENNReal.ofReal (plusDensity t)

def minusMeasure : Measure ℝ :=
  volume.withDensity fun t => ENNReal.ofReal (minusDensity t)

/-- Archimedean contact measure, with conjugation color `c`. -/
def archLambda {G : Type*} [One G] [MeasurableSpace G] (c : G) : Measure (TimeGroup G) :=
  plusMeasure.map (fun t => (ofAdd t, (1:G))) + minusMeasure.map (fun t => (ofAdd t, c))

end OAI.NumberTheory.Langlands.TimeGroup
