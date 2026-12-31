module

public import OAI.NumberTheory.Langlands.FlowRep.Mass
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.FreqSub
public import OAI.NumberTheory.Langlands.URep.Class.TimeGroupTimeMult

/-!
# Multiplicity payload

Mass identifies intertwiner dimensions with spectral masses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open FlowRep _root_.MeasureTheory ENNReal

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]

/-- Expected multiplicity in each degree. Argument `X` is the dual to
the coefficient, as in P3 §2. -/
def multiplicity (d : Fin 3) (B : OpenSubgroup K)
    (X : URep.Class (TimeGroup B)) (t : ℝ) : ℝ≥0∞ :=
  if d = 1 then freqSub B X {t} else X.timeMult t

class MassLaws (H : Harmonic K) : Prop where
  formula (d : Fin 3) (B : OpenSubgroup K) (X : URep.Class (TimeGroup B)) (t : ℝ) :
    Mass (H.M d B X.rep t) (multiplicity d B X t)


end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
