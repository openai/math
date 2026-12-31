module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Registry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Globe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StandardWritten
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hymn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Satake
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Harmonic

/-!
# The standard span conclusions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Standard _root_.CategoryTheory Shape

variable {B : Base} [B.R.NeutralTensor]
variable (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

variable [B.Valid] [T.Valid]

open Standard.Canvas Forms ED
open scoped CanvasCast

/-- Standard span comparison: geometric and coefficient conclusions. -/
structure Playbill [HaveStabilizers] (U : T.canvas.Scorebook) (L : T.canvas.Card) : Prop where
  reading : T.FamilyReading
  deletion : Deletion T.canvas.span
  book : T.Hymn U
  registry : Registry L

variable [Division] [HaveHeightSpectrum]

abbrev hearsFull : Harmonic T.canvas.K :=
  T.harmonic

/-- Inputs to detection of continuity and Satake reconstruction. -/
structure PlaysLoud [HaveStabilizers] : Prop where
  resounds : Resounds (C := T.canvas) (sound T.hearsFull)
  law : Reading.Law T.hearsFull

/-- Type of comparisons. -/
abbrev CastList [Points B.k] (U : T.canvas.Scorebook) (L : T.canvas.Card) :=
  Audition U L (sound T.hearsFull)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
