module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Listening
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hymn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FrameSurj
public import OAI.NumberTheory.Langlands.FramePull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI

/-!
# Phase input for standard harmonic comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Standard _root_.CategoryTheory Shape

variable {B : Base} [B.R.NeutralTensor]
variable (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

open Standard.Canvas Forms ED

/-- The baton works for hearing, even for all choices in the Points API. -/
def Intonation [Division] [Division.Laws] [Algebra K0 B.k]
    (b : T.canvas.Baton) : Prop :=
  ∀ [Points B.k] [Points.HeightAPI B.k] [Points.AccessAPI B.k]
    [Points.FramesAPI B.k] [Points.FramePull B.k] [Points.FrameSurj B.k],
    Listens T.zones b.lab

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
