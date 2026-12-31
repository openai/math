module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Playbill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Bass
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ReadingClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure

/-!
# Harmonic inputs to measurements on standard stages
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Standard

variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B)
  [SecondCountableTopology T.K] [T.Valid]

open scoped ED.Standard

variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
    [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

theorem loud [HaveStabilizers] : T.PlaysLoud := by
  have := haveWave
  exact ⟨T.loud_sound,T.readingLaw⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
