module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.DeletionLevel
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveExtraScores.Extra
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveUnaryGates.Gates
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveColumnTest.Column
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSupply.Pack
import OAI.NumberTheory.Langlands.FundamentalCurve.ShadeLoci

/-!
# The prime-indexed deletion loci
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Standard

variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B)
  [SecondCountableTopology T.K] [T.Valid]

theorem indexStage
    [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
    [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table] :
    T.IndexStage := by
  have := haveLoci
  have := HaveSupply.proved
  have := HaveExtraScores.proved
  have := HaveColumnTest.proved
  have := HaveUnaryGates.proved
  exact T.index_stage

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
