module

public import OAI.NumberTheory.Langlands.FundamentalCurve.StampIntrinsic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Accent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Choral
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StandardClosureIndex
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterClosureRun
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing.MeterClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.HeatProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveExtraScores.Extra
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveUnaryGates.Gates
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSupply.Pack
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompression.Compression
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureComponent
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Closed.Stable

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

attribute [local instance]
  Level.running_proved HaveCompression.proved HaveExtraScores.proved HaveUnaryGates.proved
  HaveSupply.proved Forms.haveComponent HavePricing.proved

public theorem stamp {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
    [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table] :
    T.Supports ∧ T.HasHymn ∧ T.canvas.Scalars := by
  have := haveHeat
  have := HaveSupply.pencils B
  obtain ⟨a,b⟩ := T.choral_hymn (Forms.Closed.priced T.high) (Forms.Closed.priced T.low) T.indexStage
  exact ⟨a,b,T.canvas_scalars⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
