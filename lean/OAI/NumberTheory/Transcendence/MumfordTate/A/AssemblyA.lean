module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorMu
public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorOrbit
public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorCapture
public import OAI.NumberTheory.Transcendence.MumfordTate.A.SeedProof
public import OAI.NumberTheory.Transcendence.MumfordTate.A.ModelKit
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ResultsDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.A.AlgorithmA
public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeometricTheorem
public import OAI.NumberTheory.Transcendence.Geo.Log.ComparisonSpec

/-! # Assembly for theorem A -/

public section

namespace OAI.NumberTheory.Transcendence

open Deep Groups MumfordTate Effective Effective.Anchor

namespace Effective.Anchor

class RichModels : Prop where
  rich (pp : PP) [pp.Model] : Rich pp

theorem RichModels.assemblyStep [SysTheory] [FrameRule.Reduction] [CellEnum]
    [ComparingModels] (h : G.ResultsTheorem) : RichModels where
  rich pp _ := by
    have := ComparingModels.geo pp
    have := ComparingModels.comparing pp
    exact Anchor.rich pp pp.realGeo.toGeoClosed
      (h _ _ pp.realGeo.toBasic pp.comparison).comparison

theorem roundFacts [SysTheory] [Geo.LogComparison] [PPDenomAll]
    (pp : PP) [pp.Model] [Rich pp] : RoundFacts pp where
  basic := inferInstance
  denom := PPDenomAll.denom pp
  comparison f := compared (geometric_anchor pp f)
  bounds := bounds pp Geo.LogOpen_qiso

theorem RoundSupply.assemblyStep [SysTheory] [Geo.LogComparison] [PPDenomAll]
    [RichModels] [AbsoluteComparison] : RoundSupply :=
  letI := RichModels.rich comparisonPP
  ⟨_, roundFacts comparisonPP⟩

end Effective.Anchor

namespace MumfordTate

theorem AlgorithmA.assemblyStep [RichModels] [SysTheory] [Toolkit]
    [SemiF] [RatGenMHS] [RegularMu] [Eliminate] [KZ.Fields]
    [EDR] [BettiBasisAPI] [GeneratorInput]
    [FiniteGal.FiniteGamma] [CellOrbitOracle] [E.EffectiveOfData] :
    AlgorithmA where
  geometricAlgorithm pp _ :=
    letI := RichModels.rich pp
    geometric_of_answers pp (answers pp) (capture pp)
  eAlgorithm pp _ :=
    letI := RichModels.rich pp
    algorithmE pp

theorem GeometricAlgorithmTheorem.assemblyStep
    [GeneratorInput] [AbsoluteComparison] [AlgorithmA] : GeometricAlgorithmTheorem :=
  ⟨inferInstance, AlgorithmA.geometricAlgorithm comparisonPP⟩

end MumfordTate
end OAI.NumberTheory.Transcendence
