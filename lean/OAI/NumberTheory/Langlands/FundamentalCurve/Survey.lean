module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Port.SectorVariance
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveBeacon
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Port.PortShows
public import OAI.NumberTheory.Langlands.FundamentalCurve.FullSampleAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleHorizon
import OAI.NumberTheory.Langlands.BaseAmbient

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Arith

class Slopes : Prop where
  slopeTensor (R : Arith) : SlopeTensor R
attribute [instance] Slopes.slopeTensor

class SurveyCore : Prop where
  depStageCore : StageCore
  depSlopes : Slopes
  depGermRankAPI : GermRankAPI
  depJetLevelLawAPI : JetLevelLawAPI
  depLevelSampleAPI : LevelSampleAPI
  depTowerCompletionAPI : TowerCompletionAPI
  depSector : HaveSectorMean

namespace SurveyCore
attribute [instance] depStageCore
attribute [instance] depSlopes
attribute [instance] depGermRankAPI
attribute [instance] depJetLevelLawAPI
attribute [instance] depLevelSampleAPI
attribute [instance] depTowerCompletionAPI
attribute [instance] depSector
end SurveyCore

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal



variable [SurveyCore] [B.Valid] [T.Valid]
open WireSys Grid WinRead

omit [B.R.NeutralTensor] in
theorem exists_return (T : Tower B) [T.Valid] [SecondCountableTopology T.K] :
    ∃ γ : ReturnGerm B.P, γ.Selected T.sample := by
  obtain ⟨γ,_,h,_⟩ := (Level.full (T := T)).horizon.exists_return _ (Ultrafilter.of_le atTop) 1
  exact ⟨γ,h⟩

theorem unary_levelled (γ : ReturnGerm B.P) : (T.unaryBeacon γ).Levelled where
  ct _ := T.complete.continuous _
  sm _ := chamber_smooth ..
  sq j := chamber_square j.2.2 _ (F := B.R.nInclT) T.D.sub.incl

theorem Active.levelled (e : T.Active i) [e.Valid] (γ : ReturnGerm e.base.P) :
    (e.beacon γ).Levelled where
  ct _ := T.complete.continuous _
  sm _ := chamber_smooth ..
  sq j := chamber_square j.2.2 _ (F := e.F) e.emb

attribute [local instance] Active.tower_valid

theorem exists_survey (T : Tower B) [T.Valid] [SecondCountableTopology T.K] (i : J) :
    ∃ b : T.PortBeacon (T.prod J), b.Levelled ∧ b.BeamLaw (.id _) i := by
  obtain ⟨e,_⟩ := T.exists_active i
  obtain ⟨γ,_⟩ := e.tower.exists_return
  refine ⟨_, e.levelled γ, ?_⟩
  have k := e.beamLaw γ (.refl _)
  rw [T.reindex_refl] at k
  exact k

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
