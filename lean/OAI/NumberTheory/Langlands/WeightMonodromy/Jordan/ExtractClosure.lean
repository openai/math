module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.PanelPermit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Extract
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.ExtractionProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.EngineClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.RankProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Screen
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Framing
import OAI.ArithmeticGeometry.Langlands.PairStairClosure
import OAI.ArithmeticGeometry.Langlands.TwoChainClosure
import OAI.NumberTheory.Langlands.Panel.EvalClosure
import OAI.NumberTheory.Langlands.Panel.PanelBookProof
import OAI.NumberTheory.Langlands.Grading.GradeMono
import OAI.NumberTheory.Langlands.AF.AFTransport
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ScoreComplete

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open ArithmeticGeometry.Langlands

private theorem scoreReady : ScoreReady where
  cat _ := inferInstance
  complete _ := inferInstance
  action m J h := by
    let g := h.gradingMap m.gr
    refine ⟨⟨g.rankMono.mapScore2, (fun _ _ => rfl), ?_, ?_⟩⟩
    · intro x
      rw [Score2.pairing_eq, Score2.pairing_eq, RankMono.toScore_mapScore2,
        RankMono.pair_self, Grading.rankMono_scale, one_mul]
    · intro x y
      rw [Score2.pairing_eq, Score2.pairing_eq]
      simpa only [RankMono.toScore_mapScore2, Grading.rankMono_scale, one_mul] using
        g.rankMono.pair_le x.l2 y.l2

attribute [local instance]
  scoreReady Panel.bookAPI Panel.evalAPI Panel.copyAPI pairStair

private theorem realize : Realization PanelPermit :=
  realize_panel rollFraming

public theorem mixExtraction : MixExtraction PanelPermit := by
  exact Mix.extraction twoChainPages realize smallWin

public theorem mixRank : MixRank PanelPermit := by
  exact Mix.mixRank twoChainPages realize smallWin Mix.rankWin

public theorem twoExtraction : TwoExtraction PanelPermit := by
  exact Two.extraction twoChainPages realize returnEngine

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
