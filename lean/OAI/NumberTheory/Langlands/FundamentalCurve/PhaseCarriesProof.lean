module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PhaseCarriesAPI.PhaseCarries
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.CoreAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleCarries
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleTransition

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Filter

public theorem phaseCarries_of_apis [HaveTapeSource] [OptimizationAPI]
    [TapeMap.CoreMapAPI] : PhaseCarriesAPI where
  carries := by
    intro G _ _ _ _ _ R _ _ P S _ _ Q L L' t t' l l' m n f hf hl _ hl' _ hp hr hm
    have hm0 : m.retained ∈ cosparse := hl.motion.sparse
    have hn0 : n.retained ∈ cosparse := hl'.motion.sparse
    have hu : f.Matches P Q m.sample.uses := by
      rw [m.sample_uses]
      exact ⟨hf, hl.motion.places, hr.symm ▸ hl'.motion.places, fun _ => hp _⟩
    have tr : (m.extend f Q).Transition n (TimeGroup.map (ContinuousMonoidHom.id G)) :=
      ⟨.map _, Eventually.mono hm0 (fun _ ha e => Prod.ext rfl (hm ha e))⟩
    have hq := (tr.projects (fun g => ⟨g,rfl⟩) hm0 hn0).quotient
    apply hl.source_good.optimizerLaws.toAction.carries
      hl'.source_good.optimizerLaws.toAction hf
    intro A F hF
    apply (hq.family _ _).mpr
    rw [m.sample_extend]
    exact TapeMap.CoreMapAPI.family hu hF

end OAI.NumberTheory.Langlands.FundamentalCurve
