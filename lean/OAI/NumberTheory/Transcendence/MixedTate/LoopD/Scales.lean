module

public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.WorldProof
public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Engine
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter

set_option maxHeartbeats 2000000 in
public theorem WorldScales.assemblyStep : WorldScales := by
  unfold WorldScales
  generic_point 32 s =>
    intro p hp B hB b _ _ hb
    have hb' : 0 < Fintype.card b := Fintype.card_pos
    have hp' := p.prop.two_le
    refine ⟨⟨hb', hb, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [Config.goodPrec, Config.D, Config.stepPrec, Config.planeCount, Config.tiny,
        ampFrame_def, ampU, bits, overhead_def, hcap_def,
        alphabet_def, level, primary, digits_def, extra_def, lastWidth_def, precision_def]
      scl only [hp, hp', hB, hb, hb']

namespace Engine

set_option maxHeartbeats 4000000 in
public theorem EngineScales.assemblyStep : EngineScales := by
  intro ι _ C c S
  refine Filter.Eventually.exists (f := atTop) ?_
  generic_point k =>
    intro d s hs
    constructor
    · scl only [hs]
    intro p hp B hB
    have hp' := p.prop.two_le
    have hm := Mon.card_le ι d
    have hm' : 0 < Fintype.card (Mon ι d) := Fintype.card_pos
    have tiny : (d + C + c + Fintype.card ι + Fintype.card (Mon ι d)) ^ 10 ≤ s := by
      scl only [hs, hm, hm']
    have hcs : c ≤ s := by scl only [hs]
    have hks : k ≤ s := by scl only [hs]
    constructor
    all_goals
      simp only [regCost, cost, actionCost, Fintype.card_sum,
        Config.goodPrec, Config.D, Config.stepPrec, Config.rankRatio, Config.frameBound,
        ampFrame_def, ampU, overhead_def, hcap_def, small_def, large_def, jets_def,
        alphabet_def, level, primary, digits_def, extra_def, precision_def]
    case aux =>
      have hint : (s:ℝ)^30001 ≤ Real.exp ((s:ℝ)^25000) := by scl only [hks]
      scl only [hks, hp, hp', hB, hcs, hint]
    all_goals scl only [hks, hp, hp', hB, tiny, hm']

end Engine

end OAI.NumberTheory.Transcendence.LoopD
