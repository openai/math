module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelRecovery
public import OAI.NumberTheory.Langlands.LevelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.PhaseRestoreAPI.RestoreAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.RealizeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness

/-!
# Realization and amplification
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Qualify Filter TimeGroup

theorem coverRealization_of_apis [ScalarLevelAPI] [RealizeAPI] :
    CoverRealizationAPI where
  realize := by
    intro B _ _ G _ _ _ _ _ D hd
    obtain ⟨t, _, hf, hp⟩ := B.scalar_isLevel.exists_witness
    have hu := mem_of_superset (f := cofinite) univ_mem hp.subset
    obtain ⟨_, _, _, hf, _, m, hm, hp, hle⟩ := RealizeAPI.single B hd hp.tape hf hu
    exact ⟨m, hp.isLevel hf, hm, hle⟩

theorem levelAmplify_of_apis [RealizeAPI] [LevelCoverAPI]
    [TransitionAPI] [PhaseRestoreAPI] : LevelAmplifyAPI where
  amplify := by
    intro B _ _ G _ _ _ _ _ m hm t ht hf hu
    obtain ⟨C, hC, hr, hf, l, n, _, hp, hle⟩ :=
      RealizeAPI.single B hm.cover ht hf (hu ▸ univ_mem)
    have hn := hp.isLevel hf
    have htr : n.Transition m (.id _) :=
      (hn.comparison hm).transition TimePreserving.id (m.D.comp_id.le.trans hle)
    have hu' : (t.amplify C).uses = Set.univ := hu
    exact ⟨C, hC, hr, hf, l, PhaseRestoreAPI.phase_of_transition_id
      htr hn hm hp hf (hu' ▸ Set.subset_univ _)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
