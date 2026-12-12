module

public import OAI.NumberTheory.Transcendence.Geo.SA.FramePresent
import OAI.NumberTheory.Transcendence.Geo.Betti.UCT

/-! # Computing dual cycles via restriction

For effective presentations over an enumerable field, we can
compute a cycle representing a given linear functional on
cohomology. The output is a cycle in the original frame. We
search among cycles in the restricted frame, then map forward.
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective.FramePerf
open CategoryTheory Betti Frame
open scoped BettiEff _root_.OAI.NumberTheory.Transcendence.Effective.Vector

theorem dual_cycle :
    Can (RFR G, present G ⟶ₑ
      (BCoef A, addGroupOps A ⟶ₑ INPUT i, getE (@Frame.eval G A _ i)) ⟶ₑ
      ALL (K : Type) [Field K] [ERep K] [(G.cochain K).Scalar K] [G.Compatible K K],
      enumField K ⟶ₑ
      INPUT (i : ℤ) (l : (G.cochain K).H i →ₗ[K] K),
      FIND c : G.gen i →₀ K, G.IsCycle c ∧
        (G.evalH K (add_neg_cancel i)).flip (G.cycleClass (add_neg_cancel i) c) = l) := by
  eff_intro' G +h +_ K i l
  eff_have := fr_field G K i
  · eff_apply present_compute
    eff_apply h
  · eff
  · eff
  eff_obtain F _ _ f hf := h
  eff_have : frMap f
  · eff_intro' A j x
    rw [hf.same]
    eff
  eff_basis n b : K, (G.cochain K).H i
  have := Module.Finite.of_basis b
  eff_obtain c hc : FIND c : F.gen i →₀ K, F.IsCycle c ∧
      (G.evalH K (add_neg_cancel i)).flip (G.cycleClass (add_neg_cancel i) (f.push c)) = l
  · eff_search
    · let e := add_neg_cancel i
      obtain ⟨a,rfl⟩ := (G.evalH_flip_bijective K e).2 l
      obtain ⟨a,rfl⟩ := ((f.pull_qiso_iff K).mp (hf.weak K) _).2 a
      obtain ⟨c,hc,rfl⟩ := F.cycleClass_surj e a
      exact ⟨c,hc,by rw [f.chainMap_cycleClass e hc]⟩
    · eff
    · eff_intro c
      eff_apply can_semi_and
      · eff
      eff_intro hc
      have := hc.push f
      eff
  eff_use f.push c
  · eff
  · exact ⟨hc.1.push _,hc.2⟩

end OAI.NumberTheory.Transcendence.Effective.FramePerf
