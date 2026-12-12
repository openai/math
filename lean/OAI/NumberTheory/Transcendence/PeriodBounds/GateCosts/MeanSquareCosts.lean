module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SingularDrift
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MatrixCosts

/-!
# Bills cover RMS
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel ComplexGL ThetaGates
open scoped BigOperators

variable {I J : Type} [DecidableEq I] [Fintype I] [Nonempty I]
  [DecidableEq J] [Fintype J] [Nonempty J] {c : ℝ}

omit [Nonempty I] in
lemma pitch_sq_le {g : ComplexGL I} (h : Bill g.val c) :
    (𝔼 i, pitch g i ^ 2) ≤ c := by
  obtain ⟨r, ⟨u, hu, v, hv, h⟩, hr⟩ := h
  obtain ⟨e,k⟩ := pitches (stave g) ⟨r, u, v, hu.2, hv.2, h⟩
  exact le_of_eq_of_le (Fintype.expect_equiv e _ _ (fun i => congrArg (· ^ 2) (k i))) hr

lemma sd_sq_bill {g : ComplexGL I} (h : Bill g.val c) :
    sd (pitch g) ^ 2 ≤ c :=
  (sd_sq_le _).trans (pitch_sq_le h)

lemma sd_sq_tab {g : I → ComplexGL J} (h : Tab (fun i => (g i).val) c) :
    sd (pitch (block g)) ^ 2 ≤ c := by
  rw [sd_pitch_blocks]
  obtain ⟨d,k,m⟩ := h
  apply (sd_sq_le _).trans
  apply le_trans _ m
  rw [← Finset.univ_product_univ, Finset.expect_product]
  apply Finset.expect_le_expect
  intro i _
  exact pitch_sq_le (g := g i) (k i)

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
