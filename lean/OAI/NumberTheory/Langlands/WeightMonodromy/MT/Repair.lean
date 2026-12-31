module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Model
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FiniteAPI

import Mathlib.Tactic.Linarith

/-!
# Simultaneous repair

MT3 and MT9: simultaneously promote to a list of readings,
moving and charging little if each error is small.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN

variable {G : Geo finiteKit} [FiniteAPI G]

private lemma repair_linear (L : List (Test G)) {δ} (hd : 0 ≤ δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ η, 0 ≤ η →
      ∀ (X : MT.L) (x : State G X) (draw : X → Ω) (b), LowAll x b →
      (∀ t ∈ L, miss t.r x (t.f ∘ draw) ≤ η) →
      ∃ y : State G X, Improves y x ∧
        (∀ t ∈ L, Sees t.r y (t.f ∘ draw)) ∧
        dist y x ≤ C * η ∧ cost δ y ≤ cost δ x + C * η := by
  induction L with
  | nil =>
    refine ⟨1,one_pos,fun η hη X x _ _ _ _ => ⟨x,Improves.refl _,?_,?_,?_⟩⟩
    · simp
    · simpa only [dist_self, one_mul]
    · simpa only [one_mul, le_add_iff_nonneg_right]
  | cons t l ih =>
    obtain ⟨C,hC,h⟩ := ih
    have hf := fee_nonneg hd t.r
    refine ⟨C + fee δ t.r + 1, by linarith, ?_⟩
    intro η hη X x draw b hx herr
    obtain ⟨z,hz,hzL,hzd,hzc⟩ := h η hη X x draw b hx
      (fun t ht => herr t (List.mem_cons_of_mem _ ht))
    have hm : miss t.r z (t.f ∘ draw) ≤ η :=
      (hz t.r _).trans (herr t List.mem_cons_self)
    have hy := promote_improves t.r z (t.f ∘ draw)
    refine ⟨_,hy.trans hz, ?_, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with he|hu
      · rw [he]
        exact promote_sees _ (hz.low hx) _
      · exact hy.sees (hzL _ hu)
    · refine (dist_triangle _ z _).trans ?_
      exact (add_le_add ((promote_move ..).trans hm) hzd).trans
        (by linarith only [mul_nonneg hf hη])
    · refine (promote_fee _ _ _ hd).trans ?_
      exact (add_le_add hzc (mul_le_mul_of_nonneg_left hm hf)).trans
        (by linarith only [hη])

lemma repair (L : List (Test G)) {δ} (hd : 0 ≤ δ) {ε} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (X : MT.L) (x : State G X) (draw : X → Ω) (b), LowAll x b →
      (∀ t ∈ L, miss t.r x (t.f ∘ draw) ≤ η) →
      ∃ y : State G X, Improves y x ∧
        (∀ t ∈ L, Sees t.r y (t.f ∘ draw)) ∧
        dist y x ≤ ε ∧ cost δ y ≤ cost δ x + ε := by
  obtain ⟨C,hC,h⟩ := repair_linear L hd
  have hv := div_pos hε hC
  refine ⟨_,hv,?_⟩
  simpa only [mul_div_cancel₀ ε hC.ne'] using h _ hv.le

end OAI.NumberTheory.Langlands.WeightMonodromy.MT


