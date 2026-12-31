module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord.Strong
public import OAI.NumberTheory.Langlands.Recording.HasDotPerm.DotPermAPI

import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.SampleMoments
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-! # From separating permutations to initial strong matches -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord

open Gap Recording
open scoped BigOperators

section

variable {I S : Type} [Fintype I] [DecidableEq I] [Finite S] [Nonempty I]
  {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  {X : S → C} (p : S → Equiv.Perm I) (F : Score (Sb (bipro X))) (n : ℕ)

lemma merit_univ :
    merit ⟨p, Finset.univ⟩ F n = 𝔼 y, 𝔼 x : I × Fin n → Bool, F.width (dotCharge p x y) := by
  have : density ⟨p, Finset.univ⟩ = 1 := by
    unfold density Match.r
    have : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Finset.card_univ, div_self (by positivity)]
  rw [merit, this, one_mul, expect_sample]
  unfold Match.dot dotCharge Match.r
  simp_rw [Finset.card_univ]

end

lemma start_of_dot {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    [Nonempty I] [Nonempty S] {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    {b : ℕ} {H : ℝ} (hb : 0 < b) (hH : 1 ≤ H) (h : DotPerm C I S b H) :
    ∃ (X : S → C) (M : Match I S) (F : Score (Sb (bipro X))),
      Strong M F (1024*b) (32*H) ∧ M.A = Finset.univ := by
  obtain ⟨E,hE,F,p,hf,hr,_,hl,hb',hw⟩ := h
  refine ⟨fun _ => E, ⟨p, Finset.univ⟩, F, ⟨by linarith, by positivity, ?_,
    Finset.univ_nonempty, hf, hr, ?_, hl, ?_⟩, rfl⟩
  · rw [Length.apply_bipro]
    exact Finset.sum_pos (fun _ _ => hE) Finset.univ_nonempty
  · push_cast
    rw [Real.sqrt_mul (by norm_num), show (1024:ℝ) = 32^2 by norm_num,
      Real.sqrt_sq (by norm_num),
      mul_div_mul_left _ _ (by norm_num)]
    exact hb'
  · rw [merit_univ]
    exact (one_div_le_one_div_of_le (one_pos.trans_le hH) (by linarith)).trans
      (hw _ (by omega))

open Filter

lemma start [HasDotPerm.{0}] :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C] [QLinear C],
      Separating C → ∀ n₀ : ℕ, ∃ n ≥ n₀,
        ∃ (I S : Type) (_ : Fintype I) (_ : Nonempty I) (_ : DecidableEq I) (_ : Fintype S)
          (X : S → C) (M : Match I S) (F : Score (Sb (bipro X))),
          Strong M F n H ∧ M.A = Finset.univ := by
  obtain ⟨H,hH,h⟩ := HasDotPerm.get.{0}
  refine ⟨32*H, by linarith, ?_⟩
  intro C _ _ _ _ hC n₀
  obtain ⟨b,hb,h⟩ := ((eventually_gt_atTop n₀).and h).exists
  have : Nonempty (Places b) := ⟨Sum.inl ⟨0, by unfold half; positivity⟩⟩
  exact ⟨1024*b, by omega, Places b, Sectors b, inferInstance, this, inferInstance,
    inferInstance, start_of_dot (by omega) hH (h C hC)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord
