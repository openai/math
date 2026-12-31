module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Match.Efficient

import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.SampleMoments
import OAI.NumberTheory.Langlands.HeadMean
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Strong match quality

The efficiency criterion with event loss and positive density of active positions.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord

open Gap Recording
open scoped BigOperators

variable {I S : Type} [Fintype I] (M : Match I S)

/-- Square root of active proportion. -/
@[expose] def density := √M.r / √(Fintype.card I)

lemma density_nonneg : 0 ≤ density M := by unfold density; positivity

lemma density_le_one : density M ≤ 1 := by
  apply div_le_one_of_le₀ _ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.card_le_univ _))

variable [DecidableEq I] [Finite S] {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  {X : S → C} (F : Score (Sb (bipro X))) (n : ℕ)

/-- Width on the scale normalized by whole size. -/
@[expose] def merit := density M * 𝔼 ω : Sample I n, F.width (M.dot ω)

structure Strong (M : Match I S) (F : Score (Sb (bipro X))) (n : ℕ) (H : ℝ) : Prop where
  one : 1 ≤ H
  pos : 0 < n
  mass : 0 < len C (bipro X)
  active : M.A.Nonempty
  finite : F.FiniteStep
  range : F.InRange (-1) 1
  bit : bitCost F M.p ≤ H / √n
  loss : EventLoss F M.p (1 / √(Fintype.card I))
  test : 1 / H ≤ merit M F n

variable {M F n} {H : ℝ}

lemma Strong.mono (h : Strong M F n H) {H' : ℝ} (h' : H ≤ H') :
    Strong M F n H' :=
  { h with
    one := h.one.trans h'
    bit := h.bit.trans (div_le_div_of_nonneg_right h' (Real.sqrt_nonneg _))
    test := (one_div_le_one_div_of_le (one_pos.trans_le h.one) h').trans h.test }

lemma Strong.efficient (h : Strong M F n H) : M.Efficient F n H := by
  refine ⟨h.active, h.pos, h.finite, h.range, h.bit, ?_⟩
  apply le_of_not_gt
  intro h'
  by_cases d : density M = 0
  · exact (one_div_pos.mpr (one_pos.trans_le h.one)).not_ge
      (by simpa [merit,d] using h.test)
  refine h.test.not_gt ((mul_lt_mul_of_pos_left h'
    ((density_nonneg M).lt_of_ne (Ne.symm d))).trans_le ?_)
  exact mul_le_of_le_one_left (one_div_nonneg.mpr (zero_le_one.trans h.one)) (density_le_one M)

lemma merit_empty (F : Score (Sb (bipro X))) (n : ℕ) (he : M.A = ∅) :
    merit M F n = 0 := by simp [merit, density, Match.r, he]

lemma merit_le (M : Match I S) (hf : F.InRange (-1) 1) (hn : 0 < n) :
    merit M F n ≤ density M * 2 := by
  rcases Finset.eq_empty_or_nonempty M.A with he|he
  · rw [merit_empty F n he]
    exact mul_nonneg (density_nonneg M) (by norm_num)
  let := Fintype.ofFinite S
  have key (ω : Sample I n) :
      F.width (M.dot ω) ≤ ∑ s, bipro.share X s * (1 + M.dot ω s ^ 2) := by
    obtain ⟨o,p,h⟩ := Score.exists_width_eq_headMean (X := X) (M.dot ω)
    rw [h F hf.l2]
    apply Finset.sum_le_sum
    intro s _
    refine mul_le_mul_of_nonneg_left ?_ (bipro.share_nonneg X s)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc
      _ ≤ |M.dot ω s| * (1 + 1) :=
        mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
          (hf.abs_headMean_le zero_le_one p s) (hf.abs_headMean_le zero_le_one o s))) (abs_nonneg _)
      _ ≤ _ := by nlinarith [sq_nonneg (1 - |M.dot ω s|), sq_abs (M.dot ω s)]
  apply mul_le_mul_of_nonneg_left _ (density_nonneg M)
  refine (Finset.expect_le_expect (fun ω _ => key ω)).trans ?_
  simp_rw [Finset.expect_sum_comm, ← Finset.mul_expect, Finset.expect_add_distrib,
    M.dot_sq he hn, Finset.expect_const Finset.univ_nonempty, ← Finset.sum_mul]
  linarith [bipro.sum_share_le_one X]

lemma Strong.density (h : Strong M F n H) : 1 ≤ 2 * H * density M := by
  have := (div_le_iff₀ (one_pos.trans_le h.one)).mp (h.test.trans (merit_le M h.range h.pos))
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord
