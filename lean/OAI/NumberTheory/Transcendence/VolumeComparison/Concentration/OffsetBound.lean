module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.BudgetTransfer
import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Delta

/-!
# Budget cap through dilation and offset

Solution. As in existing rules.
Offset dilation formula adapts LocalEstimates.Exec.Carry TaylorBill.dilate proof
(unbundled it and dropped Taylor-specific hypotheses for use here).
Offset puff as in Puiseux.Growth shift_sum (there summability),
CompatibleLocalPrices.Rate delta_eq_add (there combining costs).
-/

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Concentration

open Puiseux

variable {J K : Type} [Field K] [NumberField K] {e : J → ℕ+}
variable {d : Level} {N X L A : ℝ} {S : J → ℝ} {s : GrowthBudget K e}

private lemma offset_dilate (n : ℕ) :
    (s.dilate n).offset = s.offset * n := by
  rw [mul_comm]
  simp only [GrowthBudget.offset, s.dilate_b, ← Finset.mul_expect, tsum_mul_left]

private lemma offset_puff (c : ℝ) :
    (s.puff c).offset = s.offset + max c 0 := by
  simp only [GrowthBudget.offset, GrowthBudget.puff_b, Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty]
  exact (s.b_summable.hasSum.add (hasSum_ite_eq _ _)).tsum_eq

private lemma capRules (h : Cap d N X L A e S s) : CapRules d N X L A S s where
  puff c := {
    depths := h.depths
    slope := h.slope
    pole j := (h.pole j).trans (add_le_add le_rfl <|
      le_add_of_nonneg_right (le_max_right _ _))
    offset := by change (s.puff c).offset ≤ _; rw [offset_puff]; exact add_le_add h.offset le_rfl
  }
  dilate hN n hn := by
    have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    refine ⟨fun j => ⟨(h.depths j).1, (h.depths j).2.trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hN hn₁) d.k_pos.le)⟩, ?_, ?_, ?_⟩
    · change (s.dilate n).offset ≤ _
      rw [offset_dilate]
      exact mul_le_mul_of_nonneg_right h.offset (Nat.cast_nonneg _)
    · intro j
      rw [mul_right_comm N]
      exact (h.slope j).trans (le_mul_of_one_le_right ((s.slope_nonneg j).trans (h.slope j)) hn₁)
    · intro j
      rw [s.dilate_m, Int.cast_mul, Int.cast_natCast, mul_div_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left (h.pole j) (Nat.cast_nonneg n))
        (le_of_eq ?_)
      ring
  adjust hN hL hA hX := {
    depths j := ⟨hL.trans (h.depths j).1, (h.depths j).2.trans
      (mul_le_mul_of_nonneg_right hN d.k_pos.le)⟩
    offset := h.offset.trans hA
    slope j := (h.slope j).trans hX
    pole j := (h.pole j).trans (add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hN (div_nonneg d.R_pos.le d.k_pos.le)) d.lam_pos.le) hA)
  }

public theorem offsetBound_holds : Staff := ⟨capRules⟩

end OAI.NumberTheory.Transcendence.VolumeComparison.Concentration
