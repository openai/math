module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Scan
public import OAI.CategoryTheory.Langlands.ReductionTail
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BLWindow

/-!
# Charging a generic cut against arbitrary background
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands

open Real

open FB Rates Set
open scoped Ac

variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable (A : Row (FB C)) {H : ℝ}

omit [GenericKit] [LengthComplete C] in
lemma slot_gap (h : 0 ≤ H) (b b' : Sb (win H A.obj)) :
    gap (slot A b) (slot A b') = gap b b' / A.dim := by
  rw [gap_eq,gap_eq,← slot_sup A h,slot_rank A h,slot_rank A h]
  ring

omit [GenericKit] [LengthComplete C] in
lemma slot_tau (h : 0 ≤ H) (b : Sb (win H A.obj)) {t} (ht : 0 ≤ t) :
    slot A ((tau t _).push b) = shift (slot A b) (-t) ⊔ shift 0 (-H) := by
  unfold slot
  rw [← win_tau,BL.ofSb_push h,BF.bd_tau,
    ← A.point_base,← A.point_shift,← A.point_shift,← A.point_sup]
  congr 1
  apply eq_of_forall_ge_iff
  intro Y
  rw [BF.push_le,sup_le_iff]
  rw [← tauIso_hom ht,← BF.act_le, BF.act_tauIso]; rfl

/-- Ideal cost with large clipping width `W`, divided by billed mass `m`. -/
def ideal (W m : ℝ) (c : Cut A) (b : Sb (win H A.obj)) (s : ℝ) :=
  gap (coin A W c) (shift (slot A b) (H - s)) / m

variable {W m : ℝ}

lemma ideal_eq (h : 0 ≤ H) (hw : H ≤ W) (c : Cut A) (b : Sb (win H A.obj))
    {s} (hs : s ≤ H) :
    ideal A W m c b s = gap (genTail H s c) b / A.dim / m := by
  have hf : shift 0 (-H) ≤ shift (slot A b) (H - s) := by
    refine (slot_ge A h b).trans ?_
    simpa using shift_mono (le_refl (slot A b)) (sub_nonneg.mpr hs)
  rw [ideal,← slot_gap A h,genTail,slot_tau A h _ (sub_nonneg.mpr hs),gap_floor _ (slot_ge A h b),
    gap_shift_left,neg_neg, ← coin, ← coin_clip A c h hw,gap_floor _ hf]

lemma coin_overpay (hw : 0 ≤ W) (c : Cut A) {t} (ht : 0 ≤ t) :
    t * sale A c ≤ gap (coin A W c) (shift 0 (-t)) := by
  rcases le_total t W with h|h
  · exact ((coupon A hw c).rate ⟨ht,h⟩).ge
  · rw [← (coupon A ht c).rate ⟨ht,le_rfl⟩, ← coin_clip A c hw h]
    exact gap_mono_left le_sup_left _

lemma brace (h : 0 ≤ H) (hw : H ≤ W) (c : Cut A) (b : Sb (win H A.obj))
    (hm : 0 < m) {α} (ha : 0 < α) (hc : 2*α*m ≤ sale A c) :
    Brace H α (ideal A W m c b) where
  H_nn := h
  zero := by rw [ideal_eq A h hw _ _ h,genTail_nonpos H le_rfl]; simp
  mono _ _ _ _ le := div_le_div_of_nonneg_right (gap_anti_right
    (shift_mono le_rfl (sub_le_sub_left le _)) _) hm.le
  positive := ha
  nonneg _ := div_nonneg (gap_nonneg ..) hm.le
  high s hs := by
    rw [ideal,ideal,sub_self,shift_zero,← neg_sub s,← gap_shift_left]
    rw [le_div_iff₀ hm,add_mul,div_mul_cancel₀ _ hm.ne',mul_assoc]
    nth_rw 2 [← inf_eq_right.mpr (slot_le A b)]
    rw [gap_meet,add_comm]
    apply add_le_add
    · rw [gap_shift_left]
      exact (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hs)).trans
        (coin_overpay A (h.trans hw) c (sub_nonneg.mpr hs))
    · apply gap_mono_left
      exact le_inf (by simpa using shift_mono (le_refl (coin A W c)) (sub_nonneg.mpr hs))
        (slot_le ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
