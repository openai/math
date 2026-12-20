module

public import OAI.NumberTheory.ShaFiniteness.Flags.Canon.First
import Mathlib.MeasureTheory.Measure.Prod

/-! Identify the finite-distance component by Tonelli. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.HeckeWeil.AR.ELat
open scoped ENNReal

namespace OAI.NumberTheory.ShaFiniteness.FrameFlags

universe u
variable {L : Type u} [RankLat L]

namespace First

private theorem calls_zero (x : First L) {s : ℝ} (hs : 0 < s) :
    eCall x 0 s + eCall 0 x s =
     ∫⁻ t, if s < |t| then ENNReal.ofReal |tailLen x t| else 0 := by
  have h : eCall x 0 s = eGap (move 0 (-s)) x := by rw [eGap_move_left, neg_neg, eCall]
  rw [h, eCall, eGap_eq, eGap_eq,
    ← lintegral_add_left (measurable_gap (move (0 : First L) (-s)).anti x.anti).ennreal_ofReal]
  apply lintegral_congr_ae
  have hae : ∀ᵐ t ∂volume, t ≠ -s := by
    simp [ae_iff]
  filter_upwards [hae] with t ht
  rw [tail_abs, move_apply, move_apply, zero_apply, zero_apply, zero_apply]
  simp only [sub_nonpos]
  rcases lt_or_ge t (-s) with h|h
  · have h' : t ≤ s := by linarith
    have h'' : t ≤ 0 := by linarith
    have hs : s < |t| := by rw [abs_of_nonpos h'']; linarith
    rw [ite_eq_left h.le, ite_eq_left h', ite_eq_left h'', ite_eq_left hs, gap_of_le le_top,
      gap_of_ge le_top, dist_top]
    simp
  · rw [ite_eq_right (lt_of_le_of_ne h ht.symm).not_ge, gap_of_le bot_le]
    rcases le_or_gt t s with k|k
    · rw [ite_eq_left k, gap_of_le le_top, ite_eq_right (abs_le.mpr ⟨h,k⟩).not_gt]
      simp
    · rw [ite_eq_right k.not_ge, gap_of_ge bot_le, ite_eq_left (k.trans_le (le_abs_self _)),
        ite_eq_right (hs.trans k).not_ge, dist_bot]
      simp

theorem sq_zero (x : First L) :
    eD x 0 ^ 2 = 2 * ∫⁻ t, ENNReal.ofReal ‖|t| * tailLen x t‖ := by
  rw [sq_eD, eDsq]
  congr 1
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun _ h => calls_zero x h),
    lintegral_lintegral_swap]
  · refine lintegral_congr fun t => ?_
    rw [show (fun s => if s < |t| then ENNReal.ofReal |tailLen x t| else 0) =
        (Iio |t|).indicator (fun _ => ENNReal.ofReal |tailLen x t|) from by
          ext; simp [indicator],
      lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm, Ioi_inter_Iio, setLIntegral_const, Real.volume_Ioo]
    rw [Real.norm_eq_abs, abs_mul, abs_abs, ENNReal.ofReal_mul (abs_nonneg _), sub_zero,
      mul_comm]
  · exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd.norm)
      (((measurable_tail x.anti).comp measurable_snd).norm.ennreal_ofReal)
      measurable_const).aemeasurable

theorem near_iff (x : First L) : eD x 0 < ⊤ ↔ IsFil x := by
  have hm := (measurable_id.norm.mul (measurable_tail x.anti))
  have hpow : eD x 0 < ⊤ ↔ eD x 0 ^ 2 < ⊤ := by simp [ENNReal.pow_lt_top_iff]
  rw [hpow, sq_zero, ENNReal.mul_lt_top_iff, ← hasFiniteIntegral_iff_norm]
  constructor
  · intro h
    have hi : Integrable (fun t => |t| * tailLen x t) := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rcases h with h | h | h
      · exact h.2
      · simp at h
      · rw [hasFiniteIntegral_iff_norm, h]; simp
    exact ⟨x.anti, x.left, by simpa only [add_mul, one_mul] using! x.int.add hi⟩
  · intro h
    have hi : Integrable (fun t => |t| * tailLen x t) := by
      exact (h.tail.sub x.int).congr (Eventually.of_forall fun t => by simp [add_mul])
    exact Or.inl ⟨by simp, hi.2⟩

end First
end OAI.NumberTheory.ShaFiniteness.FrameFlags
