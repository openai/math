module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Paint
public import OAI.MeasureTheory.Langlands.AddsTo
import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.Score.PairLayer

/-!
# Elementary score estimates used for ASC
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open MeasureTheory.Langlands

open GaloisReciprocity

open _root_.MeasureTheory Set

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-! ## Cone estimates -/

variable (X Y Z W : Score2 L)

theorem pair_le : X.pair Y ≤ dist X 0 * dist Y 0 := by
  rw [← Score2.pairing_eq]
  exact (le_abs_self _).trans (abs_pairing_le ..)

theorem pair_err_left : X.pair Z ≤ Y.pair Z + dist X Y * dist Z 0 := by
  rw [← Score2.pairing_eq, ← Score2.pairing_eq, ← sub_le_iff_le_add']
  exact (le_abs_self _).trans (abs_pairing_sub_le ..)

theorem pair_err : X.pair Y ≤ X.pair Z + dist X 0 * dist Y Z := by
  rw [mul_comm, Score.pair_comm X.toScore, Score.pair_comm X.toScore]
  exact pair_err_left Y Z X

theorem dist_add : dist (X+Y) (Z+W) ≤ dist X Z + dist Y W := by
  rw [← Score2.coneAdd_eq, ← Score2.coneAdd_eq]
  exact dist_coneAdd_le ..

theorem size_add : dist (X+Y) 0 ≤ dist X 0 + dist Y 0 := by
  simpa using dist_add X Y 0 0

variable {a b r : ℝ}

theorem size_sq : dist X 0 ^ 2 = X.pair X := Score.d2_zero_sq X.toScore

theorem size_le (h : X.InRange (-b) b) (hb : 0 ≤ b) (hr : rk (⊤ : L) ≤ 1) :
    dist X 0 ≤ b := by
  apply le_of_sq_le_sq _ hb
  rw [size_sq, Score.pair_self_eq_integral]
  calc
    _ ≤ ∫ _:ℝ, b^2 ∂X.law := by
      apply integral_mono_ae X.l2 (integrable_const _)
      filter_upwards [Score.ae_mem_iff.mpr h] with t ht
      exact sq_le_sq' ht.1 ht.2
    _ ≤ _ := by
      rw [integral_const, Score.law_real_univ, smul_eq_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) hr

theorem mean_lower (hr : rk (⊤ : L) ≤ 1) :
    Y.mean - dist X Y ≤ X.mean := by
  let U := Score2.ind (⊤ : L)
  have hu : dist U 0 ≤ 1 := by
    apply size_le U _ zero_le_one hr
    exact (Score.inRange_ind _).mono (by norm_num) le_rfl
  apply sub_le_iff_le_add.mpr
  rw [← Score.pair_ind_top, ← Score.pair_ind_top X.toScore, dist_comm X]
  exact (pair_err_left Y X U).trans
    (add_le_add le_rfl (mul_le_of_le_one_right dist_nonneg hu))

/-! ## Trimming -/

private theorem trim_clip (r : ℝ) : trim r X = X.clip (-r) r := sup_comm _ _

theorem trim_range (hr : 0 ≤ r) : (trim r X).InRange (-r) r := by
  rw [trim_clip]; exact Score.inRange_clip _ (neg_le_self hr)

theorem trim_same (h : X.InRange (-r) r) : trim r X = X := by
  rw [trim_clip]; exact Score2.toScore_injective h.clip_eq

theorem trim_ge {t} (ht : t ∈ Ioc (-r) r) : (trim r X).ge t = X.ge t := by
  rw [trim_clip, Score2.toScore_clip, Score.ge_clip, ite_eq_right ht.1.not_ge, ite_eq_left ht.2]

theorem trim_dist (r) : dist (trim r X) (trim r Y) ≤ dist X Y := by
  rw [trim_clip, trim_clip]; exact Score2.dist_clip_clip_le ..

theorem trim_size (hr : 0 ≤ r) : dist (trim r X) 0 ≤ dist X 0 := by
  have h : (0 : Score2 L).InRange (-r) r :=
    ⟨Score.constant_mono (neg_nonpos.mpr hr), Score.constant_mono hr⟩
  simpa only [trim_same _ h] using trim_dist X 0 r

/-! ## Layer cake over intervals -/

theorem const_integral (h : a ≤ b) (c : ℝ) :
    AddsTo (volume.restrict (Ioc a b)) (fun _ => c) ((b-a)*c) := by
  simpa [Real.volume_real_Ioc, h] using AddsTo.const (volume.restrict (Ioc a b)) c

theorem pair_integral (h : Y.InRange a b) (ha : a ≤ 0) (hb : 0 ≤ b) :
    AddsTo (volume.restrict (Ioc a b))
      (fun t => X.pair (.ind (Y.ge t))) (X.pair Y - a*X.mean) := by
  obtain ⟨hi,he⟩ := X.l2.pair_by_layer Y.l2
  have l : AddsTo volume (X.pairLayer Y) (X.pair Y) := ⟨hi, he.symm⟩
  have c := (const_integral ha X.mean).indicator measurableSet_Ioc
  rw [zero_sub, neg_mul] at c
  rw [sub_eq_add_neg]
  apply AddsTo.of_indicator measurableSet_Ioc
  apply (l.add c).congr
  intro t
  rcases le_or_gt t a with ht|ht
  · simp [Score.pairLayer, h.ge_eq_top ht, ht.trans ha, indicator, ht.not_gt]
  rcases le_or_gt t b with hu|hu
  · by_cases h0 : t ≤ 0 <;> simp [Score.pairLayer, indicator, ht, hu, h0]
  · simp [Score.pairLayer, h.ge_eq_bot hu, indicator, hu.not_ge, (hb.trans_lt hu).not_ge]

theorem mean_integral (h : X.InRange a b) (ha : a ≤ 0) (hb : 0 ≤ b) :
    AddsTo (volume.restrict (Ioc a b))
      (fun t => rk (X.ge t)) (X.mean - a*rk (⊤ : L)) := by
  simpa using pair_integral (Score2.constant 1) X h ha hb

theorem pair_ind_integral (h : X.InRange a b) (ha : a ≤ 0) (hb : 0 ≤ b) (x : L) :
    AddsTo (volume.restrict (Ioc a b))
      (fun t => rk (x ⊓ X.ge t)) (X.pair (.ind x) - a*rk x) := by
  rw [Score.pair_comm]
  simpa using pair_integral (.ind x) X h ha hb

/-- Half second moment from integrating t times tail. -/
theorem second_integral (h : X.InRange a b) :
    AddsTo (volume.restrict (Ioc a b))
      (fun t => t * rk (X.ge t)) ((dist X 0 ^ 2 - a^2 * rk (⊤ : L)) / 2) := by
  let μ := volume.restrict (Ioc a b)
  let f (t x : ℝ) := if t ≤ x then t else 0
  have hi : Integrable (Function.uncurry f) (μ.prod X.law) := by
    have he : Integrable (fun x => x) μ := continuous_id.integrableOn_Ioc
    exact (he.comp_fst X.law).indicator (measurableSet_le measurable_fst measurable_snd)
  have row (t : ℝ) : (∫ x, f t x ∂X.law) = t * rk (X.ge t) := by
    change (∫ x, (Ici t).indicator (fun _ => t) x ∂X.law) = _
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
      Score.law_real_Ici, mul_comm]
  have col (x) (hx : x ∈ Icc a b) : (∫ t, f t x ∂μ) = (x^2 - a^2)/2 := by
    change (∫ t, (Iic x).indicator (fun y => y) t ∂(volume.restrict _)) = _
    have e : Iic x ∩ Ioc a b = Ioc a x := by
      ext
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans hx.2⟩⟩
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      e, ← intervalIntegral.integral_of_le hx.1, integral_id]
  simp_rw [← row]
  refine ⟨hi.integral_prod_left, (integral_integral_swap hi).trans ?_⟩
  apply (integral_congr_ae ((Score.ae_mem_iff.mpr h).mono col)).trans
  rw [integral_div, integral_sub X.l2 (integrable_const _), integral_const,
    Score.law_real_univ, smul_eq_mul, size_sq, Score.pair_self_eq_integral, mul_comm]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
