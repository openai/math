module

public import OAI.NumberTheory.Langlands.RampLevels
public import OAI.NumberTheory.Langlands.ScoreLaw
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Ramp laws and moments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.IsRamp

open MeasureTheory Set

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {p : ℝ → L} {m : ℝ}

omit [CutOK L] in
theorem le_rk_top (h : IsRamp p m) : m ≤ rk (⊤ : L) :=
  h.rk_one ▸ rk_mono le_top

theorem law (h : IsRamp p m) :
    (Score.ramp p).law = m.toNNReal • volume.restrict (Icc (0:ℝ) 1) +
      (rk (⊤ : L) - m).toNNReal • Measure.dirac 0 := by
  have add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : Set ℝ) :
      (μ + ν).real s = μ.real s + ν.real s := by
    simp only [measureReal_def, Measure.add_apply,
      ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top ν s)]
  apply Score.law_unique
  refine ⟨inferInstance, fun t => ?_⟩
  rw [add, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply,
    measureReal_restrict_apply measurableSet_Ici,
    show Ici t ∩ Icc 0 1 = Icc (max t 0) 1 by ext; simp [and_assoc], Real.volume_real_Icc,
    Real.coe_toNNReal _ h.nonneg, Real.coe_toNNReal _ (sub_nonneg.mpr h.le_rk_top)]
  by_cases ht : t ≤ 0
  · have H : (Score.ramp p).ge t = ⊤ := by
      exact (Score.ge_eq_top ..).mpr ((Score.constant_mono ht).trans (Score.ramp_nonneg p))
    simp [measureReal_def, ht, H]
  rw [max_eq_left (le_of_not_ge ht), show (Measure.dirac 0).real (Ici t) = 0 by
    simp [measureReal_def, ht], mul_zero, add_zero]
  rcases le_or_gt t 1 with ht'|ht'
  · have hh : 1-t ∈ Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr ht', sub_lt_self _ (not_le.mp ht)⟩
    have hh' := h.ge hh
    rw [sub_sub_cancel] at hh'
    rw [max_eq_left hh.1, hh', h.rk_eq ⟨hh.1,hh.2.le⟩]
  · have H : (Score.ramp p).ge t = ⊥ :=
      bot_unique (((Score.ramp p).ge_le_gt ht').trans_eq (Score.gt_ramp_one p))
    rw [H, rk_bot, max_eq_right (sub_nonpos.mpr ht'.le), mul_zero]

theorem integral (h : IsRamp p m) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(Score.ramp p).law =
      m * (∫ x in (0:ℝ)..1, f x) + (rk (⊤ : L) - m) * f 0 := by
  rw [h.law, integral_add_measure, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac,
    NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul,
    Real.coe_toNNReal _ h.nonneg, Real.coe_toNNReal _ (sub_nonneg.mpr h.le_rk_top),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
  · exact hf.integrableOn_Icc.smul_measure (by simp)
  · exact (integrable_dirac (by simp)).smul_measure (by simp)

theorem mean (h : IsRamp p m) : (Score.ramp p).mean = m / 2 := by
  rw [Score.mean, h.integral (by fun_prop), integral_id]
  ring

theorem pair_self (h : IsRamp p m) : (Score.ramp p).pair (Score.ramp p) = m / 3 := by
  rw [Score.pair_self_eq_integral, h.integral (by fun_prop), integral_pow]
  ring

theorem call (h : IsRamp p m) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∫ x, max (x - t) 0 ∂(Score.ramp p).law = m * (1-t)^2 / 2 := by
  have c : Continuous (fun x => max (x - t) 0) := by fun_prop
  have i₁ : (∫ x in 0..t, max (x - t) 0) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans (by simp)
    rw [Set.uIcc_of_le ht.1]
    exact fun x hx => max_eq_right (sub_nonpos.mpr hx.2)
  have i₂ : (∫ x in t..1, max (x - t) 0) = (1-t)^2 / 2 := by
    refine (intervalIntegral.integral_congr (g := fun x => x-t) ?_).trans ?_
    · rw [Set.uIcc_of_le ht.2]
      exact fun x hx => max_eq_left (sub_nonneg.mpr hx.1)
    · rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable ..)
         (continuous_const.intervalIntegrable ..), integral_id,
         intervalIntegral.integral_const, smul_eq_mul]
      ring
  rw [h.integral c, ← intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable 0 t) (c.intervalIntegrable t 1), i₁, i₂,
    max_eq_right (sub_nonpos.mpr ht.1)]
  ring

end OAI.NumberTheory.Langlands.IsRamp
