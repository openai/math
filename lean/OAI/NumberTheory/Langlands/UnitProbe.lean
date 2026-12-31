module

public import OAI.NumberTheory.Langlands.FrequencyBound.Frequency
public import OAI.Analysis.Langlands.FourierDefs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import OAI.Analysis.Langlands.LaplaceDecay
import OAI.Analysis.Langlands.AngularFourierInversion
import OAI.NumberTheory.Langlands.UnitDecay
import OAI.Analysis.Langlands.TransformMajorant
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spectral unit probes

Symmetrize the transform-majorant bump with its complex conjugate.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open MeasureTheory Set
open scoped ComplexConjugate ContDiff

public lemma angFT_shift_log_bound {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {μ : Measure ℝ} (hμ : FrequencyBound μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ,
      Integrable (fun t ↦ angFT φ (t - T)) μ ∧
      ‖∫ t, angFT φ (t - T) ∂μ‖ ≤ C * Real.log (2 + |T|) := by
  obtain ⟨B, hb⟩ := laplace_decay_of_compact (n := 2) (hφ.of_le (by decide)) hc 0 0
  have bd (t : ℝ) : ‖angFT φ t‖ ≤ B * (1 + |t|)^(-(2:ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv,
      le_div_iff₀' (by positivity)]
    simpa [angFT] using hb (Complex.I * t) (by simp)
  have hB : 0 ≤ B := (norm_nonneg _).trans (by simpa using bd 0)
  obtain ⟨D, hD, hd⟩ := hμ.growth
  obtain ⟨K, hK, hk⟩ := integral_bound_neg_rpow_log (by norm_num : 1 < (2 : ℝ))
  refine ⟨B * (K*D), by positivity, fun T ↦ ?_⟩
  obtain ⟨hi, he⟩ := hk μ 0 D le_rfl hD (by simpa using hd) T
  refine ⟨(hi.const_mul B).mono'
    ((continuous_angFT _).comp (continuous_id'.sub continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ bd _), ?_⟩
  refine (norm_integral_le_of_norm_le (hi.const_mul B)
    (Filter.Eventually.of_forall fun t ↦ bd _)).trans ?_
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa using he) hB

private def shift (φ : ℝ → ℂ) (T x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ↑(-T) * x) * φ x

private lemma shift_smooth {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (T : ℝ) :
    ContDiff ℝ ∞ (shift φ T) :=
  ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).mul hφ

private lemma norm_shift (φ : ℝ → ℂ) (T x : ℝ) : ‖shift φ T x‖ = ‖φ x‖ := by
  simp [shift, Complex.norm_exp]

private lemma angFT_shift (φ : ℝ → ℂ) (T t : ℝ) :
    angFT (shift φ T) t = angFT φ (t - T) := by
  rw [sub_eq_add_neg]
  exact angFT_exp_smul ..

private lemma lower {ν : Measure ℝ} (hν : FrequencyBound ν)
    {h : ℝ → ℂ} (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hp : ∀ t, 0 ≤ (angFT h t).re) (T : ℝ) (hl : ∀ t, |t - T| ≤ 1 → 1 ≤ (angFT h t).re) :
    ν.real (Icc (T-1) (T+1)) ≤ (∫ t, angFT h t ∂ν).re := by
  obtain ⟨_, _, hb⟩ := angFT_shift_log_bound hd hc hν
  have hi : Integrable (angFT h) ν := by simpa using (hb 0).1
  have := hν.growth.isLocallyFiniteMeasure
  refine le_trans ?_ (integral_re hi).le
  refine le_trans ?_ (setIntegral_le_integral (s := Icc (T-1) (T+1)) hi.re
    (Filter.Eventually.of_forall hp))
  have := setIntegral_mono_on (integrableOn_const (C := (1:ℝ))
      (s := Icc (T-1) (T+1)) (μ := ν) isCompact_Icc.measure_lt_top.ne)
    hi.re.integrableOn measurableSet_Icc
    (fun t ⟨ht,ht'⟩ ↦ hl t (abs_le.mpr ⟨by linarith, by linarith⟩))
  simpa using this

public lemma exists_unit_probe (μ : Measure ℝ) (hμ : FrequencyBound μ) :
    ∃ (b : ℝ → ℝ), ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ,
      ∃ h : ℝ → ℂ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
        (∀ x, (h x).im = 0) ∧ (∀ x, ‖h x‖ ≤ b x) ∧
        ‖∫ t, angFT h t ∂μ‖ ≤ C * Real.log (2 + |T|) ∧
        ∀ ν : Measure ℝ, FrequencyBound ν →
          ν.real (Icc (T - 1) (T + 1)) ≤ (∫ t, angFT h t ∂ν).re := by
  obtain ⟨φ, hφ, hc, hs, hp, hl⟩ := exists_angFT_bump (r := 1) zero_lt_one
  obtain ⟨M, hm⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hM := (norm_nonneg _).trans (hm 0)
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩
  have hb (x : ℝ) : ‖φ x‖ ≤ M * b x := by
    by_cases hx : φ x = 0
    · rw [hx, norm_zero]; exact mul_nonneg hM b.nonneg
    · rw [b.one_of_mem_closedBall
        (Metric.mem_closedBall.mpr (by simpa using (hs x hx).le)), mul_one]
      exact hm _
  let ψ (x : ℝ) := conj (φ x)
  have hd : ContDiff ℝ ∞ ψ := Complex.conjCLE.contDiff.comp hφ
  have hc' : HasCompactSupport ψ := hc.comp_left (map_zero _)
  obtain ⟨C, hC, bd⟩ := angFT_shift_log_bound hφ hc hμ
  obtain ⟨D, hD, bd'⟩ := angFT_shift_log_bound hd hc' hμ
  refine ⟨fun x ↦ 2 * (M * b x), contDiff_const.mul (contDiff_const.mul b.contDiff),
    b.hasCompactSupport.mul_left.mul_left, C+D, add_nonneg hC hD, fun T ↦ ?_⟩
  let h := fun x ↦ shift φ T x + shift ψ (-T) x
  have cs : HasCompactSupport (shift φ T) := hc.mul_left
  have cs' : HasCompactSupport (shift ψ (-T)) := hc'.mul_left
  have hh : ContDiff ℝ ∞ h := (shift_smooth hφ T).add (shift_smooth hd _)
  have he t : angFT h t = angFT φ (t - T) + angFT ψ (t - -T) := by
    rw [← angFT_shift, ← angFT_shift]
    exact angFT_add ((shift_smooth hφ T).continuous.integrable_of_hasCompactSupport cs)
      ((shift_smooth hd _).continuous.integrable_of_hasCompactSupport cs') _
  have ge t : (angFT φ (t - T)).re ≤ (angFT h t).re := by
    rw [he, Complex.add_re]
    unfold ψ
    rw [angFT_conj, Complex.conj_re]
    exact le_add_of_nonneg_right (hp _).1
  refine ⟨h, hh, cs.add cs', fun x ↦ ?_, fun x ↦ ?_, ?_, fun ν hν ↦
    lower hν hh (cs.add cs') (fun t ↦ (hp _).1.trans (ge t)) T
      (fun t ht ↦ (hl _ ht).trans (ge t))⟩
  · have hh' : shift ψ (-T) x = conj (shift φ T x) := by simp [shift, ψ, ← Complex.exp_conj]
    simp [h, hh']
  · refine (norm_add_le ..).trans ?_
    dsimp only
    rw [norm_shift, norm_shift, two_mul]
    exact add_le_add (hb x) (by simpa [ψ] using hb x)
  · simp_rw [he]
    rw [integral_add (bd T).1 (bd' (-T)).1, add_mul]
    exact (norm_add_le ..).trans (add_le_add (bd T).2 (by simpa using (bd' (-T)).2))

end OAI.NumberTheory.Langlands
