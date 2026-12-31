module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Pen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.RawInk

/-!
# Gaussian quantization estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ProbabilityTheory MeasureTheory Real
variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {F G : Score L}

lemma Mist.l2 (h : Mist F) : F.L2 := by
  rw [Score.L2, h]
  exact (memLp_id_gaussianReal' 2 (by simp)).integrable_sq

namespace Pen

open Probability.Langlands

variable (p : Pen)

lemma marked_mean (h : Mist F) : (F.map _ p.mono).mean = 0 := by
  rw [(F.realizes.map _ _).mean, F.law_grid]
  have hμ : F.law.map (fun x => -x) = F.law := by rw [h, gaussianReal_map_neg, neg_zero]
  have h' : (∫ x, p.mark x ∂F.law.map (fun x => -x)) = -∫ x, p.mark x ∂F.law := by
    rw [integral_map (by fun_prop) p.mono.measurable.aestronglyMeasurable]
    simp_rw [odd, integral_neg]
  rw [hμ] at h'
  linarith

private lemma mg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {y : Ω → ℝ} {v : ℝ} (h : HasLaw y (gaussianReal 0 (v^2).toNNReal) μ) (a : ℝ) :
    (∫ x, exp (a*y x) ∂μ) = exp (v^2 * a^2 / 2) ∧ Integrable (fun x => exp (a*y x)) μ := by
  have := mgf_gaussianReal h a
  rw [mgf, coe_toNNReal _ (sq_nonneg _), zero_mul, zero_add] at this
  refine ⟨this, ?_⟩
  by_contra hh
  exact (exp_pos _).ne ((integral_undef hh).symm.trans this)

lemma d2_marked (h : Mist F) {a : ℝ} (ha : 0 < a)
    (hc : radius F ^ 2 * a ≤ p.cap) :
    F.d2 (F.map _ p.mono) ≤ p.mesh + (4/a)*exp (-a*p.cap/4) := by
  rw [F.realizes.d2 (F.realizes.map ..), F.law_grid]
  have hp := p.fine
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hy : F.law.map (fun x => x) = gaussianReal 0 (radius F ^ 2).toNNReal := by
    simpa [Mist] using h
  obtain ⟨h1,h2⟩ := mg ⟨by fun_prop, hy⟩ a
  obtain ⟨h3,h4⟩ := mg ⟨by fun_prop, hy⟩ (-a)
  have hk : Integrable (fun x => exp (a*x) + exp (-a*x)) F.law := h2.add h4
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) _
    (ae_of_all _ (fun x => p.mark_gap x ha)))
  · rw [integral_add (integrable_const _) (hk.const_mul _), integral_const,
        integral_const_mul, integral_add h2 h4, h1, h3, neg_sq]
    have : IsProbabilityMeasure F.law := by rw [h]; infer_instance
    simp only [probReal_univ, one_smul]
    have hb : exp (-a*p.cap) * exp (radius F ^ 2 * a^2 / 2) ≤
        exp (-a*p.cap/4)^2 := by
      rw [← exp_add, ← exp_nat_mul, exp_le_exp]
      push_cast
      linarith [mul_le_mul_of_nonneg_right hc ha.le]
    have hp' : 0 ≤ p.mesh * (4/a*exp (-a*p.cap/4)) := by positivity
    have hz := mul_le_mul_of_nonneg_left hb (sq_nonneg (4/a))
    linear_combination hz + 2 * hp'
  · exact (integrable_const _).add (hk.const_mul _)

lemma call_marked {v a t : ℝ}
    (h : F.diffLaw G = gaussianReal 0 (v^2).toNNReal)
    (ha : 1 ≤ a) (ht : 4*p.mesh ≤ t) (hv : v^2 * a ≤ t/2) :
    callPayoff ((F.map _ p.mono).diffLaw (G.map _ p.mono)) t ≤ exp (-a*t/4) := by
  have hf := F.realizes_fst G
  have hg := F.realizes_snd G
  rw [hf.diffLaw hg] at h
  obtain ⟨eqn,ih⟩ := mg ⟨by fun_prop, h⟩ a
  have hm := p.mono.measurable
  rw [callPayoff, (hf.map ..).diffLaw (hg.map ..), integral_map (by fun_prop) (by fun_prop)]
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _ => le_max_right ..))
    (ih.const_mul (exp (-a*t/2))) (ae_of_all _ (fun x => p.mark_call _ _ ha ht))).trans ?_
  rw [integral_const_mul, eqn, ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hv (show 0 ≤ a by linarith)]

lemma add_marked (h : F + G = 0) : F.map _ p.mono + G.map _ p.mono = 0 := by
  have hf := F.realizes_fst G
  have hg := F.realizes_snd G
  rw [((hf.map ..).add (hg.map ..)).eq_iff (F.pairGrid G).realizes_zero]
  filter_upwards [((hf.add hg).eq_iff (F.pairGrid G).realizes_zero).mp h] with x hx
  rw [show x.2 = -x.1 by linarith, p.odd]
  ring

lemma capped_marked : (F.map _ p.mono).InRange (-p.cap) p.cap := by
  rw [(F.realizes.map ..).inRange_iff]
  exact ae_of_all _ fun _ => p.clamp_mem _
end Pen
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
