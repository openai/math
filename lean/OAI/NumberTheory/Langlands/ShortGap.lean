module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ShortTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BetaOsc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResidualInversion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarPair
import OAI.NumberTheory.Langlands.Beta
import OAI.Analysis.Langlands.LaplaceDecay
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Short coefficients and the beta law

In particular, as the test support shrinks, scalar coefficients tend to infinity
after L² normalization (wave:gap). We give a direct proof from beta inversion,
rather than appeal to Stirling.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open Complex
open _root_.MeasureTheory Filter Set
open scoped Real ContDiff

lemma Inverts.integrable_sub {μ : Measure ℝ} [SFinite μ] {f g : ℝ → ℂ}
    (h : Inverts f g) (hm : HasLogOsc μ) :
    Integrable (fun x => f x - f 0) μ := by
  have hi : Integrable (fun y : ℝ × ℝ => (exp (-I*y.1*y.2)-1) * g y.1)
      (volume.prod μ) := by
    have cg := h.continuous
    refine (h.integrable_prod_min hm).mono' (by fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hm.pos] with y hy
    rw [norm_mul]
    gcongr
    simpa [abs_of_pos hy] using norm_exp_neg_I_sub_one y.1 y.2
  refine (hi.integral_prod_right.div_const (2*π)).congr (Eventually.of_forall fun x => ?_)
  simp_rw [sub_one_mul, ((h.inv x).sub h.zero).2]
  have hn : 2 * (π : ℝ) ≠ (0 : ℂ) := by exact_mod_cast (by positivity : 2*π ≠ 0)
  rw [← mul_sub, mul_div_cancel_left₀ _ hn]

variable {S : Set Nat.Primes}

lemma IsSparse.hasLogOsc (hs : IsSparse S) : HasLogOsc (betaMeasure S) :=
  ⟨betaMeasure_ae_pos S, hs.integrable_beta_id, hs.integral_beta_min_bound⟩

lemma archMeasure_univ_half : archMeasure (1/2) univ = ⊤ := by
  by_contra h
  have : IsFiniteMeasure (archMeasure (1/2)) := ⟨lt_top_iff_ne_top.mpr h⟩
  have hi := integrable_archMeasure_iff.mp (integrable_const (μ := archMeasure (1/2)) (1:ℝ))
  simp only [smul_eq_mul,mul_one] at hi
  have h' : IntegrableOn (fun x => x ^ (-1 : ℝ)) (Ioo (0:ℝ) 1) := by
    refine ((hi.mono_set Ioo_subset_Ioi_self).integrable.const_mul 4).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have ⟨hx,hx1⟩ := hx
    rw [Real.rpow_neg_one, Real.norm_of_nonneg (by positivity), inv_eq_one_div, archDensity, ← mul_div_assoc,
      div_le_div_iff₀ hx (archDen_pos hx), one_mul]
    calc
      _ ≤ 2*x := by linarith [Real.add_one_le_exp (-2*x)]
      _ ≤ _ := by
        gcongr
        linarith [Real.add_one_le_exp (-(1/2)*x)]
  exact lt_irrefl _ ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp h')

lemma betaMeasure_univ (S) : betaMeasure S univ = ⊤ := by
  simp [betaMeasure,archMeasure_univ_half, -one_div]

lemma IsSparse.exists_large_tail (hs : IsSparse S) (C : ℝ) :
    ∃ δ > 0, C ≤ (betaMeasure S).real (Ici δ) := by
  let K (n : ℕ) := Ici (1/((n : ℝ)+1))
  have km : Monotone K := fun i j hij => Ici_subset_Ici.mpr (by gcongr)
  have h : ENNReal.ofReal C < ⨆ n, betaMeasure S (K n) := by
    rw [← km.measure_iUnion]
    refine lt_of_lt_of_le (show ENNReal.ofReal C < betaMeasure S univ by simp [betaMeasure_univ]) ?_
    apply measure_mono_ae
    filter_upwards [betaMeasure_ae_pos S] with x hx _
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hx
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp h
  exact ⟨_, by positivity, (ENNReal.ofReal_le_iff_le_toReal
    (hs.betaMeasure_Ici_lt_top (by positivity)).ne).mp hn.le⟩

namespace ArithmeticIntersections

open Analysis.Langlands

variable {B : ℝ → ℝ}

lemma ShortTest.beta_integrable (h : ShortTest B) (hs : IsSparse S) :
    Integrable (fun x => shortCorr B 0 - shortCorr B x) (betaMeasure S) := by
  simpa using (h.inverts.integrable_sub hs.hasLogOsc).neg.re

variable {a : ℝ} {p : Nat.Primes × ℕ+ → ℂ} {μ : Measure ℝ} {r : ℝ → ℝ}

lemma ShortTest.beta_formula {b : ℝ → ℂ} (h : ShortTest B)
    (hp : IsSpectralPair S a p μ r) (hb : HasBetaVariation S b r) :
    shortCoeff μ a B = r 0 * shortCorr B 0 +
      2 * (∫ x, (shortCorr B 0 - shortCorr B x)*(b x).re ∂betaMeasure S) := by
  let q x := ((shortCorr B x : ℂ) - shortCorr B 0) * b x
  have eq := (inversion_of_variation hb.sparse hb.measurable hb.bound hb.eq h.inverts).2
  have conj_eq : ∀ x, ((shortCorr B (-x) : ℂ)-shortCorr B 0)*(starRingEnd ℂ) (b x)
      = (starRingEnd ℂ) (q x) := by simp [q,shortCorr_neg]
  simp_rw [conj_eq, integral_conj, ← ofReal_mul, integral_complex_ofReal] at eq
  have qi : Integrable q (betaMeasure S) :=
    (h.inverts.integrable_sub hb.sparse.hasLogOsc).mul_bdd hb.measurable.aestronglyMeasurable
      (Eventually.of_forall hb.bound)
  have eq' := congrArg re eq
  rw [h.formula hp, div_eq_iff (by positivity)]
  simp only [mul_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, sub_re, conj_re,
    mul_zero, sub_zero] at eq'
  have m := (integral_re qi).symm
  change (∫ x, q x ∂betaMeasure S).re = (∫ x, (q x).re ∂betaMeasure S) at m
  rw [eq', m]
  simp_rw [← neg_sub (shortCorr B _) (shortCorr B 0), neg_mul, integral_neg]
  simp [q]
  ring

lemma ScalarSpectrum.short_gap (h : ScalarSpectrum S μ) (hs : IsSparse S) (C : ℝ) :
    ∃ δ > 0, ∀ B, ShortTest B → shortCorr B 0 = 1 → Metric.diam (tsupport B) < δ →
      C ≤ shortCoeff μ 1 B := by
  obtain ⟨δ,hδ,hd⟩ := hs.exists_large_tail ((C - scalarResidual S 0)/2)
  refine ⟨δ,hδ, fun B hb hn hw => ?_⟩
  rw [hb.beta_formula (h.to_pair hs) (scalarResidual_variation hs), hn]
  simp only [Pi.one_apply, one_re, mul_one]
  refine (show C ≤ scalarResidual S 0 + 2 * (betaMeasure S).real (Ici δ) by linarith).trans ?_
  rw [← hn]
  gcongr
  rw [← setIntegral_one_eq_measureReal, ← integral_indicator measurableSet_Ici]
  apply integral_mono ((integrable_indicator_iff measurableSet_Ici).mpr
    (integrableOn_const (hs.betaMeasure_Ici_lt_top hδ).ne)) (hb.beta_integrable hs)
  intro x
  by_cases hx : x ∈ Ici δ
  · have e : shortCorr B x = 0 := by
      by_contra h
      exact hw.not_ge ((le_trans hx (le_abs_self x)).trans (hb.corr_span h))
    simp [hx,e,hn]
  · rw [indicator_of_notMem hx]
    exact sub_nonneg.mpr (hb.corr_le _)

lemma shortTest_of_smooth (hn : 0 ≤ B) (hd : ContDiff ℝ 1 B)
    (hk : HasCompactSupport B) (hw : Metric.diam (tsupport B) < Real.log 2) :
    ShortTest B where
  nonneg := hn
  measurable := hd.continuous.measurable
  compact := hk
  short := hw
  bdd := by
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hd.continuous
    exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩
  decay := by
    let f x := (B x : ℂ)
    have fd : ContDiff ℝ 1 f := ofRealCLM.contDiff.comp hd
    have fk : HasCompactSupport f := hk.comp_left (g := ofReal) ofReal_zero
    have fi : Integrable f := fd.continuous.integrable_of_hasCompactSupport fk
    have di : Integrable (deriv f) :=
      (fd.continuous_deriv le_rfl).integrable_of_hasCompactSupport fk.deriv
    refine ⟨(∫ x, ‖f x‖) + ∫ x, ‖deriv f x‖, fun t => ?_⟩
    rw [le_div_iff₀' (by positivity),add_mul,one_mul]
    refine add_le_add (norm_angFT_le f t) ?_
    simpa [angFT_deriv (fd.differentiable (by simp)) fi di t,norm_smul] using norm_angFT_le (deriv f) t

lemma exists_smooth_short {δ : ℝ} (hδ : 0 < δ) :
    ∃ B, ShortTest B ∧ shortCorr B 0 = 1 ∧ Metric.diam (tsupport B) < δ ∧
      ContDiff ℝ ∞ B := by
  obtain ⟨w,hw,h⟩ := exists_between (show 0 < min δ (Real.log 2)
    from lt_min hδ (Real.log_pos (by norm_num)))
  let f : ContDiffBump (0 : ℝ) := ⟨w/4,w/2,by linarith,by linarith⟩
  let z := ∫ x, f x * f x
  have hz : 0 < z :=
    integral_pos_of_integrable_nonneg_nonzero (f.continuous.mul f.continuous)
      ((f.continuous.mul f.continuous).integrable_of_hasCompactSupport
        f.hasCompactSupport.mul_right) (fun _ => mul_self_nonneg _) (x := 0) (by simp [f.eventuallyEq_one.self_of_nhds])
  let B x := f x / Real.sqrt z
  have hk : tsupport B ⊆ Metric.closedBall 0 (w/2) := by
    refine closure_mono ?_ |>.trans (le_of_eq f.tsupport_eq)
    intro x hx
    exact fun h => hx (by simp [B,h])
  have hd : ContDiff ℝ ∞ B := f.contDiff.div_const _
  have hw' : Metric.diam (tsupport B) ≤ w :=
    (Metric.diam_le_of_subset_closedBall (by positivity) hk).trans (by linarith)
  have hm := lt_min_iff.mp (hw'.trans_lt h)
  refine ⟨B, shortTest_of_smooth (fun _ => div_nonneg f.nonneg (by positivity))
    (hd.of_le (by simp)) ((isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) hk)
    hm.2, ?_, hm.1, hd⟩
  simp_rw [shortCorr, add_zero, B, div_mul_div_comm, Real.mul_self_sqrt hz.le, integral_div]
  exact div_self hz.ne'

lemma ScalarSpectrum.exists_positive_short (h : ScalarSpectrum S μ) (hs : IsSparse S) :
    ∃ B, ShortTest B ∧ 0 < shortCoeff μ 1 B := by
  obtain ⟨δ,hδ,h⟩ := h.short_gap hs 1
  obtain ⟨B,hb,hn,hw,-⟩ := exists_smooth_short hδ
  exact ⟨B,hb,zero_lt_one.trans_le (h B hb hn hw)⟩

end ArithmeticIntersections
end OAI.NumberTheory.Langlands
