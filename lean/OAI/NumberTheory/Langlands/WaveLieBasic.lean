module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveDefs
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveForm
import OAI.LieTheory.Langlands.Bump
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.CompactLieBasic
import OAI.NumberTheory.Langlands.Distribution
import OAI.LieTheory.Langlands.Ops
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Basic wave laws at Lie levels
-/

public section

namespace OAI.NumberTheory.Langlands

open LieTheory.Langlands

open Function Filter _root_.MeasureTheory TimeGroup
open scoped ComplexConjugate ContDiff Topology

namespace TimeGroup

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : TimeGroup G → E}

lemma cylSmooth_iff : CylSmooth f ↔ Smooth f :=
  cylSmooth_map_iff (.id G) surjective_id

lemma cylTest_iff : CylTest f ↔ IsGroupTest f :=
  cylTest_map_iff (.id G) surjective_id

end TimeGroup

namespace ArithmeticIntersections

private lemma deriv2_nonneg {f : ℝ → ℝ} (h : IsLocalMin f 0) (hc : Continuous f) :
    0 ≤ iteratedDeriv 2 f 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  by_contra! hn
  have h' := isLocalMax_of_deriv_deriv_neg hn h.deriv_eq_zero hc.continuousAt
  have e : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [h, h'] with x hx hy using le_antisymm hy hx
  rw [e.deriv.deriv.eq_of_nhds] at hn
  simp at hn

private lemma deriv2_zero {f g h : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hh0 : h 0 = 0) :
    iteratedDeriv 2 (f * g * h) 0 = 0 := by
  have hfg : ContDiff ℝ 2 (f * g) := hf.mul hg
  rw [iteratedDeriv_mul hfg.contDiffAt hh.contDiffAt]
  simp [Finset.sum_range_succ, hf0, hg0, hh0,
    deriv_mul ((hf.differentiable (by norm_num)) 0)
      ((hg.differentiable (by norm_num)) 0)]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G]

lemma LieWave.diff_nonneg (W : LieWave G) {f : TimeGroup G → ℝ}
    (hf : Smooth f) (hpos : ∀ z, 0 ≤ f z) (h1 : f 1 = 0) :
    0 ≤ W.diff f := by
  rw [W.diff_eq_iteratedDeriv hf]
  refine Finset.sum_nonneg fun i _ => deriv2_nonneg ?_ ?_
  · refine Eventually.of_forall fun t => ?_
    simp only [zero_smul, LieAlg.exp_zero, Prod.mk_one_one, h1]
    exact hpos _
  · exact hf.continuous.comp (continuous_const.prodMk
      (LieAlg.continuous_exp.comp (continuous_id.smul continuous_const)))

lemma LieWave.diff_mul3 (W : LieWave G) {f g h : TimeGroup G → ℂ}
    (hf : Smooth f) (hg : Smooth g) (hh : Smooth h)
    (hf1 : f 1 = 0) (hg1 : g 1 = 0) (hh1 : h 1 = 0) :
    W.diff (f * g * h) = 0 := by
  rw [W.diff_eq_iteratedDeriv (f := f * g * h) ((hf.mul hg).mul hh)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have aux {u : TimeGroup G → ℂ} (hu : Smooth u) :
      ContDiff ℝ 2 (fun t : ℝ => u (1, LieAlg.exp (t • W.X i))) := by
    have hv : Smooth (fun g => u (1, g)) :=
      hu.comp_hom (ContinuousMonoidHom.inr ..)
    have hd := hv 1
    simp only [one_mul] at hd
    exact (hd.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp
      (contDiff_id.smul contDiff_const)
  exact deriv2_zero (aux hf) (aux hg) (aux hh)
    (by simpa) (by simpa) (by simpa)

namespace IsWaveForm

open FundamentalCurve

variable {W : LieWave G}

lemma real_nonneg (h : IsWaveForm W) {f : TimeGroup G → ℝ}
    (hf : IsGroupTest f) (hpos : ∀ z, 0 ≤ f z) (h1 : f 1 = 0) :
    0 ≤ W.Lreal f := by
  let g := f + fun z => f z⁻¹
  have hg := hf.add hf.comp_inv
  have hp : ∀ z, 0 ≤ g z := fun z => add_nonneg (hpos z) (hpos _)
  have hg1 : g 1 = 0 := by simp [g, h1]
  have : 0 ≤ W.Lreal f + W.Lreal f := by
    nth_rw 2 [← h.Lreal_inv hf]
    rw [← h.Lreal_add hf hf.comp_inv, (h.decomp_real hg (by simp [add_comm]) hg1).2]
    exact add_nonneg (integral_nonneg hp) (W.diff_nonneg hg.smooth hp hg1)
  linarith

lemma re_nonneg (h : IsWaveForm W) {f : TimeGroup G → ℂ}
    (hf : IsGroupTest f) (hpos : ∀ z, 0 ≤ (f z).re) (h1 : (f 1).re = 0) :
    0 ≤ (W.L f).re := by
  have hp := h.real_nonneg (hf.re.const_smul (2 : ℝ))
    (fun z => mul_nonneg (by norm_num) (hpos _)) (by simp [h1])
  unfold LieWave.Lreal at hp
  have e : (fun z => ((2 * (f z).re : ℝ) : ℂ)) = f + fun z => conj (f z) :=
    funext fun z => (Complex.add_conj _).symm
  change 0 ≤ (W.L fun z => ((2 * (f z).re : ℝ) : ℂ)).re at hp
  rw [e, h.add hf hf.conj, h.real hf, Complex.add_re, Complex.conj_re] at hp
  linarith

variable [BorelSpace G]

lemma integrable_sq (h : IsWaveForm W) {f : TimeGroup G → ℂ}
    (hf : IsGroupTest f) (hf1 : f 1 = 0) :
    Integrable (fun z => ‖f z‖ ^ 2) W.Ω := by
  have hg : IsGroupTest (fun z => ‖f z‖ ^ 2) := by
    simpa only [Pi.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re] using (hf.mul_right hf.conj.smooth).re
  have hi := (h.decomp_real (hg.add hg.comp_inv)
    (by simp [add_comm]) (by simp [hf1])).1
  exact hi.mono_nonneg hg.continuous.aestronglyMeasurable
    (.of_forall fun z => sq_nonneg _)
    (.of_forall fun z => le_add_of_nonneg_right (sq_nonneg _))

lemma integrable_mul (h : IsWaveForm W) {f g : TimeGroup G → ℂ}
    (hf : IsGroupTest f) (hg : Smooth g) (hf1 : f 1 = 0) (hg1 : g 1 = 0) :
    Integrable (f * g) W.Ω := by
  obtain ⟨b, hb, hc, -, -, hb1⟩ :=
    exists_smooth_tsupport hf.hasCompactSupport univ_mem
  let k := (fun z => (b z : ℂ)) * g
  have hk : IsGroupTest k := (IsGroupTest.mk hb hc).ofReal.mul_right hg
  have e : f * g = f * k := by
    funext z
    by_cases hz : f z = 0
    · simp [hz]
    have hbz : b z = 1 := subset_of_mem_nhdsSet hb1 (subset_tsupport f hz)
    simp [k, hbz]
  rw [e]
  refine ((h.integrable_sq hf hf1).add (h.integrable_sq hk (by simp [k, hg1]))).mono'
    (hf.mul_right hk.smooth).continuous.aestronglyMeasurable (.of_forall fun z => ?_)
  simp only [Pi.mul_apply, norm_mul, Pi.add_apply]
  nlinarith [sq_nonneg (‖f z‖ - ‖k z‖)]

theorem wave_basic (h : IsWaveForm W) : Wave.Basic W.L W.Ω where
  add hf hg := h.add (cylTest_iff.mp hf) (cylTest_iff.mp hg)
  smul c _ hf := h.smul c (cylTest_iff.mp hf)
  real hf := h.real (cylTest_iff.mp hf)
  central a _ hf := h.central a (cylTest_iff.mp hf)
  inversion hf := h.inv (cylTest_iff.mp hf)
  finite := h.finiteOffOne
  map_inv := h.inv_Ω
  map_conj := h.central_Ω
  eq_integral hf := h.off (cylTest_iff.mp hf)
  integrable hf hs h1 := (h.decomp (cylTest_iff.mp hf) hs h1).1
  integrable_prod hf hg := h.integrable_mul (cylTest_iff.mp hf) (cylSmooth_iff.mp hg)
  eq_integral_prod := by
    simp only [cylTest_iff, cylSmooth_iff]
    intro f g k hf hg hk hf1 hg1 hk1
    have hfg := hf.mul_right hg
    have hi := h.integrable_mul hfg hk (by simp [hf1]) hk1
    rw [h.decomp_of_integrable (hfg.mul_right hk) (by simp [hf1]) hi,
      W.diff_mul3 hf.smooth hg hk hf1 hg1 hk1, add_zero]
    rfl

end IsWaveForm
end ArithmeticIntersections
end OAI.NumberTheory.Langlands
