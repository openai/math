module

import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.API
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling

open MeasureTheory Filter Set
open scoped Topology FourierTransform NNReal ENNReal ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S T : ℝ}
variable {ι : Type*} {w : ι → ℝ → ℝ≥0} {ν : ι → Measure ℝ}

section
variable {f g : ℝ → E}

omit [NormedSpace ℂ E] in
lemma Inside.mono (h : Inside S f) (hST : S ≤ T) : Inside T f :=
  fun x hx => h x (hST.trans_lt hx)

omit [NormedSpace ℂ E] in
lemma Inside.compact (h : Inside T f) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T)) fun x hx =>
    abs_le.mp (le_of_not_gt fun h' => hx (h x h'))

omit [NormedSpace ℂ E] in
lemma Inside.int (h : Inside T f) (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport h.compact

/-- Fourier transform in exponential notation. -/
def e (t : ℝ) : ℂ := Real.fourierChar t

@[simp] lemma norm_e (x : ℝ) : ‖e x‖ = 1 := Circle.norm_coe _

@[simp] lemma e_add (x y : ℝ) : e (x+y) = e x * e y := by simp [e, AddChar.map_add_eq_mul]

@[simp] lemma e_zero : e 0 = 1 := by simp [e]

@[continuity, fun_prop]
lemma continuous_e : Continuous e :=
  continuous_subtype_val.comp Real.continuous_fourierChar

lemma fourier_eq (f : ℝ → E) (t : ℝ) :
    𝓕 f t = ∫ x, e (-(x*t)) • f x := Real.fourier_real_eq ..

lemma continuous_fourier (h : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h

lemma norm_fourier_le (f : ℝ → E) (t : ℝ) : ‖𝓕 f t‖ ≤ ∫ x, ‖f x‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm ..

lemma fourier_int (h : Integrable f) (t : ℝ) :
    Integrable (fun x => e (-(x*t)) • f x) :=
  h.bdd_smul 1 (by fun_prop) (Eventually.of_forall fun x => (norm_e _).le)

lemma fourier_sub (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    𝓕 (fun x => f x - g x) t = 𝓕 f t - 𝓕 g t := by
  simp only [fourier_eq, smul_sub, integral_sub (fourier_int hf _) (fourier_int hg _)]

lemma fourier_const_smul (f : ℝ → E) (c : ℂ) (t : ℝ) :
    𝓕 (fun x => c • f x) t = c • 𝓕 f t := by
  simp only [fourier_eq]
  simp_rw [smul_comm _ c, integral_smul]

lemma fourier_modulate (f : ℝ → E) (r t : ℝ) :
    𝓕 (fun x => e (x*r) • f x) t = 𝓕 f (t-r) := by
  simp only [fourier_eq, smul_smul, ← e_add]
  simp_rw [mul_sub, neg_sub, sub_eq_add_neg, add_comm (-( _ *t))]

lemma fourier_translate (f : ℝ → E) (r t : ℝ) :
    𝓕 (fun x => f (x+r)) t = e (r*t) • 𝓕 f t := by
  simp only [fourier_eq, ← integral_smul, smul_smul, ← e_add]
  conv_rhs => rw [← integral_add_right_eq_self _ r]
  congr; ext x; rw [show r*t + -((x+r)*t) = -(x*t) by ring]

lemma Band.mono (hf : Band S f) (h : S ≤ T) : Band T f := by
  obtain ⟨F,hc,hs,rfl⟩ := hf
  exact ⟨F,hc,hs.mono h,rfl⟩

lemma Band.cont (hf : Band T f) : Continuous f := by
  obtain ⟨F,hc,hs,rfl⟩ := hf
  exact continuous_fourier (hs.int hc)

lemma Band.bdd (hf : Band T f) : BddAbove (range (fun u => ‖f u‖)) := by
  obtain ⟨F,hc,hs,rfl⟩ := hf
  exact ⟨_, forall_mem_range.mpr (norm_fourier_le F)⟩

lemma Band.sub (hf : Band T f) (hg : Band T g) : Band T (fun u => f u - g u) := by
  obtain ⟨F,hc,hs,rfl⟩ := hf
  obtain ⟨G,hc',hs',rfl⟩ := hg
  exact ⟨_, hc.sub hc', fun x hx => by simp [hs x hx, hs' x hx],
    funext (fourier_sub (hs.int hc) (hs'.int hc'))⟩

lemma Band.const_smul (hf : Band T f) (c : ℂ) : Band T (fun u => c • f u) := by
  obtain ⟨F,hc,hs,rfl⟩ := hf
  exact ⟨_, hc.const_smul c, fun x hx => by simp [hs x hx], funext (fourier_const_smul _ _)⟩

lemma Band.translate (hf : Band T f) (r : ℝ) : Band T (fun u => f (u-r)) := by
  obtain ⟨F,hc,hs,rfl⟩ := hf
  exact ⟨_, by fun_prop, fun x hx => by simp [hs x hx], funext (fourier_modulate _ _)⟩

lemma Band.modulate (hf : Band T f) (r : ℝ) : Band (T+|r|) (fun u => e (r*u) • f u) := by
  obtain ⟨F,hc,hs,rfl⟩ := hf
  refine ⟨_, by fun_prop, ?_, funext (fourier_translate _ _)⟩
  intro x hx
  apply hs
  have := abs_sub (x+r) r
  rw [add_sub_cancel_right] at this
  linarith

def conv (g : ℝ → ℂ) (f : ℝ → E) : ℝ → E :=
  convolution g f (ContinuousLinearMap.lsmul ℂ ℂ)

lemma conv_eq (g : ℝ → ℂ) (f : ℝ → E) (x : ℝ) : conv g f x = ∫ y, g y • f (x-y) := rfl

lemma fourier_conv [CompleteSpace E] {g : ℝ → ℂ} (hg : Integrable g)
    (hf : Integrable f) (t : ℝ) : 𝓕 (conv g f) t = 𝓕 g t • 𝓕 f t :=
  Real.fourier_smul_convolution_eq hg hf t

lemma Inside.conv {g : ℝ → ℂ} (hg : Inside S g) (hf : Inside T f) :
    Inside (S+T) (Sampling.conv g f) := by
  intro x hx
  rw [conv_eq]
  refine Eq.trans ?_ (show (∫ _ : ℝ, (0:E)) = 0 from integral_zero ..)
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : S < |y|
  · rw [hg y h, zero_smul]
  · have : T < |x-y| := by
      have := abs_add_le (x-y) y
      rw [sub_add_cancel] at this
      linarith
    rw [hf _ this, smul_zero]

lemma Band.smul [CompleteSpace E] {g : ℝ → ℂ} (hg : Band S g) (hf : Band T f) :
    Band (S+T) (fun u => g u • f u) := by
  obtain ⟨F,hc,hs,rfl⟩ := hf
  obtain ⟨G,hc',hs',rfl⟩ := hg
  refine ⟨_, ?_, hs'.conv hs, funext (fourier_conv (hs'.int hc') (hs.int hc))⟩
  exact hs.compact.continuous_convolution_right _ hc'.locallyIntegrable hc

structure Test (f : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

section
variable {h : ℝ → ℂ}

lemma Test.cont (hh : Test h) : Continuous h := hh.smooth.continuous

lemma Test.int (hh : Test h) : Integrable h :=
  hh.cont.integrable_of_hasCompactSupport hh.compact

lemma Test.int_fourier (hh : Test h) : Integrable (𝓕 h) := by
  let φ := hh.compact.toSchwartzMap hh.smooth
  change Integrable (𝓕 (φ : ℝ → ℂ))
  rw [← SchwartzMap.fourier_coe]
  exact SchwartzMap.integrable _

lemma Test.moment (hh : Test h) : Integrable (fun u => (1+‖u‖) * ‖𝓕 h u‖) := by
  simp_rw [add_mul, one_mul]
  refine hh.int_fourier.norm.add ?_
  let φ := hh.compact.toSchwartzMap hh.smooth
  change Integrable (fun u => ‖u‖ * ‖𝓕 (φ : ℝ → ℂ) u‖)
  rw [← SchwartzMap.fourier_coe]
  have hv := (𝓕 φ).integrable_pow_mul volume 1
  simpa only [pow_one] using hv

lemma exists_unit : ∃ h, Test h ∧ Inside 1 h ∧ (∫ x, h x) = 1 := by
  let f : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let g (x) : ℂ := f.normed volume x
  have hg : Inside 1 g := by
    intro x hx
    have : x ∉ Function.support (f.normed volume) := by
      rw [ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
      exact not_lt_of_gt hx
    simp [g, Function.notMem_support.mp this]
  exact ⟨g, ⟨Complex.ofRealCLM.contDiff.comp f.contDiff_normed, hg.compact⟩, hg,
    by simp [g, integral_complex_ofReal, f.integral_normed]⟩

lemma exists_flat (T : ℝ) : ∃ h, Test h ∧ ∀ x, |x| ≤ T → h x = 1 := by
  let f : ContDiffBump (0:ℝ) := ⟨|T|+1, |T|+2, by positivity, by linarith⟩
  refine ⟨_, ⟨Complex.ofRealCLM.contDiff.comp f.contDiff, f.hasCompactSupport.comp_left Complex.ofReal_zero⟩, ?_⟩
  intro x hx
  have : x ∈ Metric.closedBall 0 f.rIn := by
    simpa [f] using show |x| ≤ |T| + 1 by linarith [le_abs_self T]
  simp [f.one_of_mem_closedBall this]

end
end

lemma translate_l1 {ψ : ℝ → ℂ} (hc : Continuous ψ) (h : Integrable ψ) :
    Tendsto (fun r => ∫ x, ‖ψ (x+r) - ψ x‖) (𝓝 0) (𝓝 0) := by
  have ht : Tendsto (fun r => ∫ x, ‖ψ (x+r) - ψ x‖ - ‖ψ (x+r)‖) (𝓝 0)
      (𝓝 (∫ x, -‖ψ x‖)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖ψ x‖)
      (.of_forall fun _ => by fun_prop)
      (.of_forall fun r => .of_forall fun x => ?_) h.norm
    · filter_upwards with x
      simpa using (show Continuous (fun r => ‖ψ (x+r) - ψ x‖ - ‖ψ (x+r)‖) by fun_prop).tendsto 0
    · simpa using abs_norm_sub_norm_le (ψ (x+r) - ψ x) (ψ (x+r))
  rw [integral_neg] at ht
  have hv := ht.add_const (∫ x, ‖ψ x‖)
  rw [neg_add_cancel] at hv
  refine hv.congr (fun r => ?_)
  have h' := h.comp_add_right r
  erw [integral_sub ((h'.sub h).norm) h'.norm, integral_add_right_eq_self (fun x => ‖ψ x‖),
    sub_add_cancel]
  rfl


variable {F : ℝ → E} {g : ℝ → ℂ}

lemma Test.invert (hg : Test g) (x : ℝ) :
    (∫ u, e (x*u) * 𝓕 g u) = g x := by
  have h := congrFun (hg.cont.fourierInv_fourier_eq hg.int hg.int_fourier) x
  rw [Real.fourierInv_eq_fourier_neg, fourier_eq] at h
  simpa only [mul_neg, neg_neg, smul_eq_mul, mul_comm _ x] using h

lemma Test.fourier_mul [CompleteSpace E] (hg : Test g)
    (hc : Continuous F) (hi : Integrable F) (t : ℝ) :
    𝓕 (fun x => g x • F x) t = ∫ u, 𝓕 g (t-u) • 𝓕 F u := by
  rw [← integral_sub_left_eq_self (μ := volume) (fun u => 𝓕 g (t-u) • 𝓕 F u) t]
  simp only [sub_sub_cancel, fourier_eq (f := F), ← integral_smul, smul_smul]
  rw [integral_integral_swap, fourier_eq (f := fun x => g x • F x)]
  · congr 1
    ext x
    rw [smul_smul, ← hg.invert x, ← integral_const_mul, ← integral_smul_const]
    apply integral_congr_ae
    filter_upwards with u
    rw [← mul_assoc, ← e_add, show -(x*t) + x*u = -(x*(t-u)) by ring, mul_comm _ (𝓕 g _)]
  · refine (hg.int_fourier.norm.mul_prod hi.norm).mono' ?_ ?_
    · have := continuous_fourier hg.int
      fun_prop
    · filter_upwards with z
      simp [Function.uncurry, norm_smul]

lemma Band.reproduce [CompleteSpace E] {f : ℝ → E} (hf : Band T f) (hg : Test g)
    (h1 : ∀ x, |x| ≤ T → g x = 1) (t : ℝ) :
    f t = ∫ u, 𝓕 g (t-u) • f u := by
  obtain ⟨F,hc,hs,rfl⟩ := hf
  rw [← hg.fourier_mul hc (hs.int hc)]
  have : (fun x => g x • F x) = F := by
    ext x
    rcases le_or_gt |x| T with h|h
    · rw [h1 x h, one_smul]
    · rw [hs x h, smul_zero]
  rw [this]

/-- All band functions have a uniform slow-variation radius relative to their sup. -/
lemma slow (T : ℝ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {f : ℝ → E}, Band T f → ∀ B, (∀ u, ‖f u‖ ≤ B) →
        ∀ t t', |t'-t| < δ → ‖f t' - f t‖ ≤ B/4 := by
  obtain ⟨g,hg,h1⟩ := exists_flat T
  have ht := translate_l1 (continuous_fourier hg.int) hg.int_fourier
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)))
  refine ⟨δ,hδ,?_⟩
  intro E _ _ _ f hf B hb t t' ht'
  have hb' := (norm_nonneg _).trans (hb 0)
  have hi (s : ℝ) := hg.int_fourier.comp_sub_left s

  have hi' (s : ℝ) : Integrable (fun u => 𝓕 g (s-u) • f u) := by
    refine (((hi s).norm.mul_const B).mono' ?_ (.of_forall fun u => ?_))
    · exact (hi s).aestronglyMeasurable.smul hf.cont.aestronglyMeasurable
    · rw [norm_smul]; gcongr; apply hb
  rw [hf.reproduce hg h1 t', hf.reproduce hg h1 t, ← integral_sub (hi' _) (hi' _)]
  refine (norm_integral_le_of_norm_le (((hi t').sub (hi t)).norm.mul_const B) ?_).trans ?_
  · filter_upwards with u
    rw [← sub_smul, norm_smul]; exact mul_le_mul_of_nonneg_left (hb u) (norm_nonneg _)
  · simp only [Pi.sub_apply]
    rw [integral_mul_const, ← integral_sub_left_eq_self (μ := volume)
      (fun u => ‖𝓕 g (t'-u) - 𝓕 g (t-u)‖) t]
    simp_rw [show ∀ x, t'-(t-x) = x+(t'-t) by intro;ring, sub_sub_cancel]
    rw [show B/4 = (1/4)*B by ring]
    exact mul_le_mul_of_nonneg_right (h (by simpa using ht')).le hb'

lemma kernel_bound {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {K H a b G : ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    (hk : Measurable K) (hh : Measurable H) (ha : Measurable a) (hb : Measurable b)
    (bound : ∀ u, (∫⁻ t, b t * K (t-u) ∂μ) ≤ C * a u)
    (hg : ∀ t, G t ≤ ∫⁻ u, K (t-u) * H u ∂ν) :
    (∫⁻ t, b t * G t ∂μ) ≤ C * ∫⁻ u, a u * H u ∂ν := by
  calc
    _ ≤ ∫⁻ t, (∫⁻ u, (b t * K (t-u)) * H u ∂ν) ∂μ := lintegral_mono fun t => by
      simp_rw [mul_assoc]
      rw [lintegral_const_mul _ (by fun_prop)]
      gcongr; apply hg
    _ ≤ _ := by
      rw [lintegral_lintegral_swap, ← lintegral_const_mul _ (by fun_prop)]
      · refine lintegral_mono fun u => ?_
        rw [lintegral_mul_const _ (by fun_prop), ← mul_assoc]
        gcongr; apply bound
      · exact (show Measurable (fun p : ℝ × ℝ => b p.1 * K (p.1-p.2) * H p.2)
          by fun_prop).aemeasurable

lemma Moderate.K_bound (hw : Moderate w) {φ : ℝ → ℂ}
    (hm : Integrable (fun u => (1+‖u‖) * ‖φ u‖)) :
    ∃ C : ℝ≥0, ∀ i u, (∫⁻ t, (w i t : ℝ≥0∞) * ‖φ (t-u)‖ₑ) ≤ C * (w i u : ℝ≥0∞) := by
  obtain ⟨B,hB⟩ := hw.growth
  let M := ∫⁻ t, ‖(1+‖t‖) * ‖φ t‖‖ₑ
  have hM : M < ⊤ := hm.hasFiniteIntegral
  refine ⟨B*M.toNNReal, fun i u => ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hM.ne, mul_right_comm]
  unfold M
  rw [← lintegral_const_mul' _ _ (by finiteness),
      ← lintegral_sub_right_eq_self (fun t => (B:ℝ≥0∞) * w i u * ‖(1+‖t‖)*‖φ t‖‖ₑ) u]
  refine lintegral_mono fun t => ?_
  have h' : ‖(1+‖t-u‖)‖ₑ = ↑(1 + ‖t-u‖₊ : ℝ≥0) := by
    rw [Real.enorm_of_nonneg (by positivity), ← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [enorm_mul, enorm_norm, h', ← mul_assoc, mul_right_comm _ (w i u : ℝ≥0∞)]
  gcongr
  simpa only [ENNReal.coe_mul] using ENNReal.coe_le_coe.mpr (hB i t u)

lemma Moderate.mul (hw : Moderate w) (T : ℝ) (hg : ContDiff ℝ ∞ g) :
    ∃ C : ℝ≥0, ∀ (i : ι) {E : Type} [NormedAddCommGroup E]
      [NormedSpace ℂ E] [CompleteSpace E] {F : ℝ → E},
      Continuous F → Inside T F →
      weightNorm (w i) (𝓕 (fun x => g x • F x)) ≤ C * weightNorm (w i) (𝓕 F) := by
  obtain ⟨a,ha,h1⟩ := exists_flat T
  let k (x) := a x * g x
  have hk : Test k := ⟨ha.smooth.mul hg, ha.compact.mul_right⟩
  obtain ⟨C,hC⟩ := hw.K_bound hk.moment
  refine ⟨C,?_⟩
  intro i E _ _ _ F hc hs
  apply kernel_bound (continuous_fourier hk.int).enorm.measurable
    (continuous_fourier (hs.int hc)).enorm.measurable
    (hw.meas i).coe_nnreal_ennreal (hw.meas i).coe_nnreal_ennreal (hC i)
  intro t
  have : (fun x => g x • F x) = (fun x => k x • F x) := by
    ext x
    rcases le_or_gt |x| T with h|h
    · simp [k, h1 x h]
    · simp [hs x h]
  rw [this, hk.fourier_mul hc (hs.int hc)]
  simpa only [enorm_smul] using enorm_integral_le_lintegral_enorm
    (μ := volume) (fun u => 𝓕 k (t-u) • 𝓕 F u)
