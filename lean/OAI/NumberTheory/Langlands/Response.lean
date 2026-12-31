module

public import OAI.NumberTheory.Langlands.ExplicitData.Witness
public import OAI.NumberTheory.Langlands.Explicit.Split
public import OAI.NumberTheory.Langlands.Explicit.Test
import OAI.NumberTheory.Langlands.HalfInversion
import OAI.NumberTheory.Langlands.InvertsTest
import OAI.NumberTheory.Langlands.ExplicitBasic
import OAI.Analysis.Langlands.FourierBasic
import OAI.Analysis.Langlands.AngularFourierInversion

/-!
# Transform of the explicit formula response

We smooth by translating a test, then use vertical inversion to identify the
Laplace transform. The result splits with the predicted residues.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Langlands

open Complex Filter Set MeasureTheory
open scoped Real Topology ComplexConjugate

namespace OAI.NumberTheory.Langlands.Explicit

/-- Inversion data on vertical lines sufficiently far right. -/
def VerticalPair (H : ℝ → ℂ) (g : ℂ → ℂ) : Prop :=
  ∀ᶠ σ : ℝ in atTop, let B := fun t : ℝ ↦ g (σ + I*t)
    Continuous B ∧ Integrable B ∧ ∀ y, angFT B y = 2 * π * damp σ H y

namespace VerticalPair

variable {H : ℝ → ℂ} {g : ℂ → ℂ} (h : VerticalPair H g)
include h

lemma continuous : Continuous H := by
  obtain ⟨σ,-,-,e⟩ := h.exists
  let B := fun t : ℝ ↦ g (σ + I*t)
  have he : H = fun y ↦ angFT B y / (2 * π * exp (-σ*y)) := by
    ext y
    rw [show angFT B y = _ from e y, damp]
    field_simp
  rw [he]
  exact (continuous_angFT _).div (by fun_prop) (fun _ ↦
    mul_ne_zero (by exact_mod_cast (by positivity : (2:ℝ)*π ≠ 0)) (exp_ne_zero _))

lemma laplaceIntegrable (hv : ∀ᶠ y in atBot, H y = 0) :
    ∀ᶠ σ : ℝ in atTop, LaplaceIntegrable H (-σ) := by
  obtain ⟨σ,-,-,e⟩ := h.exists
  let B := fun t : ℝ ↦ g (σ + I*t)
  have hb : HalfBound (damp σ H) := by
    refine ⟨(Measurable.mul (by fun_prop) h.continuous.measurable),
      ⟨(∫ t, ‖B t‖) / (2*π), fun y ↦ ?_⟩,
      hv.mono fun y hy ↦ by simp [damp,hy]⟩
    rw [le_div_iff₀' (by positivity)]
    have := norm_angFT_le B y
    rw [show angFT B y = _ from e y] at this
    simpa [abs_of_pos Real.pi_pos] using this
  filter_upwards [eventually_gt_atTop σ] with a ha
  have hi := hb.laplaceIntegrable (z := σ - (a:ℂ)) (by simpa)
  change LaplaceIntegrable (fun y ↦ exp (-σ*y) • H y) _ at hi
  rwa [laplaceIntegrable_exp_smul, show (σ:ℂ)-a+-σ = -a by ring] at hi

lemma right (hv : ∀ᶠ y in atBot, H y = 0) :
    ∀ᶠ z in comap re atTop, LaplaceIntegrable H (-z) ∧ laplace H (-z) = g z := by
  have ht : Tendsto re (comap re atTop) atTop := tendsto_comap
  filter_upwards [ht.eventually h, ht.eventually (h.laplaceIntegrable hv)] with z hz hi
  let B := fun t : ℝ ↦ g (z.re + I*t)
  obtain ⟨hd,hB,e⟩ := hz
  refine ⟨hi.of_re_eq (by simp), ?_⟩
  have hj : Integrable (angFT B) := by
    rw [show angFT B = _ from funext e]
    exact hi.integrable.const_mul _
  have inv := angFT_inversion hB hj (hd.continuousAt (x := z.im))
  have L : angFT (damp z.re H) (-z.im) = laplace H (-z) := by
    refine (laplace_exp_smul H _ _).trans (congrArg (laplace H) ?_)
    apply Complex.ext <;> simp
  rw [funext e, angFT_const_mul, L, mul_comm I, re_add_im, real_smul,
    ofReal_mul, ofReal_ofNat] at inv
  exact mul_left_cancel₀ (by exact_mod_cast (by positivity : (2:ℝ)*π ≠ 0)) inv

end VerticalPair
end OAI.NumberTheory.Langlands.Explicit

namespace OAI.NumberTheory.Langlands

lemma analyticAt_digammaℝ {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ digammaℝ z := by
  have hn := Gammaℝ_ne_zero_of_re_pos hz
  have hg : AnalyticAt ℂ Gammaℝ z := by
    rw [← inv_inv Gammaℝ]
    exact (differentiable_Gammaℝ_inv.analyticAt z).inv (inv_ne_zero hn)
  exact hg.deriv.div hg hn

namespace ExplicitData

open Explicit

variable (D : ExplicitData) {f : ℝ → ℂ}

lemma continuous_logLaw_line (σ : ℂ) (hs : Summable (D.primeExp σ))
    (ha : ∀ μ ∈ D.pos + D.neg, 0 < (1/2+(μ+σ)).re) :
    Continuous (fun t : ℝ ↦ D.logLaw (σ+I*t)) := by
  have h1 : Continuous fun t : ℝ ↦ ∑' m, D.primeExp (σ+I*t) m := by
    simp_rw [primeExp_add_I_mul]
    exact continuous_tsum (fun _ ↦ by fun_prop) hs.norm (by simp [norm_exp])
  have h2 (s : Multiset ℂ) (h : ∀ μ ∈ s, 0 < (1/2+(μ+σ)).re) :
      Continuous fun t : ℝ ↦ (s.map fun μ ↦ digammaℝ (1/2+(σ+I*t)+μ)).sum := by
    induction s using Multiset.induction_on with
    | empty => simp; exact continuous_const
    | @cons μ s ih =>
      simp only [Multiset.mem_cons, forall_eq_or_imp] at h
      simp only [Multiset.map_cons,Multiset.sum_cons]
      refine Continuous.add (continuous_iff_continuousAt.mpr fun t ↦ ?_) (ih h.2)
      exact (analyticAt_digammaℝ (by simpa [add_assoc,add_comm,add_left_comm] using h.1)
        ).continuousAt.comp (by fun_prop)
  simp only [Multiset.mem_add, or_imp, forall_and] at ha
  exact (h1.sub continuous_const).sub ((h2 _ ha.1).sub (h2 _ ha.2))

/-- Positive-half response on sliding a fixed test. -/
def response (f : ℝ → ℂ) (y : ℝ) : ℂ := D.half (slide f y)

lemma response_vanishes (hf : Test f) : ∀ᶠ y in atBot, D.response f y = 0 := by
  obtain ⟨b,hb⟩ := hf.compact.bddAbove
  filter_upwards [eventually_lt_atBot (-b)] with y hy
  refine (D.half_congr (g := 0) fun x hx ↦ ?_).trans D.half_zero
  change f (x-y) = 0
  exact image_eq_zero_of_notMem_tsupport (show x-y ∉ tsupport f from
    fun h ↦ (show b < x-y by linarith).not_ge (hb h))

lemma halfInv_test (σ : ℂ) (hs : Summable (D.primeExp σ))
    (ha : ∀ μ ∈ D.pos + D.neg, 0 < (1/2+(μ+σ)).re) (hf : Test f) :
    Integrable (fun t : ℝ ↦ D.logLaw (σ+I*t) * laplace f (σ+I*t)) ∧
      (∫ t : ℝ, D.logLaw (σ+I*t) * laplace f (σ+I*t)) = 2 * π * D.half f := by
  have inv : Inverts (fun x ↦ exp (σ*x) * f x) (fun t ↦ laplace f (σ+I*t)) := by
    have h := inverts_test (ContDiff.mul ((contDiff_const.mul
      ofRealCLM.contDiff).cexp) hf.smooth :
      ContDiff ℝ _ (fun x : ℝ ↦ exp (σ*x) • f x)) hf.compact.mul_left
    have he : (fun t : ℝ ↦ laplace f (σ+I*t)) =
        angFT (fun x : ℝ ↦ exp (σ*x) • f x) := by
      ext; rw [angFT,laplace_exp_smul,add_comm]
    rw [he]
    exact h
  exact D.halfInversion inv hs ha (fun μ _ ↦
    (isTraceTest_of_smooth hf.smooth hf.compact).archIntegrable μ)

variable {D} {g r : ℂ → ℂ}

lemma Witness.vertical (hg : D.Witness g) (hf : Test f) :
    VerticalPair (D.response f) (fun z ↦ g z * laplace f z) := by
  have ha (s : Multiset ℂ) : ∀ᶠ σ : ℝ in atTop, ∀ μ ∈ s, 0 < (1/2+(μ+(σ:ℂ))).re := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons μ s ih =>
      simp only [Multiset.mem_cons, forall_eq_or_imp]
      exact ((eventually_ge_atTop (-μ.re)).mono fun σ h ↦ by simp; linarith).and ih
  obtain ⟨s,hs,h⟩ := hg.right
  unfold VerticalPair
  filter_upwards [ha (D.pos+D.neg),hs] with σ ha hσ
  have sum := (h (show (σ:ℂ) ∈ re ⁻¹' s by simpa using hσ)).1
  have e (t : ℝ) := (h (show σ+I*t ∈ re ⁻¹' s by simpa using hσ)).2
  dsimp only
  simp_rw [← e]
  refine ⟨(D.continuous_logLaw_line σ sum ha).mul ?_,
    (D.halfInv_test σ sum ha hf).1, fun y ↦ ?_⟩
  · exact (continuous_iff_continuousAt.mpr fun z ↦
      (hf.analyticAt_laplace z).continuousAt).comp (by fun_prop)
  · rw [damp,response,mul_left_comm (2 * _),
      ← (D.halfInv_test σ sum ha (hf.slide y)).2, ← integral_const_mul,
      angFT_eq_integral]
    congr 1
    funext t
    rw [laplace_slide, smul_eq_mul,
      show I*y*(t:ℂ) = -σ*y + (σ+I*t)*y by ring, exp_add]
    ring

lemma Witness.splits (hg : D.Witness g) (hm : SimpleMer g r) (hf : Test f) :
    Splits (fun y ↦ D.trace (slide f y)) (fun z ↦ r z * laplace f z) := by
  have h1 := hg.vertical hf
  have h2 := hg.vertical hf.mirror
  have hv := D.response_vanishes hf
  have hw := D.response_vanishes hf.mirror
  have he : (fun y ↦ D.trace (slide f y)) =
      fun y ↦ D.response f y + conj (D.response (mirror f) (-y)) := by
    funext y
    rw [response,response, ← mirror_slide]
    rfl
  rw [he]
  have hc : Continuous fun y ↦ conj (D.response (mirror f) y) :=
    continuous_conj.comp h2.continuous
  refine ⟨h1.continuous.add (hc.comp continuous_neg),_,_,_,
    .of_continuous h1.continuous hv,
    .of_continuous hc (hw.mono fun y h ↦ by simp [h]),
    fun _ ↦ rfl, hm.mul hf.analyticAt_laplace, h1.right hv, ?_⟩
  have ht : Tendsto (fun z ↦ -conj z) (comap re atBot) (comap re atTop) := by
    rw [tendsto_comap_iff]
    simpa only [Function.comp_def, neg_re, conj_re] using tendsto_neg_atBot_atTop.comp
      (show Tendsto re (comap re atBot) atBot from tendsto_comap)
  filter_upwards [ht.eventually (h2.right hw)] with z hz
  obtain ⟨hi,e⟩ := hz
  rw [neg_neg] at hi e
  rw [laplace_conj,e,laplace_mirror,hg.reflect,laplaceIntegrable_iff]
  exact ⟨⟨hc.aestronglyMeasurable, by simpa using (laplaceIntegrable_iff.mp hi).2⟩,
    by simp⟩

end ExplicitData
end OAI.NumberTheory.Langlands
