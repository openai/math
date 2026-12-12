module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtD
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integration of forms along the interval: local calculations

We use the convention that the interval is the first variable. Extraction
of the coefficient of `dt` is contraction by the constant unit field,
followed by restriction to a slice.

This leads to the homotopy formula (`Ext.transgress_d`).

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

open MeasureTheory OAI.NumberTheory.Transcendence.Analytic

theorem map_intervalIntegral_linear
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    {R : Type*} [Semiring R] [Module R M] [Module R N]
    {L : Type*} [FunLike L M N] [LinearMapClass L R M N] [LinearMap.CompatibleSMul M N ℝ R]
    (g : L) {f : ℝ → M} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    g (∫ t in a..b, f t) = ∫ t in a..b, g (f t) :=
  haveI := FiniteDimensional.complete ℝ M
  by simpa using ((asCLM g).intervalIntegral_comp_comm h).symm

namespace Ext

open ContinuousLinearMap (inr)
open Function (uncurry)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {a b t : ℝ} {x : E}

section
variable {f : ℝ → E → Ext E}

private lemma int_d_smooth
    (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ (uncurry f) (t,x)) :
    IntervalIntegrable (fun t => d (f t) x) volume a b :=
  intervalIntegrable_of_continuousAt_fiber (x:=x) fun t ht =>
    ((contDiffAt_uncurry_fderiv (h t ht) (m:=∞) (by simp)).post_linear symbol).continuousAt

theorem d_intervalIntegral
    (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ (uncurry f) (t,x)) :
    d (fun x => ∫ t in a..b, f t x) x = ∫ t in a..b, d (f t) x := by
  rw [d, (hasFDerivAt_intervalIntegral (fun t ht => (h t ht).of_le (by simp))).fderiv]
  apply map_intervalIntegral_linear
  apply intervalIntegrable_of_continuousAt_fiber (f:=fun t => fderiv ℝ (f t))
  exact fun t ht => (contDiffAt_uncurry_fderiv (h t ht) (m:=∞) (by simp)).continuousAt

end

@[expose] def slice : Ext (ℝ × E) →ₐ[ℂ] Ext E := pull (inr ℝ ℝ E)

/-- Coefficient of dt. -/
@[expose] def coeffDt : Ext (ℝ × E) →ₗ[ℂ] Ext E :=
  slice.toLinearMap.comp (contract (1,0))

lemma HasDeg.coeffDt {v : Ext (ℝ × E)} {i : ℤ} (h : v.HasDeg i) :
    (coeffDt v).HasDeg (i-1) :=
  (h.contract _).pull _

lemma coeffDt_pull (L : E →L[ℝ] F) (v : Ext (ℝ × F)) :
    coeffDt (pull ((ContinuousLinearMap.id ℝ ℝ).prodMap L) v) = pull L (coeffDt v) := by
  simp [coeffDt, contract_pull, slice, ← AlgHom.comp_apply, ← pull_comp]
  congr 2


variable {α β : ℝ × E → Ext (ℝ × E)}

lemma d_slice (h : DifferentiableAt ℝ α (t,x)) :
    d (fun x => slice (α (t,x))) x = slice (d α (t,x)) := by
  have e := d_pullback (f:=Prod.mk t) (contDiffAt_const.prodMk contDiffAt_id) h
  unfold pullback at e
  simpa only [slice, (hasFDerivAt_prodMk_right t _).fderiv] using e

lemma hasDerivAt_slice (h : DifferentiableAt ℝ α (t,x)) :
    HasDerivAt (fun t => slice (α (t,x)))
      (coeffDt (d α (t,x)) + d (fun x => coeffDt (α (t,x))) x) t := by
  simp only [coeffDt, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    contract_d _ h, map_sub, d_slice (h.post_linear (contract (1,0))), sub_add_cancel]
  simpa [Function.comp_def] using (((asCLM slice).hasFDerivAt.comp _ h.hasFDerivAt).comp (f:=fun t => (t,x))
    t (hasFDerivAt_prodMk_left t x)).hasDerivAt

/-- Fiber integral along an oriented interval. -/
@[expose] def transgress (a b : ℝ) (α : ℝ × E → Ext (ℝ × E)) (x : E) : Ext E :=
  ∫ t in a..b, coeffDt (α (t,x))

lemma transgress_congr (h : ∀ t ∈ uIcc a b, α (t,x) = β (t,x)) :
    transgress a b α x = transgress a b β x :=
  intervalIntegral.integral_congr fun t ht => congrArg _ (h t ht)

lemma contDiffAt_transgress (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ α (t,x)) :
    ContDiffAt ℝ ∞ (transgress a b α) x :=
  contDiffAt_intervalIntegral fun t ht => (h t ht).post_linear coeffDt

lemma intervalIntegrable_coeffDt (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ α (t,x)) :
    IntervalIntegrable (fun t => coeffDt (α (t,x))) volume a b :=
  intervalIntegrable_of_continuousAt_fiber (f:=fun t x => coeffDt (α (t,x)))
    fun t ht => ((h t ht).post_linear coeffDt).continuousAt

lemma hasDeg_transgress {i : ℤ} (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ α (t,x))
    (hi : ∀ t ∈ uIcc a b, (α (t,x)).HasDeg i) :
    (transgress a b α x).HasDeg (i-1) := by
  rw [← proj_eq_self_iff, transgress, map_intervalIntegral_linear _ (intervalIntegrable_coeffDt h)]
  exact intervalIntegral.integral_congr fun t ht => (hi t ht).coeffDt.proj_self

lemma transgress_pull {γ : ℝ × F → Ext (ℝ × F)} {y : F}
    (L : E →L[ℝ] F) (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ γ (t,y))
    (he : ∀ t ∈ uIcc a b, α (t,x) = pull ((ContinuousLinearMap.id ℝ ℝ).prodMap L) (γ (t,y))) :
    transgress a b α x = pull L (transgress a b γ y) := by
  unfold transgress
  rw [map_intervalIntegral_linear _ (intervalIntegrable_coeffDt h)]
  exact intervalIntegral.integral_congr fun t ht => by rw [he t ht, coeffDt_pull]

/-- Homotopy formula. -/
theorem transgress_d (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ α (t,x)) :
    transgress a b (d α) x + d (transgress a b α) x =
      slice (α (b,x)) - slice (α (a,x)) := by
  have h' : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ (uncurry fun t x => coeffDt (α (t,x))) (t,x) :=
    fun t ht => (h t ht).post_linear coeffDt
  have hd := intervalIntegrable_coeffDt fun t ht => contDiffAt_d (h t ht)
  unfold transgress
  rw [d_intervalIntegral h', ← intervalIntegral.integral_add hd (int_d_smooth h')]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => slice (α (t,x))) (fun t ht => hasDerivAt_slice ((h t ht).differentiableAt (by simp)))
    (hd.add (int_d_smooth h'))

end Ext
end OAI.NumberTheory.Transcendence.Analytic
