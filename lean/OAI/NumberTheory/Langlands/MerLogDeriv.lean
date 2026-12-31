module

public import OAI.NumberTheory.Langlands.Conjugate
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Logarithmic derivative of meromorphic functions

We use unbundled `logDeriv f`; it is zero by convention where `f` has a
zero or pole, while as a meromorphic function it has a simple pole there.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.MerUnits

open Complex Filter
open scoped ComplexConjugate Topology

variable {f g : MerUnits} {z : ℂ}

lemma analyticAt_of_ne_zero (hf : f z ≠ 0) : AnalyticAt ℂ f z :=
  Mer.analyticAt_of_ne_zero (f := f.val) hf

lemma logDeriv_mul (hf : f z ≠ 0) (hg : g z ≠ 0) :
    logDeriv (f * g : MerUnits) z = logDeriv f z + logDeriv g z := by
  have afd := analyticAt_of_ne_zero hf
  have e : (f * g : MerUnits) =ᶠ[𝓝 z] fun x ↦ f x * g x := by
    filter_upwards [afd.continuousAt.eventually_ne hf] with x hx
    exact mul_apply_left hx g
  rw [← _root_.logDeriv_mul z hf hg afd.differentiableAt
    (analyticAt_of_ne_zero hg).differentiableAt, logDeriv_apply, logDeriv_apply,
    e.deriv_eq, e.eq_of_nhds]
  rfl

lemma logDeriv_const_mul (c : ℂˣ) (f : MerUnits) (z : ℂ) :
    logDeriv (const c * f : MerUnits) z = logDeriv f z := by
  rw [funext (const_mul_apply c f), _root_.logDeriv_const_mul z (c : ℂ) c.ne_zero]

lemma logDeriv_translate (b : ℂ) (f : MerUnits) (z : ℂ) :
    logDeriv (translate b f) z = logDeriv f (z+b) := by
  rw [funext (translate_apply b f), logDeriv_apply, deriv_comp_add_const, logDeriv_apply]

lemma logDeriv_reflect (b : ℂ) (f : MerUnits) (z : ℂ) :
    logDeriv (reflect b f) z = -logDeriv f (b-z) := by
  rw [funext (reflect_apply b f), logDeriv_apply, deriv_comp_const_sub,
    logDeriv_apply, neg_div]

lemma logDeriv_conjugate (f : MerUnits) (z : ℂ) :
    logDeriv (conjugate f) z = conj (logDeriv f (conj z)) := by
  rw [logDeriv_apply, logDeriv_apply, map_div₀, conjugate_apply]
  congr 1
  have e : (conjugate f : ℂ → ℂ) = conj ∘ f ∘ conj := funext (conjugate_apply f)
  rw [e, deriv_conj_conj]
  rfl

/-- Simple singularity with residue the order. -/
lemma logDeriv_polar (f : MerUnits) (z : ℂ) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧
      logDeriv f =ᶠ[𝓝[≠] z] fun w ↦ f.ord z / (w-z) + h w := by
  obtain ⟨u, hu, hn, he⟩ :=
    (meromorphicOrderAt_eq_int_iff (f.meromorphic z)).mp (f.meromorphicOrderAt_eq z)
  refine ⟨logDeriv u, hu.deriv.div hu hn, ?_⟩
  filter_upwards [eventually_eventually_nhdsWithin.mpr he,
    self_mem_nhdsWithin, hu.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hu.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds]
    with w e hw ha hn'
  rw [isOpen_compl_singleton.nhdsWithin_eq hw] at e
  change f =ᶠ[𝓝 w] fun t ↦ (t-z) ^ f.ord z * u t at e
  have hp : logDeriv (fun t ↦ (t-z) ^ f.ord z) w = f.ord z / (w-z) := by
    rw [← logDeriv_zpow, logDeriv_apply, logDeriv_apply, deriv_comp_sub_const (· ^ f.ord z)]
  have hne : w-z ≠ 0 := sub_ne_zero.mpr hw
  rw [← hp, ← _root_.logDeriv_mul (f := fun t ↦ (t-z) ^ f.ord z)
    w (zpow_ne_zero _ hne) hn'
    ((differentiableAt_id.sub_const z).zpow (.inl hne)) ha.differentiableAt,
    logDeriv_apply, logDeriv_apply, e.deriv_eq, e.eq_of_nhds]
  rfl

lemma logDeriv_removable (f : MerUnits) (z : ℂ) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ h z = f.ord z ∧
      (fun w ↦ (w-z) * logDeriv f w) =ᶠ[𝓝[≠] z] h := by
  obtain ⟨h, ha, he⟩ := f.logDeriv_polar z
  refine ⟨fun w ↦ f.ord z + (w-z)*h w, ?_, by simp, ?_⟩
  · exact analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul ha)
  filter_upwards [he, self_mem_nhdsWithin] with w e hw
  rw [e, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hw)]

lemma tendsto_mul_logDeriv (f : MerUnits) (z : ℂ) :
    Tendsto (fun w ↦ (w-z) * logDeriv f w) (𝓝[≠] z) (𝓝 (f.ord z)) := by
  obtain ⟨h, ha, hz, he⟩ := f.logDeriv_removable z
  rw [← hz]
  exact ha.continuousAt.continuousWithinAt.tendsto.congr' he.symm

end OAI.NumberTheory.Langlands.MerUnits

open Filter Topology

theorem OAI.NumberTheory.Langlands.MeromorphicAt.simple_iff {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z ↔
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧
      (fun w ↦ (w-z)*f w) =ᶠ[𝓝[≠] z] h := by
  have ha : MeromorphicAt (fun w ↦ w-z) z :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt

  refine Iff.trans ?_ (ha.mul hf).meromorphicOrderAt_nonneg_iff
  rw [meromorphicOrderAt_mul ha hf, meromorphicOrderAt_id_sub_const]
  cases meromorphicOrderAt f z with
  | top => simp
  | coe x =>
    exact_mod_cast (show -1 ≤ x ↔ 0 ≤ 1 + x by omega)

namespace OAI.NumberTheory.Langlands.MerUnits

open Langlands

lemma logDeriv_simple (f : MerUnits) (z : ℂ) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (logDeriv f) z := by
  obtain ⟨h, ha, _, he⟩ := f.logDeriv_removable z
  exact (f.meromorphic.logDeriv z).simple_iff.mpr ⟨h, ha, he⟩

end OAI.NumberTheory.Langlands.MerUnits
