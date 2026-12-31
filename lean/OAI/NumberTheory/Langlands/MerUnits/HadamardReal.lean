module

public import OAI.NumberTheory.Langlands.MerBasic
public import Mathlib.Analysis.Calculus.LogDeriv
import OAI.NumberTheory.Langlands.Conjugate
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Reflection symmetry gives a real-part formula
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.MerUnits

open scoped ComplexConjugate


theorem logDeriv_reflection {f : ℂ → ℂ} {ε : ℂˣ} {c : ℂ}
    (he : ∀ z : ℂ, f z = ε * conj (f (c - conj z))) (z : ℂ) :
    logDeriv f z = -conj (logDeriv f (c - conj z)) := by
  conv_lhs => rw [funext he]
  rw [logDeriv_const_mul _ _ ε.ne_zero]
  change logDeriv (conj ∘ (fun x ↦ f (c - x)) ∘ conj) z = _
  rw [logDeriv_apply, logDeriv_apply, deriv_conj_conj]
  simp only [Function.comp_apply, deriv_comp_const_sub, map_neg, map_div₀, neg_div]

variable {f : MerUnits}

theorem ord_reflection {ε : ℂˣ} {c : ℂ}
    (he : ∀ z : ℂ, f z = ε * conj (f (c - conj z))) (z : ℂ) :
    f.ord z = f.ord (c - conj z) := by
  have h : f = const ε * (f.reflect c).conjugate := by ext x; simpa using he x
  conv_lhs => rw [h]
  simp

theorem real_formula_of_sub
    (hsub : ∀ {s t : ℂ}, f s ≠ 0 → f t ≠ 0 →
      HasSum (fun z : ℂ ↦ (f.ord z : ℂ) * ((s - z)⁻¹ - (t - z)⁻¹))
        (logDeriv f s - logDeriv f t))
    {ε : ℂˣ} {c : ℝ} (he : ∀ z : ℂ, f z = ε * conj (f (c - conj z)))
    {B : ℝ} (hb : ∀ z : ℂ, f.ord z ≠ 0 → z.re ≤ B)
    {s : ℂ} (hs : f s ≠ 0) :
    HasSum (fun z : ℂ ↦ (f.ord z : ℝ) * ((s - z)⁻¹).re) (logDeriv f s).re := by
  let p := Function.Involutive.toPerm (fun z : ℂ ↦ c - conj z) (fun z ↦ by simp)
  let k (x z : ℂ) : ℝ := f.ord z * ((x-z)⁻¹).re
  let d (x : ℂ) : ℝ := (logDeriv f x).re
  have ho (z) : f.ord (p z) = f.ord z := (ord_reflection he z).symm
  have hd (z) : d z = -d (p z) := by
    simpa using! congrArg Complex.re (logDeriv_reflection he z)
  have hk (x z) : k (p x) z = -k x (p z) := by
    have h : p x - z = -conj (x - p z) := by
      change (_ - conj x) - z = -conj (x - (c - conj z))
      simp; ring
    unfold k
    rw [ho, h, inv_neg, ← map_inv₀, Complex.neg_re, Complex.conj_re, mul_neg]
  have hdiff {x y} (hx : f x ≠ 0) (hy : f y ≠ 0) :
      HasSum (fun z ↦ k x z - k y z) (d x - d y) := by
    simpa [k, Complex.mul_re, mul_sub] using Complex.hasSum_re (hsub hx hy)
  obtain ⟨x, hx⟩ : ∃ x : ℂ, B < x.re := ⟨((B + 1 : ℝ) : ℂ), lt_add_one B⟩
  have ho0 : f.ord x = 0 := by_contradiction fun hn ↦ hx.not_ge (hb _ hn)
  have hx0 : f x ≠ 0 := (ord_eq_zero_iff _ _).mp ho0
  have hp0 : f (p x) ≠ 0 := (ord_eq_zero_iff _ _).mp ((ho _).trans ho0)
  have hp : HasSum (fun z ↦ k x z + k x (p z)) (d x - d (p x)) := by
    simpa only [hk, sub_neg_eq_add] using hdiff hx0 hp0
  have hpos (z) (hz : f.ord z ≠ 0) : 0 ≤ ((x-z)⁻¹).re := by
    rw [Complex.inv_re, Complex.sub_re]
    exact div_nonneg (by linarith [hb z hz]) (Complex.normSq_nonneg _)
  have hsx : Summable (k x) := by
    refine hp.summable.norm.of_norm_bounded (fun z ↦ ?_)
    unfold k
    rw [ho, ← mul_add, norm_mul, norm_mul]
    by_cases hz : f.ord z = 0
    · simp [hz]
    have hz' := hpos z hz
    have hpz := hpos (p z) (by rwa [ho])
    rw [Real.norm_of_nonneg hz', Real.norm_of_nonneg (add_nonneg hz' hpz)]
    gcongr
    exact le_add_of_nonneg_right hpz
  have eq := hp.unique (hsx.hasSum.add (p.hasSum_iff.mpr hsx.hasSum))
  have heq : (∑' z, k x z) = d x := by linarith [hd x]
  simpa only [heq, sub_add_cancel] using (hdiff hs hx0).add hsx.hasSum

end OAI.NumberTheory.Langlands.MerUnits
