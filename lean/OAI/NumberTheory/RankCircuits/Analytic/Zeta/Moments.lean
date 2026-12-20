module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import OAI.NumberTheory.RankCircuits.Cash

/-! Moments on [0,1] and uniqueness. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta.Moments


open Set MeasureTheory Filter

variable {𝕜 : Type*} [RCLike 𝕜]

abbrev I := Icc (0:ℝ) 1

structure Moment (n : ℕ) (f : ℝ → 𝕜) (v : 𝕜) : Prop where
  cont : ContinuousOn (fun x : ℝ ↦ (x:𝕜)^n * f x) I
  val : ((n+2:𝕜)*(n+1)) * (∫ x in (0:ℝ)..1, (x:𝕜)^n * f x) = v

namespace Moment

variable {n : ℕ} {f g : ℝ → 𝕜} {a b : 𝕜}

lemma int (h : Moment n f a) : IntervalIntegrable (fun x : ℝ ↦ (x:𝕜)^n * f x) volume (0:ℝ) 1 :=
  h.cont.intervalIntegrable_of_Icc zero_le_one

lemma add (hf : Moment n f a) (hg : Moment n g b) : Moment n (fun x ↦ f x + g x) (a+b) where
  cont := by simp only [mul_add]; exact hf.cont.add hg.cont
  val := by
    rw [← hf.val, ← hg.val]
    simp only [mul_add, intervalIntegral.integral_add hf.int hg.int]

lemma sub (hf : Moment n f a) (hg : Moment n g b) : Moment n (fun x ↦ f x - g x) (a-b) where
  cont := by simp only [mul_sub]; exact hf.cont.sub hg.cont
  val := by simp only [mul_sub, intervalIntegral.integral_sub hf.int hg.int, hf.val, hg.val]

lemma smul (c : 𝕜) (hf : Moment n f a) : Moment n (fun x ↦ c * f x) (c*a) := by
  constructor <;> simp only [mul_left_comm _ c]
  · exact continuousOn_const.mul hf.cont
  · rw [intervalIntegral.integral_const_mul, mul_left_comm _ c, hf.val]

lemma div (c : 𝕜) (hf : Moment n f a) : Moment n (fun x ↦ f x / c) (a/c) := by
  simpa only [div_eq_inv_mul] using hf.smul c⁻¹

lemma reval (hf : Moment n f a) (e : a = b) : Moment n f b := e ▸ hf

lemma cast {f : ℝ → ℝ} {a : ℝ} (hf : Moment n f a) :
    Moment n (fun x ↦ (f x : ℂ)) (a : ℂ) where
  cont := by simpa [Function.comp_def] using (Complex.continuous_ofReal.comp_continuousOn hf.cont)
  val := by rw [← hf.val]; simp [← intervalIntegral.integral_ofReal]

lemma tsum_both {ι : Type*} [Countable ι] {F : ι → ℝ → 𝕜} {v : ι → 𝕜} {u : ι → ℝ}
    (hm : ∀ i, Moment n (F i) (v i)) (hu : Summable u)
    (hb : ∀ i, ∀ x ∈ I, ‖(x:𝕜)^n * F i x‖ ≤ u i) :
    Moment n (fun x ↦ ∑' i, F i x) (∑' i, v i) ∧ Summable v := by
  have aeI : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), x ∈ I :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ Ioc_subset_Icc_self hx
  have hs : HasSum (fun i ↦ ∫ x in (0:ℝ)..1, (x:𝕜)^n * F i x)
      (∫ x in (0:ℝ)..1, (x:𝕜)^n * ∑' i, F i x) := by
    simp only [intervalIntegral.integral_of_le zero_le_one, ← tsum_mul_left]
    refine hasSum_integral_of_dominated_convergence (fun i _ ↦ u i)
      (fun i ↦ (hm i).int.1.aestronglyMeasurable) (fun i ↦ aeI.mono fun _ hx ↦ hb i _ hx)
      (Eventually.of_forall (fun _ ↦ hu)) (integrable_const _) (aeI.mono fun x hx ↦ ?_)
    exact (hu.of_norm_bounded (fun i ↦ hb i _ hx)).hasSum
  have hv := (hs.mul_left _).congr_fun fun i ↦ (hm i).val.symm
  refine ⟨⟨?_,hv.tsum_eq.symm⟩,hv.summable⟩
  simp only [← tsum_mul_left]
  exact continuousOn_tsum (fun i ↦ (hm i).cont) hu hb

end Moment

private lemma real_unique {f : ℝ → ℝ} (hc : ContinuousOn f I)
    (h : ∀ n : ℕ, ∫ x in (0:ℝ)..1, (x^2)^n * f x = 0) {x : ℝ} (hx : x ∈ I) :
    f x = 0 := by
  by_contra hn
  let L := ∫ x in (0:ℝ)..1, (f x)^2
  have hp : 0 < L :=
    intervalIntegral.integral_pos zero_lt_one (hc.pow _) (fun _ _ ↦ sq_nonneg _)
      ⟨_,hx,sq_pos_of_ne_zero hn⟩
  have hi (p : Polynomial ℝ) :
      IntervalIntegrable (fun x ↦ p.eval (x^2) * f x) volume 0 1 :=
    ((p.continuous.comp (continuous_id'.pow _)).continuousOn.mul hc).intervalIntegrable_of_Icc
      zero_le_one
  have hz (p : Polynomial ℝ) : ∫ x in (0:ℝ)..1, p.eval (x^2) * f x = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q ih jh =>
      simp only [Polynomial.eval_add, add_mul, intervalIntegral.integral_add (hi p) (hi q),
        ih, jh, add_zero]
    | monomial n a =>
      simp only [Polynomial.eval_monomial, mul_assoc, intervalIntegral.integral_const_mul,
        h, mul_zero]
  have hsqrt : MapsTo Real.sqrt I I := by
    rintro y ⟨h0,h1⟩
    exact ⟨Real.sqrt_nonneg _, by cash⟩
  obtain ⟨p,hq⟩ := exists_polynomial_near_of_continuousOn 0 1 _
    (hc.comp Real.continuous_sqrt.continuousOn hsqrt) (√(L/2)) (by positivity)
  have hh : L ≤ L/2 := calc
    _ ≤ ∫ y in (0:ℝ)..1, 2 * (p.eval (y^2) * f y) + L/2 := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hc.pow 2).intervalIntegrable_of_Icc zero_le_one)
        (((hi p).const_mul _).add intervalIntegrable_const) ?_
      rintro y ⟨hy,hy'⟩
      have he := hq (y^2) ⟨by cash, by cash⟩
      simp only [Function.comp_apply, Real.sqrt_sq hy] at he
      cash [p.eval (y^2) - f y]
    _ = _ := by
      rw [intervalIntegral.integral_add ((hi p).const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, hz]
      simp
  cash

lemma moment_unique {f g : ℝ → ℂ}
    (h : ∀ n : ℕ, ∃ v, Moment (2*n+2) f v ∧ Moment (2*n+2) g v)
    {x : ℝ} (hx : x ∈ Ioc 0 1) : f x = g x := by
  let d (x) := f x - g x
  have hd (n) : Moment (2*n+2) d 0 := by
    obtain ⟨v,hf,hg⟩ := h n
    exact (hf.sub hg).reval (sub_self _)
  let e (y : ℝ) := (y : ℂ)^2 * d y
  have hc : ContinuousOn e I := (hd 0).cont
  have hh (L : ℂ →L[ℝ] ℝ) : L (e x) = 0 := by
    refine real_unique (L.continuous.comp_continuousOn hc) ?_ (Ioc_subset_Icc_self hx)
    intro n
    have he (y : ℝ) : (y^2)^n * (L ∘ e) y = L ((y : ℂ)^(2*n+2)*d y) := by
      rw [Function.comp_apply, ← smul_eq_mul, ← map_smul]
      simp [e, pow_add, pow_mul, mul_assoc]
    simp only [he]
    erw [L.intervalIntegral_comp_comm (hd n).int,
      (mul_eq_zero.mp (hd n).val).resolve_left (by norm_cast), map_zero]
  have h0 : e x = 0 := Complex.ext (hh Complex.reCLM) (hh Complex.imCLM)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.1.ne')))

end OAI.NumberTheory.RankCircuits.Zeta.Moments
