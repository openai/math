module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.TraceData.Trace
import OAI.NumberTheory.Langlands.ExplicitDigamma

/-! Change of test between h on the frequency side and ĝ on time, in particular on Arch. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.TraceData

open Analysis.Langlands

open Complex MeasureTheory
open scoped SchwartzMap ContDiff ComplexConjugate


open Set

variable (h : 𝓢(ℝ, ℂ)) {μ : ℂ}

lemma hat_zero : hat h 0 = ∫ t, h t := by simp [hat]

private def pair (μ : ℂ) (t x : ℝ) : ℂ :=
  (archKernel (1 / 2 + μ + I * t) x - archKernel 1 x) * h t

private lemma integrable_pair (u : 0 ≤ μ.re) :
    Integrable (Function.uncurry (pair h μ)) (volume.prod (volume.restrict (Ioi 0))) := by
  have hit : Integrable (fun t : ℝ => ‖1 / 2 + μ + I * t - 1‖ * ‖h t‖) := by
    refine (((h.integrable.norm).const_mul ‖1 / 2 + μ - 1‖).add
      (h.integrable_pow_mul volume 1)).mono' (by fun_prop) (Filter.Eventually.of_forall ?_)
    intro t
    rw [Pi.add_apply, add_sub_right_comm, pow_one, ← add_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by simp)) (by positivity)
  refine (hit.mul_prod (integrable_archDensity_mul (a := 1 / 2) (by norm_num))).mono'
    (by unfold Function.uncurry pair; fun_prop) ?_
  refine (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)).mono ?_
  rintro ⟨t, x⟩ hx
  change 0 < x at hx
  have hb : 1 / 2 ≤ (1 / 2 + μ + I * t).re := by simpa using u
  simp only [Function.uncurry, pair, norm_mul]
  refine (mul_le_mul_of_nonneg_right
    (norm_archKernel_sub_le hx hb (by norm_num)) (by positivity)).trans ?_
  exact le_of_eq (by ring)

private lemma digamma_eq (u : 0 ≤ μ.re) : digamma h μ =
    fun t => digammaℝ 1 * h t - ∫ x in Ioi 0, pair h μ t x := by
  funext t
  have hb : (0 : ℝ) < (1 / 2 + μ + I * t).re := by simp; linarith
  rw [digamma]
  unfold pair
  rw [integral_mul_const, ← digammaℝ_sub_eq_integral_archKernel (by norm_num) hb]
  ring

private lemma archIntegrand_hat (x : ℝ) :
    archIntegrand μ (hat h) x = ∫ t, pair h μ t x := by
  rw [archIntegrand_eq, hat_zero, hat, angFT, laplace]
  have hi := (laplaceIntegrable_I_mul (-x)).mpr h.integrable
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hi.integrable.const_mul _) (h.integrable.const_mul _)]
  congr 1
  ext t : 1
  rw [pair, ← archKernel_mul_exp _ (I*t), smul_eq_mul,
    show I * ((-x : ℝ) : ℂ) * t = -(I * t) * x by push_cast; ring]
  ring

lemma integrable_digamma (u : 0 ≤ μ.re) : Integrable (digamma h μ) := by
  rw [digamma_eq h u]
  exact (h.integrable.const_mul _).sub (integrable_pair h u).integral_prod_left

lemma archDist_hat (u : 0 ≤ μ.re) :
    archDist μ (hat h) = -∫ t, digamma h μ t := by
  simp only [archDist, hat_zero, archIntegrand_hat, digamma_eq h u]
  rw [← integral_integral_swap (integrable_pair h u),
    integral_sub (h.integrable.const_mul _) ?_,
    integral_const_mul]
  ring
  exact (integrable_pair h u).integral_prod_left

private lemma conj_hat (x : ℝ) :
    conj (hat h (-x)) = angFT (fun t => conj (h t)) (-x) :=
  (angFT_conj h (-x)).symm

lemma angFT_hat : angFT (hat h) = fun t => 2 * Real.pi * h t := by
  funext t
  change angFTCLM (negFTCLM h) t = _
  rw [angFTCLM_negFTCLM, smul_apply, real_smul]
  push_cast
  rfl

variable (D : TraceData)

@[expose] def datum : ExplicitData where
  coeff := D.b
  pos := D.shifts
  neg := ∅
  logQ := Real.log D.N

lemma rhs_eq_neg_trace (hr : ∀ t, conj (h t) = h t) (u : ∀ μ ∈ D.shifts, 0 ≤ μ.re) :
    -2 * (∑' m, D.primes h m).re + Real.log D.N * (∫ t, h t) +
      2 * (D.shifts.map (fun μ => ∫ t, digamma h μ t)).sum.re =
    - D.datum.trace (hat h) := by
  have hs : (fun x => conj (hat h (-x))) = hat h := by
    funext x; simp only [conj_hat, hr]; rfl
  have hi : conj (∫ t, h t) = ∫ t, h t := by simp only [← integral_conj, hr]
  have he : D.datum.primeTerm (hat h) = D.primes h := rfl
  rw [ExplicitData.trace, hs, add_conj, ExplicitData.half, he, hat_zero,
    ExplicitData.shiftSum, datum]
  dsimp
  have ha (μ) (hm : μ ∈ D.shifts) := archDist_hat h (u μ hm)
  rw [Multiset.map_congr rfl ha, Multiset.sum_map_neg]
  simp [conj_eq_iff_re.mp hi]
  ring

lemma lhs_eq (h : 𝓢(ℝ, ℂ)) :
    (2 * Real.pi) * ∑' t, D.massTest h t =
      ∑' t, D.mass t * angFT (hat h) t := by
  rw [← tsum_mul_left, angFT_hat]
  apply tsum_congr
  intro t
  exact mul_left_comm ..

lemma angFT_reflect (φ : ℝ → ℂ) (t : ℝ) :
    angFT (fun x => conj (φ (-x))) t = conj (angFT φ t) := by
  rw [angFT_conj (fun x => φ (-x)), angFT_comp_neg, neg_neg]

private lemma hat_real_iff :
    (fun x => conj (hat h (-x))) = hat h ↔ ∀ t, conj (h t) = h t := by
  constructor
  · intro hh t
    have := angFT_reflect (hat h) t
    rw [hh, angFT_hat] at this
    simpa [map_ofNat, Real.pi_ne_zero] using this.symm
  · intro hh
    funext x; simp only [conj_hat, hh]; rfl

lemma formula_iff_real (u : ∀ μ ∈ D.shifts, 0 ≤ μ.re) :
    D.Formula ↔
      ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (fun x => conj (φ (-x))) = φ →
        ∑' t, D.mass t * angFT φ t = - D.datum.trace φ := by
  constructor
  · intro hf φ hd hc
    obtain ⟨h, he⟩ := negFTEquiv.surjective (hc.toSchwartzMap hd)
    have he' : hat h = φ := congrArg (fun f : 𝓢(ℝ, ℂ) => ⇑f) he
    subst φ
    intro hr
    rw [hat_real_iff] at hr
    rw [← lhs_eq, ← rhs_eq_neg_trace _ D hr u]
    exact hf h hr hc
  · intro hf h hr hc
    rw [lhs_eq, rhs_eq_neg_trace _ D hr u]
    exact hf (hat h) ((negFTCLM h).smooth _) hc ((hat_real_iff h).mpr hr)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.TraceData
