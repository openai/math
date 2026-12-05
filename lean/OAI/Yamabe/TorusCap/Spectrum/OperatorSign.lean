module

public import OAI.Yamabe.Index.ModuloCompact
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace OAI

/-!
# Analytic sign for operators

Power-series construction of the sign near an invertible symmetric bounded
operator on a real Hilbert space. Functionality needed here: analyticity in
operator norm, effect on eigenvectors, and behavior modulo compact maps.
-/

noncomputable section

namespace Yamabe.TorusCap.Spectrum
public section

open Filter
open scoped RealInnerProductSpace

section Algebra

open FormalMultilinearSeries
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

lemma binomial_radius (p : ℝ) : 1 ≤ (binomialSeries A p).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  obtain ⟨C, -, hC⟩ := (binomialSeries ℝ p).norm_mul_pow_le_of_lt_radius
    (hr.trans_le binomialSeries_radius_ge_one)
  apply le_radius_of_eventually_le _ C
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply le_trans _ (hC n)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [binomialSeries, binomialSeries, ofScalars_norm (E := ℝ)]
  exact ofScalars_norm_le _ _ _ hn

/-- Inverse modulus from a square near 1. -/
def absInv (x : A) : A := (binomialSeries A (-(1/2 : ℝ))).sum (x ^ 2 - 1)

/-- Sign operator from a square near 1. -/
def signNear (x : A) : A := x * absInv x

lemma absInv_real {x : ℝ} (hx : |x ^ 2 - 1| < 1) : absInv x = |x|⁻¹ := by
  have h : x ^ 2 - 1 ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa using hx
  unfold absInv
  rw [← Real.one_add_rpow_hasFPowerSeriesOnBall_zero.sum h, zero_add, add_sub_cancel,
    Real.rpow_neg (sq_nonneg x), ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]

lemma sq_sub_mem (p : ℝ) {x : A} (hx : ‖x ^ 2 - 1‖ < 1) :
    x ^ 2 - 1 ∈ Metric.eball 0 (binomialSeries A p).radius := by
  apply Metric.eball_subset_eball (binomial_radius p)
  rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
  simpa using hx

variable [CompleteSpace A]

lemma hasSum_absInv {x : A} (hx : ‖x ^ 2 - 1‖ < 1) :
    HasSum (fun n => Ring.choose (-(1/2 : ℝ)) n • (x ^ 2 - 1) ^ n) (absInv x) := by
  simpa only [binomialSeries, ofScalars_apply_eq, absInv] using
    (binomialSeries A (-(1/2 : ℝ))).hasSum (sq_sub_mem _ hx)

lemma signNear_analyticAt {x : A} (hx : ‖x ^ 2 - 1‖ < 1) : AnalyticAt ℝ signNear x := by
  unfold signNear absInv
  exact analyticAt_id.mul <|
    (FormalMultilinearSeries.analyticOnNhd _ (sq_sub_mem _ hx)).comp (f := fun y => y ^ 2 - 1)
      ((analyticAt_id.pow 2).sub analyticAt_const)

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "EndE" => E →L[ℝ] E

lemma eigen_bound {A : EndE} {x : E} {μ : ℝ} (hx : A x = μ • x) (hne : x ≠ 0) :
    |μ| ≤ ‖A‖ := by
  have h := A.le_opNorm x
  rw [hx, norm_smul, Real.norm_eq_abs] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hne)

lemma eigen_sq_sub {A : EndE} {x : E} {μ : ℝ} (hx : A x = μ • x) :
    (A ^ 2 - 1 : EndE) x = (μ ^ 2 - 1) • x := by
  rw [pow_two, sub_apply, mul_apply_eq_comp, hx,
    map_smul, hx, smul_smul, sub_smul, one_smul, pow_two, one_apply_eq_self]

variable [CompleteSpace E]

lemma signNear_eigen {A : EndE} (hA : ‖A ^ 2 - 1‖ < 1)
    {μ : ℝ} {x : E} (hx : A x = μ • x) :
    signNear A x = if 0 < μ then x else -x := by
  by_cases e : x = 0
  · simp [e]
  have hμ : |μ ^ 2 - 1| < 1 := (eigen_bound (eigen_sq_sub hx) e).trans_lt hA
  have hμ0 : μ ≠ 0 := by intro h; simp [h] at hμ
  have pw (n : ℕ) : ((A ^ 2 - 1) ^ n : EndE) x = (μ ^ 2 - 1) ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, eigen_sq_sub hx, smul_smul,
        ← pow_succ]
  have h : absInv A x = absInv μ • x := by
    refine ((ContinuousLinearMap.apply ℝ E x).hasSum (hasSum_absInv hA)).unique ?_
    apply ((hasSum_absInv (x := μ) (by simpa using hμ)).smul_const x).congr_fun
    intro n
    rw [ContinuousLinearMap.apply_apply, smul_apply, pw, smul_smul, smul_eq_mul]
  rw [signNear, mul_apply_eq_comp, h, absInv_real hμ, map_smul, hx, smul_smul]
  rcases hμ0.lt_or_gt with hlt | hgt
  · rw [ite_eq_right hlt.not_gt, abs_of_neg hlt, inv_neg, neg_mul, inv_mul_cancel₀ hμ0, neg_one_smul]
  · rw [ite_eq_left hgt, abs_of_pos hgt, inv_mul_cancel₀ hμ0, one_smul]

omit [CompleteSpace E] in
private lemma contraction {B : EndE} (hB : B.IsSymmetric) (hb : ‖B‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hl : ∀ x, δ * ‖x‖ ≤ ‖B x‖) :
    ‖B ^ 2 - 1‖ < 1 := by
  have hu (x) : ‖B x‖ ≤ ‖x‖ :=
    (B.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hb)
  have hlt : Real.sqrt (1 - δ ^ 2) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    linarith [sq_pos_of_pos hδ]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) ?_) hlt
  intro x
  have hBx : ⟪B (B x), x⟫ = ‖B x‖ ^ 2 :=
    (hB (B x) x).trans (real_inner_self_eq_norm_sq _)
  calc
    _ ≤ Real.sqrt ((1 - δ ^ 2) * ‖x‖ ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      rw [sub_apply, one_apply_eq_self, pow_two B, mul_apply_eq_comp, norm_sub_sq_real, hBx]
      linarith only [pow_le_pow_left₀ (norm_nonneg _) (hu (B x)) 2,
        pow_le_pow_left₀ (mul_nonneg hδ.le (norm_nonneg _)) (hl x) 2]
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma boundedBelow {A : EndE} (ha : Function.Bijective A) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖A x‖ :=
  antilipschitzWith_iff_exists_mul_le_norm.mp <|
    A.antilipschitz_of_injective_of_isClosed_range ha.injective
      (by rw [ha.surjective.range_eq]; exact isClosed_univ)

lemma rescale {A : EndE} (hA : A.IsSymmetric) (ha : Function.Bijective A) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ‖(c • A) ^ 2 - 1‖ < 1 := by
  obtain ⟨δ, hδ, hl⟩ := boundedBelow ha
  let c := (‖A‖ + 1)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hc' : c * (‖A‖ + 1) = 1 := inv_mul_cancel₀ (by positivity)
  have hB : ‖c • A‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    linarith
  refine ⟨c, hc, ?_, contraction (hA.smul (c := c) rfl) hB (mul_pos hc hδ) ?_⟩
  · linarith [mul_nonneg hc.le (norm_nonneg A)]
  · intro x
    rw [smul_apply, norm_smul, Real.norm_of_nonneg hc.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl x) hc.le

lemma eventually_boundedBelow {A : EndE} (ha : Function.Bijective A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B in nhds A, ∀ x, c * ‖x‖ ≤ ‖B x‖ := by
  obtain ⟨c, hc, hl⟩ := boundedBelow ha
  refine ⟨c/2, half_pos hc, ?_⟩
  filter_upwards [Metric.ball_mem_nhds A (half_pos hc)] with B hB x
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hB
  have h : ‖A x - B x‖ ≤ c/2 * ‖x‖ :=
    ((A - B).le_opNorm x).trans (mul_le_mul_of_nonneg_right hB.le (norm_nonneg _))
  linarith [hl x, norm_sub_norm_le (A x) (B x)]

open Module End in
lemma bijective_sq_mod_compact {A : EndE}
    (hk : IsCompactOperator (1 - A ^ 2 : EndE))
    (hz : ∀ x, A x = 0 → x = 0) : Function.Bijective A := by
  rcases hk.hasEigenvalue_or_mem_resolventSet one_ne_zero with h | h
  · obtain ⟨x, hx, hne⟩ := h.exists_hasEigenvector
    have hh : (1 - A ^ 2 : EndE) x = (1 : ℝ) • x :=
      mem_eigenspace_iff.mp hx
    rw [sub_apply, one_apply_eq_self, one_smul, sub_eq_self, pow_two,
      mul_apply_eq_comp] at hh
    exact (hne (hz x (hz _ hh))).elim
  · rw [spectrum.mem_resolventSet_iff, map_one, sub_sub_cancel,
      ContinuousLinearMap.isUnit_iff_bijective, pow_two] at h
    constructor
    · intro x y heq; exact h.injective (congrArg A heq)
    · intro y
      obtain ⟨x, hx⟩ := h.surjective y
      exact ⟨A x, hx⟩

omit [CompleteSpace E] in
lemma finite_compact_proj {P : EndE} (hk : IsCompactOperator P)
    (pp : ∀ x, P (P x) = P x) : FiniteDimensional ℝ P.range := by
  apply FiniteDimensional.of_isCompactOperator_id
  have e : (id : P.range → P.range) =
      P.rangeRestrict ∘ (P ∘ P.range.subtypeL) := by
    funext x
    obtain ⟨y, z, rfl⟩ := x
    apply Subtype.ext
    change P z = P (P (P z))
    rw [pp, pp]
  rw [e]
  exact (hk.comp_clm _).clm_comp _

omit [CompleteSpace E] in
lemma rayleigh_bound [FiniteDimensional ℝ E] {A : EndE} (hA : A.IsSymmetric)
    {c ε : ℝ} {x : E}
    (h : ∀ v (μ : ℝ), A v = μ • v → ε * μ < c → ⟪x, v⟫ = 0) :
    c * ‖x‖ ^ 2 ≤ ε * ⟪A x, x⟫ := by
  let b := hA.eigenvectorBasis rfl
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner, Finset.mul_sum,
    ← b.sum_inner_mul_inner (A x), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let μ := hA.eigenvalues rfl i
  have e : A (b i) = μ • b i := hA.apply_eigenvectorBasis rfl i
  have f : ⟪A x, b i⟫ = ⟪x, A (b i)⟫ := hA ..
  rw [f, e, real_inner_smul_right]
  rcases lt_or_ge (ε * μ) c with hμ|hμ
  · rw [h _ μ e hμ]; simp
  · rw [real_inner_comm (b i), mul_assoc μ, ← mul_assoc ε]
    exact mul_le_mul_of_nonneg_right hμ (mul_self_nonneg _)

open Index

omit [CompleteSpace E] in
lemma mod_mul {a b c d : EndE} (h : a ≈ₖ b) (g : c ≈ₖ d) : a * c ≈ₖ b * d :=
  h.comp g

omit [CompleteSpace E] in
lemma mod_pow {a b : EndE} (h : a ≈ₖ b) (n : ℕ) : a ^ n ≈ₖ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact mod_mul ih h

private lemma mod_sum {a b : EndE} {f g : ℕ → EndE} (hf : HasSum f a) (hg : HasSum g b)
    (h : ∀ n, f n ≈ₖ g n) : a ≈ₖ b := by
  apply isClosed_setOfPred_isCompactOperator.mem_of_tendsto (hf.sub hg)
  exact Eventually.of_forall fun s =>
    (compactOperator (RingHom.id ℝ) E E).sum_mem (t := s) (f := fun n => f n - g n) (fun n _ => h n)

lemma mod_signNear {a : EndE} (ha : a ^ 2 ≈ₖ 1)
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (h : ‖(c • a) ^ 2 - 1‖ < 1) :
    signNear (c • a) ≈ₖ a := by
  have hc2 : ‖c ^ 2 - 1‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor
    · linarith [sq_pos_of_pos hc]
    · linarith [pow_le_pow_left₀ hc.le hc' 2]
  have hb : (c • a) ^ 2 - 1 ≈ₖ (c ^ 2 - 1) • 1 := by
    rw [smul_pow, sub_smul, one_smul]
    exact (ha.smul _).sub (.rfl _)
  have hm : absInv (c • a) ≈ₖ absInv c • 1 := by
    apply mod_sum (hasSum_absInv h) ((hasSum_absInv hc2).smul_const _)
    intro n
    have hp := mod_pow hb n
    rw [smul_pow (c ^ 2 - 1), one_pow] at hp
    rw [smul_assoc]
    exact hp.smul _
  unfold signNear
  calc
    _ ≈ₖ (c • a) * (absInv c • 1) := mod_mul (.rfl _) hm
    _ = a := by
      rw [absInv_real (by simpa using hc2), abs_of_pos hc, smul_mul_assoc, mul_smul_comm,
        mul_one, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

end
end Yamabe.TorusCap.Spectrum

end

end OAI
