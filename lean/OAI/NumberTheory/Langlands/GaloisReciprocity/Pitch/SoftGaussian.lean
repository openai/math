module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Soft
public import Mathlib.Probability.Distributions.Gaussian.Real
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Gaussian flags at moderate norm are tame. -/

public section

open ProbabilityTheory MeasureTheory Real Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

private lemma one_tail (x M : ℝ) {r : ℝ} (hr : 0 < r) (hx : M*r ≤ x) :
    (x - M*r)^2 ≤ 2*r^2*exp (-M) * exp (r⁻¹ * x) := by
  have u : 0 ≤ -M + r⁻¹ * x := by
    rw [add_comm, ← sub_eq_add_neg, sub_nonneg, ← div_eq_inv_mul, le_div_iff₀ hr]
    exact hx
  rw [mul_assoc, ← exp_add]
  have g : (-M + r⁻¹ * x)^2 ≤ 2*exp (-M + r⁻¹ * x) := by
    linarith only [u, quadratic_le_exp_of_nonneg u]
  have v := mul_le_mul_of_nonneg_right g (sq_nonneg r)
  rw [← mul_pow, show (-M + r⁻¹ * x)*r = x - M*r by field_simp; ring] at v
  exact v.trans_eq (by ring)

private lemma both_tails (x : ℝ) {M r : ℝ} (hm : 0 ≤ M) (hr : 0 < r) :
    (x - max (min x (M*r)) (-(M*r)))^2 ≤
      2*r^2*exp (-M) * (exp (r⁻¹ * x) + exp (-r⁻¹ * x)) := by
  rw [mul_add]
  rcases le_total (M*r) x with h | h
  · rw [min_eq_right h, max_eq_left (neg_le_self (by positivity))]
    exact (one_tail x M hr h).trans (le_add_of_nonneg_right (by positivity))
  rw [min_eq_left h]
  rcases le_total (-(M*r)) x with j | j
  · rw [max_eq_left j, sub_self, zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [max_eq_right j, show (x - -(M*r))^2 = (-x - M*r)^2 by ring, neg_mul, ← mul_neg]
  exact (one_tail (-x) M hr (by linarith)).trans (le_add_of_nonneg_left (by positivity))

lemma clip_gaussian {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {F : Score2 L}
    {v : NNReal} (h : F.law = gaussianReal 0 v)
    {M r : ℝ} (hm : 0 ≤ M) (hr : 0 < r) (hv : (v:ℝ) ≤ r^2) :
    dist F (clip (M*r) F) ^ 2 ≤ 12*r^2*exp (-M) := by
  have c := (F.realizes.inf (F.grid.realizes_constant (M*r))).sup
    (F.grid.realizes_constant (-(M*r)))
  change F.grid.Realizes (clip (M*r) F).toScore _ at c
  rw [Score2.dist_eq, F.realizes.d2 c, F.law_grid, Real.sq_sqrt, h]
  · have g (t : ℝ) : Integrable (fun x => exp (t*x)) (gaussianReal 0 v) :=
      integrable_exp_mul_gaussianReal t
    have eq (t : ℝ) :
        (∫ x, exp (t*x) ∂gaussianReal 0 v) = exp (0*t + v*t^2/2) :=
      congrFun mgf_id_gaussianReal t
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (((g r⁻¹).add (g (-r⁻¹))).const_mul (2*r^2*exp (-M)))
      (ae_of_all _ fun x => both_tails x hm hr)) ?_
    rw [integral_const_mul, integral_add' (g _) (g _), eq, eq, neg_sq, zero_mul,
      zero_mul, zero_add]
    have u : v*(r⁻¹)^2 ≤ (1 : ℝ) := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact hv
    have p := (exp_le_exp.mpr (show (v:ℝ)*(r⁻¹)^2/2 ≤ 1 by linarith only [u])).trans
      exp_one_lt_three.le
    exact (mul_le_mul_of_nonneg_left (add_le_add p p) (by positivity)).trans_eq (by ring)
  · exact integral_nonneg fun _ => sq_nonneg _

namespace Frame

open Analysis.Langlands

variable {I : Type} {U : UFrame I} (s : Frame U)

lemma lim_scale : Tendsto (fun i => (s i).M) U.f atTop := by
  refine tendsto_atTop.2 fun t => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have h := (huge_iff.mp s.huge n).le
  ultra at h
  exact h.mono fun _ hi => hn.le.trans hi

lemma negligible_exp : Negligible s.M (U.cls fun i => Real.exp (-(s i).M)) := by
  refine s.m_huge.negligible_iff.mpr fun n => ?_
  rw [← one_div, le_div_iff₀ (pow_pos s.m_huge.pos _), mul_comm]
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp s.lim_scale).eventually
    (ge_mem_nhds zero_lt_one)
  unfold M
  ultra [h] with i hi
  rw [abs_of_pos (exp_pos _)]
  exact hi

lemma soft_gaussian {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
    [∀ i, CutOK (L i)] {F : ∀ i, Score2 (L i)} {r : I → ℝ}
    (hr : 0 < U.cls r) (hr' : Moderate s.M (U.cls r))
    (h : ∀ᶠ i in U.f, ∃ v : NNReal, (F i).law = gaussianReal 0 v ∧ (v:ℝ) ≤ r i ^ 2) :
    s.Soft (fun i => (s i).M * r i) F := by
  have hm := s.lim_scale.eventually (eventually_ge_atTop 0)
  refine ⟨fun i => clip ((s i).M * r i) (F i), ?_, ?_⟩
  · ultra [hr,hm] with i hi hi'
    exact clip_range (mul_nonneg hi' hi.le) _
  · apply CostLE.negligible (s := s) _ (hd_nonneg (s := s))
    apply CostLE.of_sq _ le_rfl
    rw [zero_pow (by decide : 2 ≠ 0)]
    apply CostLE.of_bound
      (((limited_ofNat 12).moderate.mul (hr'.pow 2)).mul_negligible s.negligible_exp)
    rw [zero_add]
    ultra [hr,hm,h] with i hi hi' hi''
    obtain ⟨v,g,l⟩ := hi''
    exact clip_gaussian g hi' hi l

end Frame
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
