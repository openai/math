module

public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination

/-!
# Extracting an approximate increment equation with Gauss norms

In a finite equivariant family of polynomials `F a`, suppose going from `a` to `b`
approximately multiplies `F` by `1+X`. Then it approximately *adds* 1 to

`(1 + X) F' / F`,

whose norm costs at most the inverse radius, however small or large `F` is. This
observation combines with a common denominator and a coefficient extraction
to give a controlled approximate increment in the ground field.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local.Sen

open Polynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {R : ℝ} (hR : 1 ≤ R)

private abbrev absK (K : Type*) [NormedField K] : AbsoluteValue K ℝ :=
  IsAbsoluteValue.toAbsoluteValue norm

private theorem nonarch_absK : IsNonarchimedean (absK K) :=
  IsUltrametricDist.isNonarchimedean_norm

/-- Gauss absolute value for radius `R⁻¹`. -/
public def gauss : AbsoluteValue K[X] ℝ :=
  have := gaussNorm_isAbsoluteValue (nonarch_absK (K := K)) (inv_pos.mpr <| zero_lt_one.trans_le hR)
  IsAbsoluteValue.toAbsoluteValue (gaussNorm (absK K) R⁻¹)

public theorem nonarch_gauss : IsNonarchimedean (gauss (K := K) hR) :=
  isNonarchimedean_gaussNorm _ nonarch_absK (show 0 ≤ R⁻¹ by positivity)

public theorem coeff_gauss (f : K[X]) (i : ℕ) :
    ‖f.coeff i‖ * R⁻¹ ^ i ≤ gauss hR f :=
  f.le_gaussNorm (absK K) (show 0 ≤ R⁻¹ by positivity) i

public theorem gauss_C (a : K) : gauss hR (C a) = ‖a‖ :=
  gaussNorm_C (absK K) _ a

public theorem gauss_X : gauss hR (X : K[X]) = R⁻¹ := by
  rw [← monomial_one_one_eq_X]
  exact (gaussNorm_monomial (absK K) _ _ _).trans (by simp)

private theorem attain (f : K[X]) : ∃ i, gauss hR f = ‖f.coeff i‖ * R⁻¹ ^ i :=
  f.exists_eq_gaussNorm (absK K) _

public theorem gauss_one_add_X :
    gauss hR (1 + X : K[X]) ≤ 1 := by
  apply (nonarch_gauss hR _ _).trans
  rw [map_one, gauss_X]
  exact max_le le_rfl (inv_le_one_of_one_le₀ hR)

private def D (f : K[X]) := (1 + X) * derivative f

private theorem gauss_D_le (f : K[X]) :
    gauss hR (D f) ≤ R * gauss hR f := by
  rw [D, map_mul]
  refine (mul_le_of_le_one_left ((gauss hR).nonneg _) (gauss_one_add_X hR)).trans ?_
  obtain ⟨i, h⟩ := attain hR (derivative f)
  rw [h, coeff_derivative, norm_mul]
  rw [← Nat.cast_add_one, ← inv_mul_le_iff₀ (show 0 < R by positivity),
    mul_left_comm, ← pow_succ']
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one ..)) (by positivity)).trans (coeff_gauss hR _ _)

/-- Clearing a shared denominator gives the logarithmic-difference estimate. -/
private theorem gauss_difference {f g P Q H : K[X]}
    (hf : P * f = H * D f) (hg : Q * g = H * D g)
    (hP : gauss hR P ≤ R * gauss hR H) (h1 : 1 ≤ gauss hR g) :
    gauss hR (Q - P - H) ≤ R * gauss hR (g - (1 + X)*f) * gauss hR H := by
  set δ := g - (1 + X)*f
  have hid : (Q - P - H)*g = H * D δ - (P + H)*δ := by
    unfold D δ at *
    rw [_root_.map_sub, derivative_mul, _root_.map_add, derivative_one, derivative_X]
    linear_combination hg - (1 + X)*hf
  have hn (a : K[X]) := (gauss hR).nonneg a
  apply (le_mul_of_one_le_right (hn _) h1).trans
  rw [← _root_.map_mul, hid, sub_eq_add_neg (H * _)]
  apply (nonarch_gauss hR _ _).trans
  rw [AbsoluteValue.map_neg, _root_.map_mul, _root_.map_mul]
  apply max_le
  · rw [mul_comm _ (gauss hR H)]
    exact mul_le_mul_of_nonneg_left (gauss_D_le hR δ) (hn H)
  · rw [mul_right_comm R]
    apply mul_le_mul_of_nonneg_right _ (hn δ)
    exact (nonarch_gauss hR _ _).trans (max_le hP (le_mul_of_one_le_left (hn H) hR))

/-- Controlled approximate increment, respecting symmetries of the family. -/
public theorem dlog_increment {A : Type*} [Fintype A] (F : A → K[X])
    (hF : ∀ a, 1 ≤ gauss hR (F a)) :
    ∃ y : A → K, (∀ a, ‖y a‖ ≤ R) ∧
      (∀ a b, ‖y b - y a - 1‖ ≤ R * gauss hR (F b - (1 + X)*F a)) ∧
      (∀ (g : K →+* K) (σ : Equiv.Perm A),
        (∀ a, (F a).map g = F (σ a)) → ∀ a, g (y a) = y (σ a)) := by
  let H := ∏ a, F a
  have hFp a := zero_lt_one.trans_le (hF a)
  have hFn a := (gauss hR).pos_iff.mp (hFp a)
  have hH : 0 < gauss hR H :=
    (gauss hR).pos (Finset.prod_ne_zero_iff.mpr fun a _ => hFn a)
  have hP (a) : ∃ P, P * F a = H * D (F a) := by
    have : F a ∣ H := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    obtain ⟨P, h⟩ := dvd_mul_of_dvd_left this (D (F a))
    exact ⟨P, (mul_comm ..).trans h.symm⟩
  choose P hP using hP
  have hnorm (a) : gauss hR (P a) ≤ R * gauss hR H := by
    apply le_of_mul_le_mul_right _ (hFp a)
    rw [← _root_.map_mul, hP, _root_.map_mul, mul_comm R, mul_assoc]
    exact mul_le_mul_of_nonneg_left (gauss_D_le hR _) hH.le
  obtain ⟨i, hi⟩ := attain hR H
  rw [hi] at hH
  have hi' : 0 < ‖H.coeff i‖ := pos_of_mul_pos_left hH (by positivity)
  have coeff_le (Q : K[X]) {b} (h : gauss hR Q ≤ b * gauss hR H) :
      ‖Q.coeff i / H.coeff i‖ ≤ b := by
    rw [hi, ← mul_assoc] at h
    rw [norm_div, div_le_iff₀ hi']
    exact le_of_mul_le_mul_right ((coeff_gauss hR Q i).trans h) (by positivity)
  refine ⟨fun a => (P a).coeff i / H.coeff i, fun a => coeff_le _ (hnorm a), ?_, ?_⟩
  · intro a b
    simpa only [coeff_sub, sub_div, div_self (norm_pos_iff.mp hi')] using coeff_le _
      (gauss_difference hR (hP a) (hP b) (hnorm a) (hF b))
  · intro g σ h a
    have hH' : H.map g = H := by
      rw [show H = ∏ i, F i from rfl, Polynomial.map_prod]
      simp_rw [h]
      exact Equiv.prod_comp σ F
    have hp : (P a).map g = P (σ a) := by
      apply mul_right_cancel₀ (hFn (σ a))
      rw [hP, ← h, ← Polynomial.map_mul, hP, Polynomial.map_mul, hH']
      simp [D, derivative_map]
    rw [map_div₀, ← coeff_map, ← coeff_map, hH', hp]


/-! ## Bounds for the p-power wrap-around error -/

private theorem step {A : Type*} [CommRing A] [Nontrivial A] (v : AbsoluteValue A ℝ)
    (hv : IsNonarchimedean v) (x : A) (hx : v x ≤ 1) (p : ℕ) :
    v (x^p - 1) ≤ max (v (x - 1)) (v p) * v (x - 1) := by
  rw [← geom_sum_mul, _root_.map_mul]
  refine mul_le_mul_of_nonneg_right ?_ (v.nonneg _)
  rw [show ∑ i ∈ Finset.range p, x ^ i =
    ∑ i ∈ Finset.range p, (x ^ i - 1) + (p : A) by simp [Finset.sum_sub_distrib]]
  apply (hv ..).trans
  apply max_le_max _ le_rfl
  rcases p with _ | p
  · simp
  apply (hv.apply_sum_le_sup Finset.nonempty_range_add_one).trans
  refine Finset.sup'_le _ _ fun i _ => ?_
  rw [← geom_sum_mul, _root_.map_mul]
  apply mul_le_of_le_one_left (v.nonneg _)
  rcases i with _ | i
  · simp
  apply (hv.apply_sum_le_sup Finset.nonempty_range_add_one).trans
  refine Finset.sup'_le _ _ fun j _ => ?_
  rw [_root_.map_pow]
  exact pow_le_one₀ (v.nonneg _) hx

/-- Gauss size of the error when going around the cyclic group. -/
@[expose] public def wrap (K : Type*) [NormedField K] [IsUltrametricDist K]
    {R : ℝ} (hR : 1 ≤ R) (p k : ℕ) : ℝ :=
  gauss hR ((1 + X : K[X]) ^ p ^ k - 1)

private theorem wrap_zero (p : ℕ) :
    wrap K hR p 0 = R⁻¹ := by simp [wrap, gauss_X]

private theorem wrap_succ {p k : ℕ} {a b : ℝ}
    (ha : wrap K hR p k ≤ a) (hb : a ≤ b) (hp : ‖(p : K)‖ ≤ b) :
    wrap K hR p (k+1) ≤ b * a := by
  rw [wrap, pow_succ, pow_mul]
  apply (step _ (nonarch_gauss hR) _ _ p).trans
  · refine mul_le_mul (max_le (ha.trans hb) ?_) ha ((gauss hR).nonneg _)
      ((norm_nonneg _).trans hp)
    rw [← map_natCast (C : K →+* K[X]), gauss_C]
    exact hp
  · rw [_root_.map_pow]
    exact pow_le_one₀ ((gauss hR).nonneg _) (gauss_one_add_X hR)

/-- For fixed small `R`, decay to zero. -/
public theorem wrap_linear (p k : ℕ) (hp : ‖(p : K)‖ ≤ R⁻¹) :
    wrap K hR p k ≤ (R ^ (k+1))⁻¹ := by
  induction k with
  | zero => simp [wrap_zero]
  | succ k ih =>
    rw [pow_succ, mul_inv_rev]
    exact wrap_succ hR ih (inv_anti₀ (by positivity)
      (le_self_pow₀ hR (by omega))) hp

/-- For `R` near one, a much faster initial decay. -/
public theorem wrap_exponential (p k : ℕ) (hp : ‖(p : K)‖ ≤ (R ^ 2 ^ k)⁻¹) :
    wrap K hR p k ≤ (R ^ 2 ^ k)⁻¹ := by
  induction k with
  | zero => simp [wrap_zero]
  | succ k ih =>
    have hp' : ‖(p : K)‖ ≤ (R ^ 2 ^ k)⁻¹ :=
      hp.trans (inv_anti₀ (by positivity)
        (pow_le_pow_right₀ hR (pow_le_pow_right₀ (by decide) (Nat.le_succ _))))
    rw [pow_succ, pow_mul, sq, mul_inv_rev]
    exact wrap_succ hR (ih hp') le_rfl hp'

end OAI.NumberTheory.Transcendence.Arith.Local.Sen
