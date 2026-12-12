module

public import OAI.NumberTheory.Transcendence.Deep.Gauss.PX

/-!
# Lifting evaluation

Isometric evaluation of the Gauss field in a normed ring which is
an integral thickening (e.g., a period ring). Includes Lipschitz
dependence on the lift of the variable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Polynomial
open scoped nonZeroDivisors

variable {k K : Type*} [Field k] [NormedField K]
variable {A : Type*} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]

namespace Gauss

omit [NormOneClass A] [IsUltrametricDist A] in
/-- Multiplication by a unit of norm and inverse norm ≤ 1 preserves norms. -/
theorem norm_mul_eq_of_inverse {x y : A} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : x * y = 1)
    (a : A) : ‖a * x‖ = ‖a‖ := by
  refine le_antisymm ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) hx)) ?_
  simpa only [mul_assoc, h, mul_one] using
    (norm_mul_le (a * x) y).trans (mul_le_of_le_one_right (norm_nonneg _) hy)

omit [NormOneClass A] [IsUltrametricDist A] in
/-- Isometric map of a normed field respects scalar norms. -/
theorem norm_mul_map (φ : K →+* A) (hφ : ∀ x, ‖φ x‖ = ‖x‖) (a : A) (x : K) :
    ‖a * φ x‖ = ‖a‖ * ‖x‖ := by
  refine le_antisymm ((norm_mul_le ..).trans_eq (by rw [hφ])) ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  apply (le_div_iff₀ (norm_pos_iff.mpr hx)).mp
  have h := norm_mul_le (a * φ x) (φ x⁻¹)
  rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hx, map_one, mul_one, hφ, norm_inv,
    ← div_eq_mul_inv] at h
  exact h

theorem norm_eval_ring_le {x : A} (hx : ‖x‖ ≤ 1) {j : k →+* A} (f : k[X]) {B : ℝ}
    (h : ∀ n, ‖j (f.coeff n)‖ ≤ B) :
    ‖f.eval₂ j x‖ ≤ B := by
  rw [eval₂_eq_sum_range]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (h 0))
  exact fun n _ ↦ (norm_mul_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _)
      ((norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) hx))).trans (h n))

theorem pow_sub_le {x y : A} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← sub_add_sub_cancel (x ^ n * x) (x ^ n * y), ← mul_sub, ← sub_mul]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ((norm_mul_le ..).trans ?_)
      ((norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans ih)))
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) hx))

theorem norm_eval_sub_le {x y : A} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    {j : k →+* A} (f : k[X]) {B : ℝ} (h : ∀ n, ‖j (f.coeff n)‖ ≤ B) :
    ‖f.eval₂ j x - f.eval₂ j y‖ ≤ B * ‖x - y‖ := by
  have hB := (norm_nonneg _).trans (h 0)
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hB (norm_nonneg _))
  intro n _
  rw [← mul_sub]
  exact (norm_mul_le ..).trans (mul_le_mul (h n) (pow_sub_le hx hy n) (norm_nonneg _) hB)

end Gauss

namespace IsGauss

variable {ι : k →+* K} {x : K} (hx : IsGauss ι x) (hd : DenseRange hx.evalRat)

include hd in
/-- Lipschitz dependence of isometric maps on image of a Gauss generator. -/
theorem norm_sub_le (f g : K →+* A) (hf : ∀ x, ‖f x‖ = ‖x‖) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (he : f.comp ι = g.comp ι) (y : K) :
    ‖f y - g y‖ ≤ ‖y‖ * ‖f x - g x‖ := by
  have hf' := (AddMonoidHomClass.isometry_of_norm f hf).continuous
  have hg' := (AddMonoidHomClass.isometry_of_norm g hg).continuous
  refine hd.induction_on y (isClosed_le (hf'.sub hg').norm
      (continuous_norm.mul continuous_const)) ?_
  have poly (p : k[X]) : ‖f (p.eval₂ ι x) - g (p.eval₂ ι x)‖ ≤
      ‖p.eval₂ ι x‖ * ‖f x - g x‖ := by
    rw [hom_eval₂, hom_eval₂, he]
    exact Gauss.norm_eval_sub_le (by rw [hf, hx.norm_eq_one]) (by rw [hg, hx.norm_eq_one])
      p (fun n ↦ by rw [RingHom.comp_apply, hg]; exact hx.norm_coeff_le p n)
  intro a
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj k[X]⁰ a
  have hm : hx.evalRat a * q.1.eval₂ ι x = p.eval₂ ι x := by
    simp only [← hx.evalRat_polynomial, ← map_mul]
    exact congrArg hx.evalRat hpq
  let t := hx.evalRat a
  let z := q.1.eval₂ ι x
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr
    ((map_ne_zero_iff _ hx.eval_injective).mpr (nonZeroDivisors.ne_zero q.prop))
  have ht : ‖f (t * z) - g (t * z)‖ ≤ ‖t * z‖ * ‖f x - g x‖ := hm.symm ▸ poly p
  change ‖f t - g t‖ ≤ _
  apply le_of_mul_le_mul_right _ hpos
  have eqn : (f t - g t) * f z = f (t * z) - g (t * z) + g t * (g z - f z) := by
    rw [map_mul, map_mul, sub_mul, mul_sub, sub_add_sub_cancel]
  rw [← Gauss.norm_mul_map f hf, eqn, mul_right_comm ‖t‖, ← norm_mul]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ht ((norm_mul_le ..).trans ?_))
  rw [hg, norm_sub_rev, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (poly _) (norm_nonneg _)

end IsGauss

namespace Gauss

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω]

/-- Unit lifting for a homomorphism to an ultrametric field. -/
structure UnitLift (θ : A →+* Ω) : Prop where
  bound (a) : ‖θ a‖ ≤ ‖a‖
  unit (a) : ‖a‖ ≤ 1 → ‖θ a‖ = 1 → ∃ b, ‖b‖ ≤ 1 ∧ a * b = 1

variable {θ : A →+* Ω} (hθ : UnitLift θ)
variable (j : k →+* A) (hj : ∀ c, ‖j c‖ = ‖θ (j c)‖)

include hθ hj in
omit [NormOneClass A] [IsUltrametricDist A] [IsUltrametricDist Ω] in
private theorem norm_unit (a : A) (ha : ‖a‖ ≤ ‖θ a‖)
    (c : k) (hc : ‖θ a‖ = ‖θ (j c)‖) (hne : θ a ≠ 0) :
    IsUnit a ∧ ∀ b, ‖b * a‖ = ‖b‖ * ‖θ a‖ := by
  have hp := norm_pos_iff.mpr hne
  have ht : ‖θ (j c⁻¹)‖ = ‖θ a‖⁻¹ := by
    rw [hc]
    simp only [← RingHom.comp_apply, map_inv₀, norm_inv]
  have ht' := (hj _).trans ht
  have hs : ‖a * j c⁻¹‖ ≤ 1 := by
    refine (norm_mul_le ..).trans ?_
    rw [ht', ← div_eq_mul_inv, div_le_one hp]
    exact ha
  obtain ⟨u, hu, he⟩ := hθ.unit _ hs (by rw [map_mul, norm_mul, ht, mul_inv_cancel₀ hp.ne'])
  constructor
  · exact isUnit_iff_exists_inv.mpr ⟨j c⁻¹ * u, by rw [← mul_assoc]; exact he⟩
  · intro b
    refine le_antisymm ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))) ?_
    apply (le_div_iff₀ hp).mp
    have h := norm_mul_le (b * a) (j c⁻¹)
    rw [ht', mul_assoc, norm_mul_eq_of_inverse hs hu he, ← div_eq_mul_inv] at h
    exact h

include hθ hj
variable {z : A} (hz : ‖z‖ ≤ 1) (hg : IsGauss (θ.comp j) (θ z))
include hz hg

omit [IsUltrametricDist Ω] in
private theorem norm_eval (f : k[X]) :
    ‖f.eval₂ j z‖ = ‖θ (f.eval₂ j z)‖ := by
  refine le_antisymm (norm_eval_ring_le hz _ (fun n ↦ ?_)) (hθ.bound _)
  rw [hj, hom_eval₂]
  exact hg.norm_coeff_le f n

private theorem norm_eval_unit (f : k[X]) (hf : f ≠ 0) :
    IsUnit (f.eval₂ j z) ∧ ∀ b, ‖b * f.eval₂ j z‖ = ‖b‖ * ‖θ (f.eval₂ j z)‖ := by
  have h : θ (f.eval₂ j z) ∈ hg.closedField := by
    rw [hom_eval₂, ← hg.evalRat_polynomial]
    exact hg.mem_closedField.mpr (subset_closure ⟨_, rfl⟩)
  obtain ⟨c, hc⟩ := hg.norm_eq_const h
  apply norm_unit hθ j hj _ (norm_eval hθ j hj hz hg _).le c hc
  rw [hom_eval₂]
  exact (map_ne_zero_iff _ hg.eval_injective).mpr hf

theorem exists_lift_rat :
    ∃ ψ : RatFunc k →+* A, (∀ c, ψ (RatFunc.C c) = j c) ∧ ψ RatFunc.X = z ∧
      (∀ a, ‖ψ a‖ = ‖θ (ψ a)‖) := by
  have hf (f : k[X]⁰) : IsUnit (eval₂RingHom j z f) :=
    (norm_eval_unit hθ j hj hz hg f (nonZeroDivisors.ne_zero f.prop)).1
  let ψ : RatFunc k →+* A := IsLocalization.lift hf
  have hψ (f : k[X]) : ψ (algebraMap _ _ f) = f.eval₂ j z := IsLocalization.lift_eq _ _
  refine ⟨ψ, fun c ↦ by rw [← RatFunc.algebraMap_C, hψ, eval₂_C],
    by rw [← RatFunc.algebraMap_X, hψ, eval₂_X], ?_⟩
  intro a
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj k[X]⁰ a
  have e : ψ a * q.1.eval₂ j z = p.eval₂ j z := by
    rw [← hψ, ← hψ, ← map_mul]
    exact congrArg ψ hpq
  obtain ⟨hu, hm⟩ := norm_eval_unit hθ j hj hz hg q.1 (nonZeroDivisors.ne_zero q.prop)
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr (hu.map θ).ne_zero)
  rw [← hm, ← norm_mul, ← map_mul, e]
  exact norm_eval hθ j hj hz hg p

omit hg hj in
/-- Lift an evaluation of a Gauss field. -/
theorem exists_lift [CompleteSpace A] {ι : k →+* K} {x : K}
    (hx : IsGauss ι x) (hd : DenseRange hx.evalRat)
    (f : K →+* Ω) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (hj : ∀ c, ‖j c‖ = ‖ι c‖)
    (hc : θ.comp j = f.comp ι) (he : θ z = f x) :
    ∃ φ : K →+* A, (∀ a, ‖φ a‖ = ‖a‖) ∧
      (∀ c, φ (ι c) = j c) ∧ φ x = z ∧
      (∀ a, θ (φ a) = f a) := by
  obtain ⟨ψ, hC, hX, hψ⟩ := exists_lift_rat hθ j
    (fun c ↦ by rw [hj, ← RingHom.comp_apply, hc, RingHom.comp_apply, hf])
    hz (by rw [hc, he]; exact hx.map f hf)
  have h : θ.comp ψ = f.comp hx.evalRat := by
    apply rat_ext
    · intro c
      rw [RingHom.comp_apply, hC, RingHom.comp_apply, hx.evalRat_C]
      exact DFunLike.congr_fun hc c
    · rw [RingHom.comp_apply, hX, RingHom.comp_apply, hx.evalRat_X, he]
  obtain ⟨φ, hφ, he'⟩ := exists_iso_extension _ hd ψ
    (fun a ↦ by rw [hψ, ← RingHom.comp_apply, h, RingHom.comp_apply, hf])
  refine ⟨φ, hφ, fun c ↦ by rw [← hx.evalRat_C, he', hC],
    by rw [← hx.evalRat_X, he', hX], ?_⟩
  have ct : Continuous θ := (AddMonoidHomClass.lipschitz_of_bound θ 1 (by simpa using hθ.bound)).continuous
  intro a
  refine hd.induction_on a (isClosed_eq
    (ct.comp (AddMonoidHomClass.isometry_of_norm φ hφ).continuous)
    (AddMonoidHomClass.isometry_of_norm f hf).continuous) ?_
  intro b
  rw [he']
  exact DFunLike.congr_fun h b

end Gauss
end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.Deep.PX

variable {p : ℕ} [Fact p.Prime]
variable {A : Type*} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]

theorem norm_evalK_sub_le (f g : K p →+* A)
    (hf : ∀ x, ‖f x‖ = ‖x‖) (hg : ∀ x, ‖g x‖ = ‖x‖) (x : K p) :
    ‖f x - g x‖ ≤ ‖x‖ * ‖f (Xk p) - g (Xk p)‖ :=
  (isGauss_Xk p).norm_sub_le (dense_evalRat p) f g hf hg (Subsingleton.elim ..) x

theorem exists_evalK [NormedAlgebra ℚ_[p] A] [CompleteSpace A]
    (θ : A →+* C p) (hθ : Gauss.UnitLift θ)
    (z : A) (hz : ‖z‖ ≤ 1) (he : θ z = Xc p) :
    ∃ φ : K p →+* A, (∀ a, ‖φ a‖ = ‖a‖) ∧ φ (Xk p) = z ∧
      ∀ a, θ (φ a) = algebraMap (K p) (C p) a := by
  obtain ⟨φ, hφ, _, hX, hc⟩ := Gauss.exists_lift hθ
    ((algebraMap ℚ_[p] A).comp (Rat.castHom _)) hz
    (isGauss_Xk p) (dense_evalRat p)
    (algebraMap (K p) (C p)) (norm_algebraMap' _)
    (fun c ↦ by rw [RingHom.comp_apply, norm_algebraMap']; exact (norm_rat p c).symm)
    (Subsingleton.elim ..) he
  exact ⟨φ, hφ, hX, hc⟩

end OAI.NumberTheory.Transcendence.Deep.PX
