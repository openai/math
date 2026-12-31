module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Steps.Gaussian
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Extending step actions
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Steps

namespace Extension

open Complex

variable {R : Type} [CommRing R]
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [NormedSpace ℚ B]
variable (f : LCQ R →+* B)

private def tint : LCQ R × LCQ R →ₗ[ℚ] B where
  toFun x := f x.1 + I • f x.2
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]
    abel
  map_smul' := by
    intro q x
    simp only [Prod.smul_fst, Prod.smul_snd, map_rat_smul, RingHom.id_apply, smul_add]
    rw [smul_comm I q]

variable [CompleteSpace B]

private def L : Steps (PrimeSpectrum R) →L[ℚ] B :=
  (tint f).extendOfNorm (gauss R)

variable (hf : ∀ x, ‖f x‖ ≤ ‖x‖)
include hf

private theorem L_gauss (x) : L f (gauss R x) = f x.1 + I • f x.2 := by
  change _ = tint f x
  refine LinearMap.extendOfNorm_eq dense_gauss ⟨2, fun y => ?_⟩ x
  rw [two_mul]
  refine (norm_add_le _ (I • f y.2)).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  have h := le_norm_gauss y
  rw [Prod.norm_def, max_le_iff] at h
  exact add_le_add ((hf _).trans h.1) ((hf _).trans h.2)

private theorem L_ofLCQ (x) : L f (ofLCQ x) = f x := by
  rw [← gauss_fst, L_gauss f hf, map_zero, smul_zero, add_zero]

omit hf in
private theorem mul_shape {D : Type*} [Ring D] [Algebra ℂ D] (a b c d : D) :
    (a + I • b) * (c + I • d) = (a*c - b*d) + I • (a*d + b*c) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_smul, I_mul_I, neg_smul, one_smul, smul_add]
  abel

private theorem L_mul (x y) : L f (x*y) = L f x * L f y := by
  refine dense_gauss.induction_on₂
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun p q => ?_) x y
  let r := (p.1*q.1 - p.2*q.2, p.1*q.2+p.2*q.1)
  have e : gauss R p * gauss R q = gauss R r := by
    simp only [gauss, r, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_mul, map_add]
    exact mul_shape ..
  rw [e, L_gauss f hf, L_gauss f hf, L_gauss f hf]
  simp only [r, map_sub, map_mul, map_add]
  exact (mul_shape ..).symm

private theorem L_scalar (z : ℂ) : L f (algebraMap ℂ _ z) = algebraMap ℂ _ z := by
  have hr (r : ℝ) : L f (algebraMap ℂ _ (r:ℂ)) = algebraMap ℂ _ (r:ℂ) := by
    refine Rat.denseRange_cast.induction_on r (isClosed_eq (by fun_prop) (by fun_prop))
      fun q => ?_
    simp only [Complex.ofReal_ratCast]
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rw [Rat.cast_smul_eq_qsmul, Rat.cast_smul_eq_qsmul, map_smul]
    congr 1
    rw [← map_one (ofLCQ (R := R)), L_ofLCQ f hf, map_one]
  have hi : L f (algebraMap ℂ _ I) = algebraMap ℂ _ I := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rw [← map_one (ofLCQ (R := R)), ← gauss_snd, L_gauss f hf, map_zero, map_one, zero_add]
  rw [← re_add_im z]
  simp only [map_add, map_mul, L_mul f hf, hr, hi]

end Extension

variable {R : Type} [CommRing R]
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

open Extension

/-- A bounded LCQ-action extends to a continuous Steps-action. -/
public theorem extendsLCQ (f : LCQ R →+* B) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    ∃ F : Steps (PrimeSpectrum R) →ₐ[ℂ] B, Continuous F ∧ ∀ x, F (ofLCQ x) = f x := by
  let : NormedSpace ℚ B := NormedSpace.restrictScalars ℚ ℂ B
  refine ⟨{
    toFun := L f
    map_one' := by rw [← map_one (ofLCQ (R := R)), L_ofLCQ f hf, map_one]
    map_zero' := map_zero _
    map_add' := map_add _
    map_mul' := L_mul f hf
    commutes' := L_scalar f hf
  }, (L f).continuous, L_ofLCQ f hf⟩

/-- Star version. -/
public theorem extendsLCQStar [StarRing B] [StarModule ℂ B] [ContinuousStar B]
    (f : LCQ R →+* B) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (hs : ∀ x, star (f x) = f x) :
    ∃ F : Steps (PrimeSpectrum R) →⋆ₐ[ℂ] B, ∀ x, F (ofLCQ x) = f x := by
  obtain ⟨F,c,h⟩ := extendsLCQ f hf
  refine ⟨⟨F, fun x => ?_⟩, h⟩
  refine dense_gauss.induction_on x
    (isClosed_eq (c.comp continuous_star) (continuous_star.comp c)) fun p => ?_
  change F (star (gauss R p)) = star (F (gauss R p))
  simp only [gauss, LinearMap.coe_mk, AddHom.coe_mk, star_add, star_smul, star_ofLCQ,
    map_add, map_smul, h, hs]

end OAI.NumberTheory.Langlands.FundamentalCurve.Steps
