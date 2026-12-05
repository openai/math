module

public import OAI.Yamabe.Monopole.SpinCore
public import OAI.Yamabe.Monopole.SpinFormsDef
public import OAI.Yamabe.Monopole.QuaternionAd

namespace OAI

/-! Tensor structure of self-dual components values. -/

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe.Monopole.DualityComponents

open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E]

local notation "Mat" => DualityComponents ℝ →L[ℝ] DualityComponents ℝ

lemma sum_coord_unit (t : DualityComponents ℝ) : ∑ i, t i • unitVec i = t := by
  ext; simp

@[simp] lemma dot_real (t u : DualityComponents ℝ) : dot t u = ⟪t,u⟫ := by
  simp [dot_apply, inner_eq_sum]

section
variable [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def pureTensor (t : DualityComponents ℝ) (x : E) : DualityComponents E := ofFun (fun i => t i • x)

@[simp] lemma pureTensor_apply (t : DualityComponents ℝ) (x : E) (i : Fin 3) :
    pureTensor t x i = t i • x := rfl

lemma sum_pure (x : DualityComponents E) : ∑ i, pureTensor (unitVec i) (x i) = x := by
  ext; simp

lemma dot_pure (t u : DualityComponents ℝ) (x : E) :
    dot (pureTensor t x) u = ⟪t,u⟫ • x := by
  simp [dot_apply, smul_smul, inner_eq_sum, Finset.sum_smul]

/-- Act by a matrix in self-dual components coordinates (on the left tensor factor). -/
def mix : (Mat) →L[ℝ] DualityComponents E →L[ℝ] DualityComponents E :=
  LinearMap.toContinuousLinearMap {
    toFun A := piL (fun i => ∑ j, (A (unitVec j) i) • proj j)
    map_add' := by intros; ext; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [smul_smul, Finset.smul_sum]
  }

lemma mix_apply (A : Mat) (x : DualityComponents E) (i : Fin 3) :
    mix A x i = ∑ j, A (unitVec j) i • x j := by
  change (∑ j, A (unitVec j) i • proj j) x = _
  simp

@[simp] lemma mix_real (A : Mat) (t : DualityComponents ℝ) : mix A t = A t := by
  nth_rw 2 [← sum_coord_unit t]
  ext; simp [mix_apply, mul_comm]

@[simp] lemma mix_pure (A : Mat) (t : DualityComponents ℝ) (x : E) :
    mix A (pureTensor t x) = pureTensor (A t) x := by
  rw [← mix_real A t]
  ext i
  rw [mix_apply, pureTensor_apply, mix_apply, Finset.sum_smul]
  simp [smul_smul]

lemma mix_mapL (A : Mat) (T : E →L[ℝ] F) (x : DualityComponents E) :
    mix A (mapL T x) = mapL T (mix A x) := by
  ext; simp [mix_apply]

lemma mix_one (x : DualityComponents E) : mix 1 x = x := by ext; simp [mix_apply]

lemma mix_mul (A B : Mat) (x : DualityComponents E) :
    mix (A * B) x = mix A (mix B x) := by
  rw [← sum_pure x]; simp

end

section
variable [InnerProductSpace ℝ E]

lemma inner_pure (t u : DualityComponents ℝ) (x y : E) :
    ⟪pureTensor t x, pureTensor u y⟫ = ⟪t,u⟫ * ⟪x,y⟫ := by
  simp [inner_eq_sum, real_inner_smul_left, real_inner_smul_right,
    Finset.sum_mul, mul_assoc, mul_left_comm]

lemma inner_mix (A : Mat) (hA : ∀ t u, ⟪A t,A u⟫ = ⟪t,u⟫) (x y : DualityComponents E) :
    ⟪mix A x, mix A y⟫ = ⟪x,y⟫ := by
  rw [← sum_pure x, ← sum_pure y]
  simp only [map_sum, sum_inner, inner_sum, mix_pure, inner_pure, hA]

lemma norm_mix (A : Mat) (hA : ∀ t u, ⟪A t,A u⟫ = ⟪t,u⟫) (x : DualityComponents E) :
    ‖mix A x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, inner_mix _ hA, ← norm_eq_sqrt_real_inner]

end

lemma dot_mix [NormedSpace ℝ E] (A : Mat) (hA : ∀ t u, ⟪A t,A u⟫ = ⟪t,u⟫)
    (x : DualityComponents E) (t : DualityComponents ℝ) :
    dot (mix A x) (A t) = dot x t := by
  rw [← sum_pure x]
  simp only [map_sum, _root_.sum_apply, mix_pure, dot_pure, hA]

/-! ### Identification with axes -/

/-- Axis identification: basis corresponds to i,j,−k. -/
def axes : DualityComponents ℝ ≃ₗᵢ[ℝ] ImaginaryQuaternion where
  toFun t := ImaginaryQuaternion.mk (t 0) (-t 2) (t 1)
  invFun x := mk (x 0) (x 2) (-x 1)
  left_inv := by intro; simp
  right_inv := by intro; simp
  map_add' := by intros; ext i; fin_cases i <;> simp [add_comm]
  map_smul' := by intros; ext i; fin_cases i <;> simp
  norm_map' := by
    intro t
    change ‖ImaginaryQuaternion.mk _ _ _‖ = _
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner t, ImaginaryQuaternion.inner_def, inner_eq_sum]
    simp [Fin.sum_univ_three]
    ring_nf

@[simp] lemma axes_apply (t : DualityComponents ℝ) (i : Fin 3) :
    axes t i = ![t 0, -t 2, t 1] i := rfl

@[simp] lemma axes_symm_apply (x : ImaginaryQuaternion) (i : Fin 3) :
    axes.symm x i = ![x 0, x 2, -x 1] i := rfl

/-- Conjugating action on the axes. -/
def spinMat : Sp1 →* (Mat) where
  toFun g := ((axes.trans (Sp1.ad g)).trans axes.symm).toContinuousLinearEquiv
  map_one' := by ext t : 1; simp
  map_mul' := by intros; ext t : 1; simp; rfl

lemma spinMat_apply (g : Sp1) (t : DualityComponents ℝ) :
    spinMat g t = axes.symm (Sp1.ad g (axes t)) := rfl

@[simp] lemma axes_spinMat (g : Sp1) (t : DualityComponents ℝ) :
    axes (spinMat g t) = Sp1.ad g (axes t) := axes.apply_symm_apply _

@[simp] lemma inner_spinMat (g : Sp1) (t u : DualityComponents ℝ) :
    ⟪spinMat g t, spinMat g u⟫ = ⟪t,u⟫ := by simp [spinMat_apply]

@[simp] lemma spinMat_neg (g : Sp1) : spinMat (-g) = spinMat g := by
  ext t : 1
  apply axes.injective
  apply ImaginaryQuaternion.quat_injective
  simp [Sp1.quat_ad]

variable [NormedSpace ℝ E]

def spinL : Sp1 →* (DualityComponents E →L[ℝ] DualityComponents E) where
  toFun g := mix (spinMat g)
  map_one' := by rw [map_one]; ext x : 1; exact mix_one x
  map_mul' := by intros; rw [map_mul]; ext x : 1; exact mix_mul ..

lemma spinL_eq (g : Sp1) (x : DualityComponents E) : spinL g x = mix (spinMat g) x := rfl

lemma norm_mapL [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (hT : ∀ x, ‖T x‖ = ‖x‖) (x : DualityComponents E) :
    ‖mapL T x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sum, norm_sq_eq_sum]
  simp [hT]

/-! ### Spin action on basis forms -/

open scoped Quaternion
open Yamabe.E4 (quat)

lemma fieldPlus_quat (v : Fin 2 → E4) :
    ImaginaryQuaternion.quat (axes (fieldPlus v)) =
    star (quat (v 0)) * quat (v 1) - (⟪v 0,v 1⟫ : ℍ) := by
  simp only [fieldPlus, fieldE, fieldM, ContinuousAlternatingMap.add_apply,
    packThree_apply, ContinuousAlternatingMap.neg_apply, area_apply]
  ext <;> simp [E4.inner_eq_sum, Fin.sum_univ_four] <;> ring

lemma fieldMinus_quat (v : Fin 2 → E4) :
    ImaginaryQuaternion.quat (axes (fieldMinus v)) =
    quat (v 1) * star (quat (v 0)) - (⟪v 0,v 1⟫ : ℍ) := by
  simp only [fieldMinus, fieldE, fieldM, ContinuousAlternatingMap.sub_apply,
    packThree_apply, ContinuousAlternatingMap.neg_apply, area_apply]
  ext <;> simp [E4.inner_eq_sum, Fin.sum_univ_four] <;> ring

private lemma conj_real (g : Sp1) (r : ℝ) :
    (g : ℍ) * (r : ℍ) * star (g : ℍ) = r := by
  rw [Quaternion.mul_coe_eq_smul, smul_mul_assoc, Sp1.mul_star,
    ← Quaternion.coe_mul_eq_smul, mul_one]

private lemma cancel (g : Sp1) (x : ℍ) :
    star (g : ℍ) * ((g : ℍ) * x) = x := by rw [← mul_assoc, Sp1.star_mul_self, one_mul]

lemma fieldPlus_coverHom (s : Spin4) (v : Fin 2 → E4) :
    fieldPlus (SO4.val (Spin4.coverHom s) ∘ v) = spinMat s.1 (fieldPlus v) := by
  apply axes.injective
  apply ImaginaryQuaternion.quat_injective
  rw [axes_spinMat, Sp1.quat_ad, fieldPlus_quat, fieldPlus_quat, mul_sub, sub_mul, conj_real]
  simp only [Function.comp_apply, LinearIsometryEquiv.inner_map_map, Spin4.quat_coverHom,
    star_mul, star_star, mul_assoc, cancel]

lemma fieldMinus_coverHom (s : Spin4) (v : Fin 2 → E4) :
    fieldMinus (SO4.val (Spin4.coverHom s) ∘ v) = spinMat s.2 (fieldMinus v) := by
  apply axes.injective
  apply ImaginaryQuaternion.quat_injective
  rw [axes_spinMat, Sp1.quat_ad, fieldMinus_quat, fieldMinus_quat, mul_sub, sub_mul, conj_real]
  simp only [Function.comp_apply, LinearIsometryEquiv.inner_map_map, Spin4.quat_coverHom,
    star_mul, star_star, mul_assoc, cancel]

end Yamabe.Monopole.DualityComponents

end

end OAI
