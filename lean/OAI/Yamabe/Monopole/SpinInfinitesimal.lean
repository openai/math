module

public import OAI.Yamabe.Manifolds.Lie.GeneralLinear
public import OAI.Yamabe.Monopole.SpinLie
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace OAI

/-! Spin connection normalization. -/

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe.Monopole.SO4
open Manifolds
open scoped Quaternion RealInnerProductSpace

local notation "Q" => E4.quat
local notation "I" => ImaginaryQuaternion.quat
local notation "e" => E4.basis

local notation "D" => (gl.dLie : Lie SO4 →L[ℝ] E4 →L[ℝ] E4)

private lemma hd (X : Lie SO4) (x : E4) :
    HasDerivAt (fun t : ℝ => Q (val (Lie.exp SO4 (t • X)) x)) (Q (D X x)) 0 := by
  change HasDerivAt (fun t : ℝ => Q ((gl (Lie.exp SO4 (t • X)) : E4 →L[ℝ] E4) x)) _ _
  simp only [gl.map_exp, map_smul, Lie.exp_gl]
  have h : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • D X)) (D X) 0 := by
    simpa using hasDerivAt_exp_smul_const (D X) (0 : ℝ)
  let A := E4.quat.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.apply ℝ E4 x)
  exact A.hasFDerivAt.comp_hasDerivAt 0 h

private lemma quat_exp (X : Lie SO4) (x : E4) (t : ℝ) :
    Q (val (Lie.exp SO4 (t • X)) x) =
    NormedSpace.exp (t • I X.2) * Q x * star (NormedSpace.exp (t • I X.1)) := by
  rw [exp_def, Spin4.quat_rot, Lie.exp_prod]
  change (Sp1.exp (t • X.2) : ℍ) * Q x * star (Sp1.exp (t • X.1) : ℍ) = _
  rw [Sp1.coe_exp, Sp1.coe_exp, map_smul, map_smul]

lemma quat_gl_dLie (X : Lie SO4) (x : E4) :
    Q (D X x) = I X.2 * Q x - Q x * I X.1 := by
  apply (hd X x).unique
  simp only [quat_exp]
  have : StarModule ℝ ℍ := ⟨fun r x => by ext <;> simp⟩
  have h := ((hasDerivAt_exp_smul_const (I X.2) (0:ℝ)).mul_const (Q x)).mul
    (hasDerivAt_exp_smul_const (I X.1) (0:ℝ)).star
  simpa [sub_eq_add_neg] using! h

lemma positive_sum (X : Lie SO4) :
    I X.1 = (-1/4:ℝ) • ∑ a, star (Q (e a)) * Q (D X (e a)) := by
  have hu (a : Fin 4) : star (Q (e a)) * Q (e a) = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]; simp
  simp only [quat_gl_dLie, mul_sub, ← mul_assoc, hu, one_mul, Finset.sum_sub_distrib,
    Spin4.sum_star_mul_mul, ImaginaryQuaternion.quat_re, mul_zero, Quaternion.coe_zero, zero_sub,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  module

lemma negative_sum (X : Lie SO4) :
    I X.2 = (-1/4:ℝ) • ∑ a, Q (e a) * star (Q (D X (e a))) := by
  have hu (a : Fin 4) : Q (e a) * star (Q (e a)) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]; simp
  simp only [quat_gl_dLie, star_sub, star_mul, ImaginaryQuaternion.star_quat, mul_sub, ← mul_assoc,
    hu, one_mul, mul_neg, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Spin4.sum_mul_mul_star, ImaginaryQuaternion.quat_re, mul_zero, Quaternion.coe_zero, neg_zero, sub_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  module

/-- Positive spin action as a Clifford contraction of the frame rotation. -/
lemma positive_eq_sum (X : Lie SO4) :
    I X.1 = (-1/4:ℝ) •
      ∑ a, ∑ b, ⟪D X (e a), e b⟫ • (star (Q (e a)) * Q (e b)) := by
  rw [positive_sum]
  simp only [← mul_smul_comm, ← Finset.mul_sum, ← map_smul, ← map_sum]
  simp

/-- Negative spin action as a Clifford contraction of the frame rotation. -/
lemma negative_eq_sum (X : Lie SO4) :
    I X.2 = (-1/4:ℝ) •
      ∑ a, ∑ b, ⟪D X (e a), e b⟫ • (Q (e a) * star (Q (e b))) := by
  rw [negative_sum]
  change (-1/4:ℝ) • ∑ a, Q (e a) * Sp1.qstar (Q (D X (e a))) =
    (-1/4:ℝ) • ∑ a, ∑ b, ⟪D X (e a), e b⟫ • (Q (e a) * Sp1.qstar (Q (e b)))
  simp only [← mul_smul_comm, ← Finset.mul_sum, ← map_smul, ← map_sum]
  simp

lemma injective_gl_dLie : Function.Injective D := by
  intro X Y h
  apply Prod.ext
  · apply ImaginaryQuaternion.quat_injective
    rw [positive_sum, positive_sum Y, h]
  · apply ImaginaryQuaternion.quat_injective
    rw [negative_sum, negative_sum Y, h]

/-- Lie element rotating a plane. -/
def planeGen (x y : E4) : Lie SO4 :=
  (1/2:ℝ) • ((ImaginaryQuaternion.im (star (Q y) * Q x), ImaginaryQuaternion.im (Q y * star (Q x))) : ImaginaryQuaternion × ImaginaryQuaternion)

private lemma trace_pair (x y : E4) :
    Q y * star (Q x) + Q x * star (Q y) = ((2 * ⟪x,y⟫ : ℝ) : ℍ) := by
  rw [← E4.quat.inner_map_map, Quaternion.inner_def, ← Quaternion.star_add_self', star_mul, star_star]

private lemma trace_pair' (x y : E4) :
    star (Q x) * Q y + star (Q y) * Q x = ((2 * ⟪x,y⟫ : ℝ) : ℍ) := by
  rw [← E4.quat.inner_map_map, Quaternion.inner_def,
    show (Q x * star (Q y)).re = (star (Q y) * Q x).re by simp [mul_comm],
    ← Quaternion.star_add_self', star_mul, star_star]

private lemma plane_diff (x y z : E4) :
    Q y * star (Q x) * Q z - Q z * (star (Q y) * Q x) =
    (2 * ⟪x,z⟫) • Q y - (2 * ⟪y,z⟫) • Q x := by
  rw [← Quaternion.mul_coe_eq_smul, ← Quaternion.coe_mul_eq_smul, ← trace_pair', ← trace_pair]
  rw [mul_add, add_mul]
  simp only [mul_assoc]
  abel

private lemma quat_im (q : ℍ) : I (ImaginaryQuaternion.im q) = q - q.re := by ext <;> simp

lemma gl_dLie_planeGen (x y z : E4) :
    D (planeGen x y) z = ⟪x,z⟫ • y - ⟪y,z⟫ • x := by
  apply E4.quat.injective
  rw [quat_gl_dLie, map_sub, map_smul, map_smul]
  change I ((1/2:ℝ) • ImaginaryQuaternion.im (Q y * star (Q x))) * Q z -
    Q z * I ((1/2:ℝ) • ImaginaryQuaternion.im (star (Q y) * Q x)) = _
  have hr : (star (Q y) * Q x).re = (Q y * star (Q x)).re := by simp
  rw [map_smul, map_smul, quat_im, quat_im, hr, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, sub_mul, mul_sub, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
    sub_sub_sub_cancel_right, plane_diff]
  module

lemma surj_gl_dLie (A : E4 →L[ℝ] E4)
    (h : ∀ x y, ⟪A x,y⟫ + ⟪x,A y⟫ = 0) : ∃ X, D X = A := by
  refine ⟨(1/2:ℝ) • ∑ i, planeGen (e i) (A (e i)), ?_⟩
  ext x : 1
  have ha y : ⟪A y,x⟫ = -⟪y,A x⟫ := eq_neg_of_add_eq_zero_left (h y x)
  rw [map_smul, map_sum, smul_apply, sum_apply]
  change (1/2:ℝ) • ∑ i, D (planeGen (e i) (A (e i))) x = A x
  simp only [gl_dLie_planeGen, ha, neg_smul, sub_neg_eq_add, ← map_smul A,
    Finset.sum_add_distrib, ← map_sum A, OrthonormalBasis.sum_repr']
  module

end Yamabe.Monopole.SO4

end

end OAI
