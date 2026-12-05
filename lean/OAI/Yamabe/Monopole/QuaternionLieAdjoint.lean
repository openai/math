module

public import OAI.Yamabe.Monopole.QuaternionGroup
public import OAI.Yamabe.Monopole.QuaternionAd
public import OAI.Yamabe.Manifolds.Lie.Adjoint

namespace OAI

/-!
# Identification of adjoint and bracket
-/

namespace Yamabe.Monopole.Sp1

open Manifolds ImaginaryQuaternion
open scoped Quaternion

private theorem exp_path {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (a : A) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • a)) a 0 := by
  have h : HasDerivAt (fun t : ℝ => t • a) a 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const a)
  have he := hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
  exact (show HasFDerivAt NormedSpace.exp (ContinuousLinearMap.id ℝ A) ((0:ℝ) • a)
    from by rw [zero_smul]; exact he.hasFDerivAt).comp_hasDerivAt _ h

public theorem exp_deriv (v : ImaginaryQuaternion) :
    HasDerivAt (fun t : ℝ => (Lie.exp Sp1 (t • v) : ℍ)) (quat v) 0 := by
  simp_rw [lie_exp, coe_exp, map_smul]
  exact exp_path _

public theorem lie_Ad_apply (g : Sp1) (v : ImaginaryQuaternion) :
    Lie.Ad Sp1 g v = ad g v := by
  apply quat_injective
  rw [quat_ad]
  have h := exp_deriv (Lie.Ad Sp1 g v)
  have e (t : ℝ) :
      Lie.exp Sp1 (t • Lie.Ad Sp1 g v) = g * Lie.exp Sp1 (t • v) * g⁻¹ := by
    rw [← map_smul, Lie.exp_Ad]
  simp_rw [e, coe_mul, coe_inv] at h
  exact h.unique (((exp_deriv v).const_mul _).mul_const _)

public theorem lie_Ad (g : Sp1) :
    Lie.Ad Sp1 g = (ad g).toContinuousLinearEquiv := by
  apply DFunLike.ext; intro v
  exact lie_Ad_apply ..

private theorem ad_path (v w : ImaginaryQuaternion) :
    HasDerivAt (fun t : ℝ => ad (Lie.exp Sp1 (t • v)) w) (Lie.ad Sp1 v w) 0 := by
  have e (t : ℝ) :
      ad (Lie.exp Sp1 (t • v)) w = NormedSpace.exp (t • Lie.ad Sp1 v) w := by
    rw [← lie_Ad_apply, (Lie.Ad Sp1).map_exp, map_smul]; rfl
  simp_rw [e]
  exact (ContinuousLinearMap.apply ℝ ImaginaryQuaternion w).hasFDerivAt.comp_hasDerivAt _
    (exp_path (Lie.ad Sp1 v))

public theorem quat_lie_ad (v w : ImaginaryQuaternion) :
    quat (Lie.ad Sp1 v w) = quat v * quat w - quat w * quat v := by
  have h : HasDerivAt (fun t : ℝ => quat (ad (Lie.exp Sp1 (t • v)) w)) _ 0 :=
    quat.hasFDerivAt.comp_hasDerivAt _ (ad_path v w)
  simp_rw [quat_ad] at h
  have k : HasDerivAt (fun t : ℝ => star (Lie.exp Sp1 (t • v) : ℍ)) (star (quat v)) 0 :=
    qstar.hasFDerivAt.comp_hasDerivAt _ (exp_deriv v)
  simpa [sub_eq_add_neg] using h.unique (((exp_deriv v).mul_const (quat w)).mul k)

public theorem lie_ad (v w : ImaginaryQuaternion) :
    Lie.ad Sp1 v w = im (quat v * quat w - quat w * quat v) := by
  rw [← quat_lie_ad, im_quat]

public theorem diagG_dLie (t : ℝ) : diagG.dLie t = t • Z := by
  have h : diagG.dLie = ContinuousLinearMap.toSpanSingleton ℝ Z :=
    diagG.dLie_unique _ diag_exp
  rw [h]; rfl

/-- Twice the (orientation-adjusted) cross product; recall Z,X,Y = i,k,j. -/
public theorem lie_ad_coord (v w : ImaginaryQuaternion) :
    Lie.ad Sp1 v w = ImaginaryQuaternion.mk
      (2 * (v 2 * w 1 - v 1 * w 2))
      (2 * (v 0 * w 2 - v 2 * w 0))
      (2 * (v 1 * w 0 - v 0 * w 1)) := by
  rw [lie_ad]
  ext i
  fin_cases i <;> simp <;> ring

public theorem inner_lie_ad (v w x : ImaginaryQuaternion) :
    inner ℝ (Lie.ad Sp1 v w) x = inner ℝ v (Lie.ad Sp1 w x) := by
  rw [lie_ad_coord, lie_ad_coord, inner_def, inner_def]
  simp [Fin.sum_univ_three]
  ring

end Yamabe.Monopole.Sp1

end OAI
