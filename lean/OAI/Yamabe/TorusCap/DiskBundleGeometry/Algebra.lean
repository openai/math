module

public import OAI.Yamabe.TorusCap.DiskBundle.AlgebraData
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Profile
import OAI.Yamabe.TorusCap.DiskBundle.MeridianAlignment
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
Expressing the radial coframe in polar coordinates gives its Cartesian determinant and
its relation to the boundary coframe.
-/

namespace OAI

noncomputable section
namespace Yamabe.TorusCap.DiskBundleGeometry
open DiskBundle Monopole

/-! ## Coordinate rotations -/

open scoped Real

private lemma cos_add (u v) :
    rotCos (u + v) = rotCos u * rotCos v - rotSin u * rotSin v := by
  simp [rotCos, rotSin, AddCircle.toCircle_add]

private lemma sin_add (u v) :
    rotSin (u + v) = rotSin u * rotCos v + rotCos u * rotSin v := by
  simp [rotCos, rotSin, AddCircle.toCircle_add, add_comm]

private lemma cos_zero : rotCos 0 = 1 := by simp [rotCos]
private lemma sin_zero : rotSin 0 = 0 := by simp [rotSin]

private lemma trig (u) : rotCos u ^ 2 + rotSin u ^ 2 = 1 := by
  simpa [rotCos, rotSin, Complex.normSq_apply, sq] using
    (Complex.sq_norm (AddCircle.toCircle u : ℂ)).symm

local notation "End4" => E4 →L[ℝ] E4

-- Sufficient checks for lifting to SO(4); the determinant condition is
-- automatic by divisibility of the circle by 2.
private structure IsRotation (T : UnitAddCircle → End4) : Prop where
  add (u v) : T (u + v) = T u * T v
  zero : T 0 = 1
  norm_sq (u x) : ‖T u x‖ ^ 2 = ‖x‖ ^ 2

private def liftSO (T : UnitAddCircle → End4) (u : UnitAddCircle) : SO4 :=
  Function.invFun SO4.mat (T u)

namespace IsRotation
variable {T : UnitAddCircle → End4}

private lemma det_nonneg (h : IsRotation T) (u) : 0 ≤ (T u).det := by
  have : ∃ v : UnitAddCircle, v + v = u := by
    induction u using QuotientAddGroup.induction_on with
    | H r =>
      use (r / 2 : ℝ)
      rw [← AddCircle.coe_add, add_halves]
  obtain ⟨v, rfl⟩ := this
  rw [h.add]
  change 0 ≤ ((T v).toLinearMap.comp (T v).toLinearMap).det
  rw [LinearMap.det_comp]
  exact mul_self_nonneg _

private lemma mat (h : IsRotation T) (u) : SO4.mat (liftSO T u) = T u := by
  let e : E4 ≃ₗᵢ[ℝ] E4 := {
    __ := (T u).toLinearMap
    invFun := T (-u)
    left_inv x := by
      change (T (-u) * T u) x = x
      rw [← h.add, neg_add_cancel, h.zero]
      rfl
    right_inv x := by
      change (T u * T (-u)) x = x
      rw [← h.add, add_neg_cancel, h.zero]
      rfl
    norm_map' x := by
      change ‖T u x‖ = ‖x‖
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (h.norm_sq u x)
  }
  have hd : 0 < SO4.determinant e := by
    rw [← abs_of_nonneg (show 0 ≤ SO4.determinant e from h.det_nonneg u),
      SO4.abs_determinant]
    exact zero_lt_one
  exact Function.invFun_eq ⟨SO4.mk e hd, rfl⟩

private lemma det (h : IsRotation T) (u) : (T u).det = 1 := by
  rw [← h.mat u]
  exact SO4.det _

private lemma val (h : IsRotation T) (u x) : SO4.val (liftSO T u) x = T u x :=
  DFunLike.congr_fun (h.mat u) x

private lemma lift_zero (h : IsRotation T) : liftSO T 0 = 1 :=
  SO4.mat_injective (by rw [h.mat, h.zero, map_one])

private lemma lift_add (h : IsRotation T) (u v) :
    liftSO T (u + v) = liftSO T u * liftSO T v :=
  SO4.mat_injective (by rw [map_mul, h.mat, h.mat, h.mat, h.add])

private lemma lift_neg (h : IsRotation T) (u) : liftSO T (-u) = (liftSO T u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.lift_add, neg_add_cancel, h.lift_zero])

end IsRotation

private lemma is01 : IsRotation rot01 where
  add u v := by
    ext x i
    simp only [mul_apply_eq_comp, rot01_apply, cos_add, sin_add]
    fin_cases i <;> simp <;> ring
  zero := by
    ext x i; fin_cases i <;> simp [rot01_apply, cos_zero, sin_zero]
  norm_sq u x := by
    simp [E4.norm_sq_eq_sum, Fin.sum_univ_succ, rot01_apply]
    linear_combination ((x 0) ^ 2 + (x 1) ^ 2) * trig u

public theorem rotationIdentities : RotationIdentities where
  rotCos_coe t := by
    rw [rotCos, AddCircle.toCircle_apply_mk, div_one]
    exact Complex.exp_ofReal_mul_I_re _
  rotSin_coe t := by
    rw [rotSin, AddCircle.toCircle_apply_mk, div_one]
    exact Complex.exp_ofReal_mul_I_im _
  rotCos_add := cos_add
  rotSin_add := sin_add
  rotCos_neg u := by simp [rotCos, AddCircle.toCircle_neg]
  rotSin_neg u := by simp [rotSin, AddCircle.toCircle_neg]
  rotCos_zero := cos_zero
  rotSin_zero := sin_zero
  rot_trig := trig
  mat_rot01SO := is01.mat
  val_rot01SO := is01.val
  det_rot01 := is01.det
  rot01_add := is01.add
  rot01SO_zero := is01.lift_zero
  rot01SO_add := is01.lift_add
  rot01SO_neg := is01.lift_neg
  rot_old := rfl
  firstPlaneGenerator_rot u x := by
    ext i
    simp only [firstPlaneGenerator_apply, rot01_apply]
    fin_cases i <;> simp <;> ring
  area01_rot u x y := by
    simp [area01, rot01_apply]
    linear_combination (x 0 * y 1 - x 1 * y 0) * trig u

/-!
## Determinants

The radial solder, relative to a negative reference coframe, is a certain block
triangular map conjugated by a rotation. Factor this map as a shear (transvection;
determinant 1) followed by the two diagonal blocks. Multiply determinants.
-/

local notation "Plane" => ℝ × ℝ

private def split4 : E4 ≃ₗ[ℝ] (Plane) × (Plane) where
  toFun v := ((v 0, v 1), v 2, v 3)
  invFun w := E4.mk w.1.1 w.1.2 w.2.1 w.2.2
  left_inv := E4.mk_coord
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def diag2 (a b : ℝ) : (Plane) →ₗ[ℝ] (Plane) :=
  (a • LinearMap.id).prodMap (b • LinearMap.id)

private lemma det_diag2 (a b) : (diag2 a b).det = a * b := by
  simp [diag2, LinearMap.det_prodMap]

private lemma det_d2 (d : Radial) : d.d2.toLinearMap.det = d.frame.det / 2 := by
  have : d.d2.toLinearMap = d.frame.toLinearMap.comp (diag2 (2 : ℝ)⁻¹ 1) := by
    apply LinearMap.ext
    intro x
    simp [diag2, Radial.d2]
  rw [this, LinearMap.det_comp, det_diag2, div_eq_mul_inv, mul_one]

private def shear (r : ℝ) : E4 →ₗ[ℝ] E4 :=
  LinearMap.transvection ((π * r) • (E4.proj 2).toLinearMap) (E4.mk 0 1 0 0)

private lemma det_shear (r) : (shear r).det = 1 := by
  simp [shear]

private lemma split_shear (r) (v : E4) :
    split4 (shear r v) = ((v 0, v 1 + π * r * v 2), v 2, v 3) := by
  change (((shear r v) 0, (shear r v) 1), (shear r v) 2, (shear r v) 3) = _
  simp [shear, LinearMap.transvection.apply]

private lemma det_block (d : Radial) (r) : (d.block r).det = d.det r := by
  have h : (d.block r).toLinearMap =
      (split4.symm.toLinearMap ∘ₗ
        (diag2 (d.d0 r) (d.d1 r)).prodMap d.d2.toLinearMap ∘ₗ split4.toLinearMap)
        ∘ₗ shear r := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, split_shear,
      ContinuousLinearMap.coe_coe, Radial.block_apply]
    rfl
  have hc := LinearMap.det_conj ((diag2 (d.d0 r) (d.d1 r)).prodMap d.d2.toLinearMap) split4.symm
  rw [LinearEquiv.symm_symm] at hc
  rw [ContinuousLinearMap.det, h, LinearMap.det_comp, det_shear, mul_one,
    hc, LinearMap.det_prodMap, det_diag2,
    det_d2, Radial.det]
  ring

private lemma det_comp (a b : End4) : (a ∘L b).det = a.det * b.det :=
  LinearMap.det_comp _ _

private lemma det_coframeMap (d : Radial) (w) :
    ((d.coframeMap w) ∘L std.symm).det = d.det (radius w) := by
  have : (d.coframeMap w) ∘L std.symm =
      rot01 (-arg w.1) ∘L d.block (radius w) ∘L rot01 (arg w.1) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [Radial.coframeMap]
  rw [this, det_comp, det_comp, rotationIdentities.det_rot01,
    rotationIdentities.det_rot01, det_block, one_mul, mul_one]

private lemma det_pos (d : Radial) {r} (hr : 0 ≤ r) (hm : 0 < r → 0 < d.mer)
    (hv : 0 < d.vol) (hf : 0 < d.frame.det) : 0 < d.det r := by
  rw [Radial.det, Radial.d0, Radial.d1]
  split
  · positivity
  · rename_i h
    have hrp := hr.lt_of_ne (Ne.symm h)
    have := hm hrp
    positivity

public theorem detIdentities : DeterminantIdentities where
  det_coframeMap := det_coframeMap
  invertible_coframeMap d w h := by
    rw [← det_coframeMap] at h
    apply (ContinuousLinearMap.isInvertible_comp_equiv (e := std.symm)).mp
    exact ⟨(LinearMap.equivOfDetNeZero _ h).toContinuousLinearEquiv, rfl⟩
  det_pos := det_pos
  det_shear p w := by
    cases p with
    | old => exact LinearMap.det_id
    | new k =>
      let f := (cigarTwist (.new k) - cigarTwist .old).toLinearMap ∘ₗ LinearMap.snd ℝ ℂ _
      let v : Vec := (Complex.I * w.1 * (2 * π : ℝ), 0)
      change (LinearMap.transvection f v).det = 1
      simp [f, v]
  det_coreFrame_pos := MeridianAlignment.frame_det_pos
  det_cigar p _ hr := det_pos _ hr (profileIdentities.profile_spec p).pos
    (profileIdentities.speed_pos p _) (MeridianAlignment.frame_det_pos p)

end Yamabe.TorusCap.DiskBundleGeometry

end

end OAI

namespace OAI

/-!
Polar-coordinate and collar algebra.

In particular we prove three formulas for radial coframes:
* cancellation of `arg` in the region where the normal-disk coefficients
  take Euclidean values; this will justify smoothness through the core;
* polar-coordinate formula away from core;
* for the specific cigar, transition to the constant Hex coframe
  on the collar, via a rotation depending only on slope and polar angle.
-/

noncomputable section
namespace Yamabe.TorusCap.DiskBundleGeometry
open DiskBundle Monopole Manifolds
open scoped Real ComplexConjugate

-- Sign change because `std` contains a reflection in the 0-1 plane.
private lemma rot_std (u : UnitAddCircle) (v : Vec) :
    rot01 u (std v) = std ((AddCircle.toCircle (-u) : ℂ) * v.1, v.2) := by
  rw [rot01_apply, std_apply, std_apply]
  change E4.mk (rotCos u * -v.1.re - rotSin u * v.1.im)
    (rotSin u * -v.1.re + rotCos u * v.1.im) v.2.1 v.2.2 = _
  simp only [Complex.mul_re, Complex.mul_im]
  rw [← rotCos, ← rotSin,
    rotationIdentities.rotCos_neg, rotationIdentities.rotSin_neg]
  congr 1 <;> ring

private lemma rot_cancel (u : UnitAddCircle) :
    (AddCircle.toCircle u : ℂ) * (AddCircle.toCircle (-u) : ℂ) = 1 := by
  rw [← Circle.coe_mul, ← AddCircle.toCircle_add]
  simp

private lemma apply_coframeMap (d : Radial) (w v) :
    d.coframeMap w v =
      rot01 (-arg w.1) (d.block (radius w) (rot01 (arg w.1) (std v))) := rfl

private lemma flat_block (d : Radial) (r : ℝ) (hm : d.mer = 2 * π * r)
    (hv : d.vol = 1) (v : Vec) :
    d.block r (std v) =
      std (v.1 + Complex.I * ((π * r * v.2.1 : ℝ) : ℂ), d.frame (v.2.1 / 2, v.2.2)) := by
  have h0 : d.d0 r = 1 := by simp [Radial.d0, hv]
  have h1 : d.d1 r = 1 := by
    by_cases hr : r = 0 <;> simp [Radial.d1, hr, hm, Real.pi_ne_zero]
  simp [Radial.block_apply, std_apply, h0, h1, Radial.d2_apply]

private lemma coframeMap_flat (d : Radial) (w) (hm : d.mer = 2 * π * radius w)
    (hv : d.vol = 1) (v) :
    d.coframeMap w v = std (v.1 + π * Complex.I * w.1 * v.2.1, d.frame (v.2.1 / 2, v.2.2)) := by
  rw [apply_coframeMap, rot_std, flat_block d _ hm hv, rot_std, neg_neg]
  simp only [mul_add, ← mul_assoc, rot_cancel, one_mul]
  congr 2
  push_cast
  have h : radius w * (AddCircle.toCircle (arg w.1) : ℂ) = w.1 :=
    norm_mul_toCircle_arg _
  linear_combination ((π : ℂ) * Complex.I * v.2.1) * h

private lemma rd_polar (z) : radius (polar z) = |z.1| := by simp [radius, polar]

private lemma arg_polar (z : ℝ × UnitAddCircle × CoreTorus) (hz : 0 < z.1) :
    arg (polar z).1 = z.2.1 := arg_mul_toCircle _ hz

private lemma to_polar (d : Radial) (r : ℝ) (hr : 0 < r) (v : PolarVec) :
    d.block r (std (v.1 + Complex.I * ((2 * π * r * v.2.1 : ℝ) : ℂ), v.2.2)) =
      d.inPolar v := by
  simp [Radial.block_apply, std_apply, Radial.inPolar, Radial.d0, Radial.d1,
    hr.ne', Radial.d2_apply]
  congr 1
  field_simp

private lemma coframeMap_polar (d : Radial) (z : ℝ × UnitAddCircle × CoreTorus)
    (hz : 0 < z.1) (v) :
    d.coframeMap (polar z) (polarTan z.1 z.2.1 v) =
      rot01 (-z.2.1) (d.inPolar v) := by
  rw [apply_coframeMap, arg_polar z hz, rd_polar, abs_of_pos hz, rot_std, polarTan]
  dsimp only
  rw [← mul_assoc, mul_comm _ (AddCircle.toCircle z.2.1 : ℂ),
    rot_cancel, one_mul, to_polar d _ hz]

private lemma darg_polar (z : ℝ × UnitAddCircle × CoreTorus) (hz : 0 < z.1) (v) :
    darg (polar z) (polarTan z.1 z.2.1 v) = v.2.1 := by
  rw [darg_apply, polarTan, polar]
  dsimp only
  rw [mul_comm (z.1 : ℂ), mul_div_mul_left _ _ (by simp), Complex.div_ofReal_im]
  simp
  field_simp

private lemma coframeMap_cyl (p) (d : Radial) (z : ℝ × Tor3) (hz : 0 < z.1) (v) :
    d.coframeMap (markedPolar p z) (markedPolarTan p z v) = rot01 (z.2 1)
      (d.inPolar (v.1, -v.2 1, v.2 0 + p.multiplicity * v.2 1, v.2 2 + p.index * v.2 1)) := by
  rw [markedPolar, markedPolarTan, coframeMap_polar d _ hz]
  simp

private lemma shear_polar (p) (z : ℝ × UnitAddCircle × CoreTorus) (v) :
    cigarShear p (polar z) (polarTan z.1 z.2.1 v) =
      polarTan z.1 z.2.1
        (v.1, v.2.1 + cigarTwist p v.2.2 - cigarTwist .old v.2.2, v.2.2) := by
  cases p
  · simp [cigarShear]
  · simp [polarTan, cigarShear, polar]
    ring

private lemma ambient_polar (p) (z : ℝ × UnitAddCircle × CoreTorus) (hz : 0 < z.1) (v) :
    ambient p (polar z) (polarTan z.1 z.2.1 v) =
      rot01 (-z.2.1) (cigarPolar p z.1 v) := by
  rw [ambient, ContinuousLinearMap.comp_apply, shear_polar,
    coframeMap_polar _ _ hz, rd_polar, abs_of_pos hz]
  simp [Radial.inPolar, cigarPolar, cigar, cigarTwist, div_eq_inv_mul]

public theorem _root_.OAI.Yamabe.TorusCap.coordinate_identities : CoordinateIdentities where
  toRotationIdentities := rotationIdentities
  toProfileBounds := profileIdentities
  toDeterminantIdentities := detIdentities
  rd_polar := rd_polar
  arg_polar := arg_polar
  solder_euclidean d w hm hv v := by
    rw [coframeMap_flat d w hm hv, std_apply]
    simp
    congr 1
    ring
  solder_flat := coframeMap_flat
  solder_polar := coframeMap_polar
  ambient_polar := ambient_polar
  darg_polar := darg_polar
  omega01_polar p z hz v := by
    rw [omega01_apply, darg_polar z hz, rd_polar, abs_of_pos hz, polarTan]
    ring
  omega01_small p w hw v := by
    rw [omega01_apply, profileIdentities.slope_small p hw]
    ring
  solder_cyl := coframeMap_cyl
  shift_cyl p z hz v := by
    have hz' : 0 < z.1 := by linarith
    rw [markedPolar, markedPolarTan, ambient_polar _ _ hz']
    dsimp only
    rw [neg_neg, MeridianAlignment.polar_eq_hexagonal_frame _ _ hz, shift, map_mul, ← rotationIdentities.val_rot01SO]
    rfl
  rot_normal := MeridianAlignment.rot_normal
  rot_tilt := MeridianAlignment.rot_tilt

end Yamabe.TorusCap.DiskBundleGeometry

end

end OAI
