module

public import OAI.Yamabe.TorusCap.DiskBundle.AlgebraData
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Profile
import Mathlib.Tactic.LinearCombination

/-!
Two rotations align the meridian with the first orthonormal torus coordinate and identify
the boundary coframe of the cigar.
-/

namespace OAI

noncomputable section

namespace Yamabe.TorusCap.DiskBundle.MeridianAlignment

open Monopole

variable (p : Slope)

/-! ## Direction cosines -/

private lemma projectedNorm_old : projectedNorm .old = 1 := by
  norm_num [projectedNorm, second, first, Slope.multiplicity]

private lemma cos12_old : cos12 .old = 1 := by
  norm_num [cos12, projectedNorm_old, first, Slope.multiplicity]

private lemma sin12_old : sin12 .old = 0 := by
  norm_num [sin12, second, first, Slope.multiplicity]

private lemma cos13_old : cos13 .old = 1 := by simp [cos13, projectedNorm_old, meridianLength]
private lemma sin13_old : sin13 .old = 0 := by simp [sin13, third, Slope.index]

private lemma projectedNorm_sq : projectedNorm p ^ 2 = first p ^ 2 + second p ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma lenMer_sq : meridianLength p ^ 2 = projectedNorm p ^ 2 + third p ^ 2 := by
  cases p
  · simp [meridianLength, projectedNorm_old, third, Slope.index]
  · exact Real.sq_sqrt (by positivity)

private lemma trig12 : cos12 p ^ 2 + sin12 p ^ 2 = 1 := by
  simp [cos12, sin12, div_pow, ← add_div, ← projectedNorm_sq, (projectedNorm_pos p).ne']

private lemma trig13 : cos13 p ^ 2 + sin13 p ^ 2 = 1 := by
  simp [cos13, sin13, div_pow, ← add_div, ← lenMer_sq, (lenMer_pos p).ne']

/-! ## The rotation is special orthogonal -/

private def rotateL : E4 →ₗ[ℝ] E4 where
  toFun := rotate p
  map_add' := by
    intros
    ext i; fin_cases i <;> simp [rotate] <;> ring
  map_smul' := by
    intros
    ext i; fin_cases i <;> simp [rotate] <;> ring

private lemma norm_rotate (x : E4) : ‖rotate p x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity)]
  simp [E4.norm_sq_eq_sum, Fin.sum_univ_succ, rotate]
  linear_combination
    ((x 1) ^ 2 + (x 2) ^ 2) * trig12 p +
    ((cos12 p * x 1 + sin12 p * x 2) ^ 2 + (x 3) ^ 2) * trig13 p

private lemma det_rotate : (rotateL p).det = 1 := by
  let B := E4.basis.toBasis
  let A := LinearMap.toMatrix B B (rotateL p)
  have h (i j) : A i j = rotate p (E4.basis j) i := by
    unfold A
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [← LinearMap.det_toMatrix B]
  change A.det = _
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · simp [Matrix.det_fin_three, h, rotate]
    linear_combination (cos13 p ^ 2 + sin13 p ^ 2) * trig12 p + trig13 p
  · intro j _ hj
    simp [h, rotate, hj.symm]
  · simp

private lemma exists_rotate : ∃ g : SO4, ∀ x, SO4.val g x = rotate p x := by
  have hd : 0 < (rotateL p).det := by rw [det_rotate]; exact one_pos
  let e : E4 ≃ₗᵢ[ℝ] E4 :=
    { (rotateL p).equivOfDetNeZero hd.ne' with norm_map' := norm_rotate p }
  exact ⟨SO4.mk e hd, fun _ => rfl⟩

private lemma rot_apply (x : E4) : SO4.val (rot p) x = rotate p x := by
  cases p with
  | old =>
    simp [rot, rotate, cos12_old, sin12_old, cos13_old, sin13_old]
  | new k => exact Classical.epsilon_spec (exists_rotate (.new k)) x

private lemma cos13_pos : 0 < cos13 p := div_pos (projectedNorm_pos p) (lenMer_pos p)

public lemma rot_normal : SO4.val (rot p) E4.e0 = E4.e0 := by
  ext i; fin_cases i <;> simp [rot_apply, rotate]

public lemma rot_tilt : 0 < SO4.val (rot p) E4.e1 1 := by
  simp [rot_apply, rotate]
  exact mul_pos (cos13_pos p) (div_pos (first_pos p) (projectedNorm_pos p))

/-! ## Coefficients -/

private lemma lenU_eq : firstLongitudeLength p = Real.sqrt 3 / projectedNorm p := by
  cases p
  · simp [firstLongitudeLength, projectedNorm_old]
  · rfl

private lemma frame_apply (x y) :
    coreFrame p (x, y) =
      (firstLongitudeLength p * x, -sin13 p * projectedLongitude p * x + cos13 p * secondLongitudeLength * y) := by
  cases p
  · simp [coreFrame, sin13_old, cos13_old]
  · rfl

private lemma twist_apply (x y) :
    cigarTwist p (x, y) =
      cos13 p * projectedLongitude p / 2 / meridianLength p * x + sin13 p * secondLongitudeLength / meridianLength p * y := by
  cases p
  · simp [cigarTwist, meridianLength, projectedLongitude, sin13_old, cos13_old, cos12_old, sin12_old]
  · rfl

public lemma frame_det_pos : 0 < (coreFrame p).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, frame_apply]
  rw [lenU_eq, secondLongitudeLength]
  have := projectedNorm_pos p
  have := cos13_pos p
  positivity

/-! ## Alignment -/

-- A vector in orthonormal coordinates using the Hexagonal metric,
-- given its angular coordinate differentials φ, a, b and radial dr.
private def vector (dr φ a b : ℝ) : E4 :=
  E4.mk (-dr)
    (first p * φ + a / 2)
    (second p * φ + Real.sqrt 3 * (a / 2))
    (third p * φ + secondLongitudeLength * b)

private lemma frame_coords (v : ℝ × (Fin 3 → ℝ)) :
    Hexagonal.frameL (-v.1, v.2) =
      vector p v.1 (-v.2 1) (v.2 0 + p.multiplicity * v.2 1) (v.2 2 + p.index * v.2 1) := by
  rw [Hexagonal.frameL_apply, Hexagonal.hex_apply]
  ext i; fin_cases i <;> simp [vector, third, second, first, secondLongitudeLength] <;> ring

-- First rotation.
private lemma second_coordinate_eq (φ a : ℝ) :
    let x := first p * φ + a / 2
    let y := second p * φ + Real.sqrt 3 * (a / 2)
    cos12 p * x + sin12 p * y = projectedNorm p * φ + projectedLongitude p * (a / 2) ∧
    -sin12 p * x + cos12 p * y = firstLongitudeLength p * (a / 2) := by
  dsimp only
  rw [projectedLongitude]
  constructor
  · have h : cos12 p * first p + sin12 p * second p = projectedNorm p := by
      rw [cos12, sin12]
      have := projectedNorm_pos p
      field_simp
      exact (projectedNorm_sq p).symm
    linear_combination φ * h
  · rw [lenU_eq, sin12, cos12, second]
    ring

-- Second rotation.
private lemma third_coordinate_eq (φ a b : ℝ) :
    let t := projectedNorm p * φ + projectedLongitude p * (a / 2)
    let z := third p * φ + secondLongitudeLength * b
    cos13 p * t + sin13 p * z = meridianLength p * (φ + cigarTwist p (a, b)) ∧
    -sin13 p * t + cos13 p * z = -sin13 p * projectedLongitude p * (a / 2) + cos13 p * secondLongitudeLength * b := by
  dsimp only
  constructor
  · have hL := lenMer_pos p
    have h : cos13 p * projectedNorm p + sin13 p * third p = meridianLength p := by
      rw [cos13, sin13]
      field_simp
      exact (lenMer_sq p).symm
    have k : meridianLength p * cigarTwist p (a, b) =
        cos13 p * projectedLongitude p * (a / 2) + sin13 p * secondLongitudeLength * b := by
      rw [twist_apply]
      field_simp
    rw [mul_add (meridianLength p), k]
    linear_combination φ * h
  · rw [sin13, cos13]
    ring

public lemma polar_eq_hexagonal_frame (r : ℝ) (hr : 3 / 5 ≤ r) (v : ℝ × (Fin 3 → ℝ)) :
    cigarPolar p r (v.1, -v.2 1, v.2 0 + p.multiplicity * v.2 1, v.2 2 + p.index * v.2 1) =
      SO4.val (rot p) (Hexagonal.frameL (-v.1, v.2)) := by
  rw [frame_coords p, rot_apply]
  generalize -v.2 1 = φ, v.2 0 + p.multiplicity * v.2 1 = a, v.2 2 + p.index * v.2 1 = b
  have h := DiskBundleGeometry.profileIdentities
  simp [rotate, vector, cigarPolar, frame_apply, h.speed_large p hr, (h.profile_spec p).large hr,
    (second_coordinate_eq p φ a).1, (second_coordinate_eq p φ a).2, (third_coordinate_eq p φ a b).1, (third_coordinate_eq p φ a b).2, -neg_mul]
  rw [neg_one_mul]

end Yamabe.TorusCap.DiskBundle.MeridianAlignment

end

end OAI
