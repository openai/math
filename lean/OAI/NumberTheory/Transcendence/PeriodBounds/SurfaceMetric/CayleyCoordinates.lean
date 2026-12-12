module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.DimerFrameRepresentation
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.DiskFields
import OAI.NumberTheory.Transcendence.IteratedPeriods.EllipticBoostSteps
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Realify
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Axes
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.UnitaryMatrices

/-!
# Elliptic and Cayley coordinates

Main source for Cayley arithmetic: OAI.NumberTheory.Transcendence.IteratedPeriods.GateNormBall and JointSampling. The change
of basis implicit in `dimerFrameRepresentation` is exactly what we want, with a
swap (passing from standard SL basis to the contragredient-motion
basis) and an overall scalar. We add here normalized wire/label
Cayley coordinates for the motion convention, line and disk formulas,
and the SU interpretation.

See also `KeelAxis`, including math from the OpenAI November release.
Credits throughout as in underlying files, draft and prior work.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open scoped MatrixGroups ComplexConjugate UpperHalfPlane
open Matrix
open OAI.NumberTheory.Transcendence.IteratedPeriods

local notation "Sl" => SL(2, ℝ)
local notation "I₀" => UpperHalfPlane.I

namespace Helm

local notation "e₀" => finTwoEquiv.symm
local notation "s₂" => Real.sqrt 2
variable (g : Sl)

/-! ## Wire via OAI.NumberTheory.Transcendence.IteratedPeriods and JointSampling -/

private lemma viaSL :
    wireRot g = twoByTwo (conj (SL2.alpha g)) (-conj (SL2.beta g)) (-SL2.beta g)
      (SL2.alpha g) := by
  have a : rotA g = conj (SL2.alpha g) := by
    apply Complex.ext <;> simp [rotA, SL2.alpha_re, SL2.alpha_im]
    ring
  have b : rotB g = -conj (SL2.beta g) := by
    apply Complex.ext <;> simp [rotB, SL2.beta_re, SL2.beta_im] <;> ring
  simp [wireRot, a, b]

public lemma viaWire : wireRot g = (dimerFrameRepresentation g).submatrix e₀ e₀ := by
  rw [viaSL, dimerFrameRepresentation_eq]
  ext i j : 1
  cases i <;> cases j <;> rfl

lemma wire_one : wireRot 1 = 1 := by rw [viaWire, _root_.map_one, submatrix_one_equiv]

lemma wire_mul (f g : Sl) : wireRot (f * g) = wireRot f * wireRot g := by
  simp only [viaWire, _root_.map_mul, submatrix_mul_equiv]

lemma wire_mem : wireRot g ∈ special :=
  ⟨by rw [viaWire, det_submatrix_equiv_self, det_dimerFrameRepresentation], rfl, rfl⟩

lemma wire_cont : Continuous wireRot := by
  apply continuous_matrix
  intro i j
  simp_rw [viaSL, twoByTwo, of_apply]
  cases i <;> cases j <;> simp only [Bool.cond_false, Bool.cond_true] <;> fun_prop

/-! ## Elliptic basis -/

def flipTwo : Bool ≃ Fin 2 := (Equiv.swap false true).trans e₀

lemma motion_inv : (motion g)⁻¹ = motion g⁻¹ :=
  inv_eq_right_inv (by rw [← _root_.map_mul, mul_inv_cancel, _root_.map_one])

lemma fromF_eq : fromF g = (g.val.map Complex.ofRealHom).submatrix flipTwo flipTwo := by
  rw [fromF, motion_inv]
  ext i j : 1
  cases i <;> cases j <;>
    simp [motion_apply, reverseSign_apply, adjugate_fin_two, flipTwo, finTwoEquiv]

lemma cayley_eq :
    cayley = s₂⁻¹ • dimerBasisᵀ.submatrix flipTwo e₀ := by
  ext i j : 1
  cases i <;> cases j <;> rfl

lemma elliptic : fromF g * cayley = cayley * wireRot g := by
  rw [fromF_eq, cayley_eq, viaWire, dimerFrameRepresentation_apply,
    Matrix.mul_smul, Matrix.smul_mul, submatrix_mul_equiv, submatrix_mul_equiv,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, transpose_dimerBasis_mul_inverse, Matrix.one_mul]

lemma cayley_star_eq :
    star cayley = s₂ • inverseDimerBasis.submatrix e₀ flipTwo := by
  have h : (s₂ : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  ext i j : 1
  cases i <;> cases j <;>
    simp [cayley, twoByTwo, inverseDimerBasis, flipTwo,
      finTwoEquiv, Complex.real_smul] <;>
    field_simp <;> rw [h]

lemma cayley_unitary : star cayley * cayley = 1 := by
  have h : s₂ ≠ 0 := by positivity
  rw [cayley_star_eq, cayley_eq, Matrix.smul_mul, Matrix.mul_smul,
    smul_inv_smul₀ h, submatrix_mul_equiv, inverseDimerBasis_mul_transpose, submatrix_one_equiv]

lemma hermitian : star cayley * form * cayley = signature := by
  have h : form * cayley = cayley * signature := by
    rw [cayley, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext i j : 1
    cases i <;> cases j <;>
      simp [form, signature, twoByTwo, mul_apply, diagonal_apply]
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, cayley_unitary, Matrix.one_mul]

/-! ## Line, disk and stabilizer -/

lemma line :
    let M := fromF g * cayley
    M false true ≠ 0 ∧ M true true = M false true * ((g • I₀ : ℍ) : ℂ) := by
  have dn := orbitDenominator_ne_zero g
  dsimp only
  rw [elliptic, viaSL, cayley, Matrix.smul_mul]
  simp [mul_apply, twoByTwo, Complex.real_smul]
  rw [coe_dimerOrbitPoint g]
  unfold orbitDenominator at *
  field_simp
  ring_nf
  exact ⟨dn, trivial⟩

lemma hits_i : Hits (wireRot g) (aperture (g • I₀ : ℍ)) := by
  have hden : Complex.I + ((g • I₀ : ℍ) : ℂ) ≠ 0 :=
    (add_comm _ _).trans_ne (SurfaceMetric.Axis.disk_den_ne _)
  rw [viaSL]
  refine ⟨SL2.alpha_ne_zero _, ?_⟩
  change -conj (SL2.beta g) = ((Complex.I - _) / _) * SL2.alpha g
  rw [div_mul_eq_mul_div, eq_div_iff hden, coe_dimerOrbitPoint g]
  have dn := orbitDenominator_ne_zero g
  unfold orbitDenominator at *
  field_simp
  ring

lemma hit (z : ℍ) : Hits (wireRot g) (aperture z) ↔ g • I₀ = z := by
  constructor
  · intro hz
    have a := mul_right_cancel₀ hz.1 ((hits_i g).2.symm.trans hz.2)
    exact UpperHalfPlane.ext (SurfaceMetric.Axis.aperture.1.injOn (g • I₀).im_pos z.im_pos a)
  · rintro rfl; exact hits_i _

lemma center : aperture Complex.I = 0 := by simp [aperture]

lemma spin (w : Circle) :
    wireRot (SurfaceMetric.Axis.spin w) = twoByTwo w 0 0 (conj (w : ℂ)) := by
  have a : rotA (SurfaceMetric.Axis.spin w) = w := by
    apply Complex.ext <;> simp [rotA, SurfaceMetric.Axis.spin]
  have b : rotB (SurfaceMetric.Axis.spin w) = 0 := by
    apply Complex.ext <;> simp [rotB, SurfaceMetric.Axis.spin]
  simp [wireRot, a, b]

lemma phase (z : ℂ) (h : ‖z‖ = 1) :
    ∃ k : Sl, k • I₀ = I₀ ∧ wireRot k = twoByTwo z 0 0 (conj z) :=
  let w : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr h⟩
  ⟨_, SurfaceMetric.Axis.spin_fixes_I w, spin w⟩

lemma stabilizer :
    g • I₀ = I₀ ↔ ∃ z : ℂ, ‖z‖ = 1 ∧ wireRot g = twoByTwo z 0 0 (conj z) := by
  constructor
  · intro h
    rw [← SurfaceMetric.Axis.spin_spinOf g h]
    exact ⟨_, Circle.norm_coe _, spin _⟩
  · rintro ⟨z, _, e⟩
    rw [← hit]
    exact ⟨(hits_i g).1, by rw [e, UpperHalfPlane.coe_I, center, zero_mul]; rfl⟩

public lemma wire_inv : (wireRot g)⁻¹ = wireRot g⁻¹ :=
  inv_eq_right_inv (by rw [← wire_mul, mul_inv_cancel, wire_one])

lemma fromF_dual : (fromF g⁻¹)ᵀ = (motion g).map Complex.ofReal := by
  rw [fromF, motion_inv, inv_inv]; rfl

lemma dual_base : cayley⁻¹ᵀ * (wireRot g)⁻¹ᵀ =
    ((motion g).map Complex.ofReal) * cayley⁻¹ᵀ := by
  rw [wire_inv, ← fromF_dual, ← transpose_mul, ← transpose_mul]
  have h : cayley⁻¹ * cayley = 1 := by rw [inv_eq_left_inv cayley_unitary]; exact cayley_unitary
  congr 1
  calc
    _ = cayley⁻¹ * cayley * (wireRot g⁻¹ * cayley⁻¹) := by rw [h, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc cayley,
      ← elliptic, Matrix.mul_assoc, mul_eq_one_comm.mp h, Matrix.mul_one]

lemma toF_eq : toF = (realify (cayley⁻¹ᵀ)).submatrix (Equiv.prodComm ..) id := by
  rw [inv_eq_left_inv cayley_unitary]
  rfl

lemma scene_eq : scene Bool g =
    (realify ((motion g).map Complex.ofReal)).submatrix
      (Equiv.prodComm ..) (Equiv.prodComm ..) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  cases a <;> cases b <;> simp [scene_apply, realify]

lemma toF_orthogonal : toFᵀ * toF = 1 := by
  rw [toF_eq, transpose_submatrix, submatrix_mul_equiv, submatrix_id_id,
    ← conjTranspose_eq_transpose_of_trivial, ← realify_conjTranspose,
    ← realify_mul, inv_eq_left_inv cayley_unitary]
  have c : (star cayley)ᵀᴴ = cayleyᵀ := by ext; simp
  rw [c, ← transpose_mul, cayley_unitary, transpose_one, realify_one]

lemma toF_det : toF.det ≠ 0 :=
  (isUnit_det_of_left_inverse toF_orthogonal).ne_zero

lemma intertwine' : toF * realify (wireRot g)⁻¹ᵀ = scene Bool g * toF := by
  rw [toF_eq, scene_eq, submatrix_mul_equiv, ← realify_mul, ← dual_base,
    realify_mul, ← submatrix_mul_equiv _ _ _ (Equiv.refl _) _,
    Equiv.coe_refl, submatrix_id_id]

/-! ## Preserved forms and dual action -/

public lemma sig : signature * signature = 1 := by
  ext i j : 1
  cases i <;> cases j <;> simp [signature]

lemma preserve : star (fromF g) * form * fromF g = form := by
  have i : IsUnit cayley :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse cayley_unitary)
  apply (IsUnit.star i).mul_left_cancel
  apply i.mul_right_cancel
  rw [← Matrix.mul_assoc (star cayley), ← Matrix.mul_assoc (star cayley),
    ← star_mul, Matrix.mul_assoc _ _ cayley, elliptic, star_mul]
  simpa [← hermitian, Matrix.mul_assoc] using ((special_iff _).mp (wire_mem g)).2

lemma label (g : Sl) : labelRot g = realify (wireRot g)⁻¹ᵀ := by
  rw [labelRot, wireRot, two_inv_det_one _ _ _ _ (wire_mem g).1]
  congr 1
  ext i j : 1
  cases i <;> cases j <;> rfl

lemma label_mul (f g : Sl) : labelRot (f * g) = labelRot f * labelRot g := by
  rw [label, label, label, wire_mul, Matrix.mul_inv_rev, transpose_mul, realify_mul]

lemma label_one : labelRot 1 = 1 := by rw [label, wire_one, inv_one, transpose_one, realify_one]

lemma label_det (g : Sl) : (labelRot g).det ≠ 0 := by
  have h : labelRot g⁻¹ * labelRot g = 1 := by rw [← label_mul, inv_mul_cancel, label_one]
  exact (isUnit_det_of_left_inverse h).ne_zero

/-! ## Surjectivity

Explicit inverse change of coordinates: take real and imaginary parts. -/

lemma onto (M : Two) (h : M ∈ special) : ∃ g : Sl, wireRot g = M := by
  let a := M false false
  let b := M false true
  let V := !![a.re - b.re, a.im + b.im; b.im - a.im, b.re + a.re]
  have d : V.det = 1 := by
    have ht : ‖a‖ ^ 2 - ‖b‖ ^ 2 = 1 := (special_coord h).2
    simp only [Complex.sq_norm, Complex.normSq_apply] at ht
    rw [det_fin_two_of]
    linear_combination ht
  refine ⟨⟨V, d⟩, ?_⟩
  have ar : rotA ⟨V, d⟩ = a := by apply Complex.ext <;> simp [rotA, V] <;> ring
  have br : rotB ⟨V, d⟩ = b := by apply Complex.ext <;> simp [rotB, V] <;> ring
  unfold wireRot
  rw [ar, br]
  exact (special_coord h).1

end Helm
open Helm

public theorem UnitaryActionLaws.of_prerequisites : UnitaryActionLaws :=
  ⟨Helm.wire_mul, Helm.wire_one, Helm.cayley_unitary, elliptic, Helm.phase, Helm.stabilizer⟩

theorem Helm.makeRotation (h : UnitaryActionLaws) : Rotation where
  toUnitaryActionLaws := h
  wire_mem := wire_mem
  label_eq := label
  label_mul := label_mul
  label_one := label_one
  label_det := label_det
  toF_orthogonal := toF_orthogonal
  toF_det := toF_det
  intertwine g := by rw [label, intertwine']
  dual i j := by rw [toF_eq]; rfl
  hermitian := hermitian
  preserve g := preserve g
  onto := onto
  line := line
  transitive z := ⟨_, z.toSL2R_smul_I⟩
  hol _ := analyticAt_const.prod analyticAt_id
  center := center
  aperture_bij := SurfaceMetric.Axis.aperture.1
  aperture_hol := SurfaceMetric.Axis.aperture.2
  hit z g := hit g z
  aperture_onto w hw := by
    obtain ⟨z,hz,e⟩ := SurfaceMetric.Axis.aperture.1.surjOn
      (show w ∈ Metric.ball 0 1 by simpa [Metric.mem_ball])
    exact ⟨⟨z,hz⟩,e⟩
  hits z := ⟨_,wire_mem _,(hit _ _).mpr z.toSL2R_smul_I⟩
  cont := wire_cont

public theorem Rotation.of_prerequisites (h : UnitaryActionLaws) : Rotation := Helm.makeRotation h

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
