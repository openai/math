module
import Mathlib.Analysis.InnerProductSpace.Calculus
public import OAI.Yamabe.RoundSphere.Transition
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace OAI

/-!
# Radial Chern–Weil calculation

Coordinate calculation for normalization of the charge on a generating
clutch. We work directly with the formula for curvature (`cutF`) from the
cutoff connection in quaternion coordinates. Computes the radial integral,
the moving frame, and logarithmic derivative pieces used there.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace Yamabe.Clutching.Normalize

open MeasureTheory Set Filter Real
open scoped Topology

/-- Half radial Chern–Weil numerator (in the moving frame) of the cut-off pure-gauge unit clutch. -/
def radial (χ : ℝ → ℝ) (r : ℝ) : ℝ :=
  12 * deriv χ r * ((χ r)^2 - χ r) / r^3

theorem integral_radial (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (hd : Module.finrank ℝ E = 4) {χ : ℝ → ℝ} (hc : ContDiff ℝ 1 χ)
    (hzero : χ 0 = 0) {R : ℝ} (hR : 0 < R) (hone : ∀ r ≥ R, χ r = 1) :
    ∫ x : E, radial χ ‖x‖ = -(4 * π^2) := by
  let g r := 12 * deriv χ r * ((χ r)^2 - χ r)
  let G r := 4 * (χ r)^3 - 6 * (χ r)^2
  have hder (r : ℝ) : HasDerivAt G (g r) r := by
    have h := (hc.differentiable one_ne_zero).differentiableAt (x := r) |>.hasDerivAt
    apply ((h.pow 3).const_mul 4 |>.sub ((h.pow 2).const_mul 6)).congr_deriv
    simp only [g]
    ring
  have hgc : Continuous g :=
    (continuous_const.mul (hc.continuous_deriv le_rfl)).mul
      ((hc.continuous.pow 2).sub hc.continuous)
  rw [integral_fun_norm_addHaar volume (radial χ), Measure.real,
      InnerProductSpace.volume_ball_of_dim_even (k := 2) hd, hd]
  have eq : (Ioi (0 : ℝ)).EqOn (fun y => y ^ (4 - 1) • radial χ y) g := by
    intro y (hy : 0 < y)
    simp only [radial, smul_eq_mul, g, Nat.reduceSub]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi eq]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (Ioc_subset_Ioi_self : Ioc 0 R ⊆ _),
      ← intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => hder r) (hgc.intervalIntegrable _ _)]
  · simp only [G, hone R le_rfl, hzero, Nat.factorial]
    rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  · intro r hr
    have hr' : R ≤ r := le_of_not_gt fun h => hr.2 ⟨hr.1, h.le⟩
    simp [g, hone _ hr']

open scoped Quaternion

def axis : Fin 4 → ℍ := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

abbrev std := E4.basis.toBasis

lemma det_vect_raw (p : ℍ) :
    std.det (fun i => E4.quat.symm (p * axis i)) = -((Quaternion.normSq p)^2) := by
  have hv (x : E4) (i : Fin 4) : std.repr x i = x i := by
    rfl
  rw [Module.Basis.det_apply, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Module.Basis.toMatrix_apply, hv]
  simp [axis, Fin.succAbove, Quaternion.normSq_def']
  ring

lemma alt_vect (p : ℍ) (hp : ‖p‖ = 1) (f : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ) :
    f (fun i => E4.quat.symm (p * axis i)) = - f std := by
  nth_rw 1 [AlternatingMap.eq_smul_basis_det std f]
  rw [AlternatingMap.smul_apply, det_vect_raw, Quaternion.normSq_eq_norm_mul_self, hp]
  simp

def u (x : E4) : ℍ := RoundSphere.unitQuaternion x

def v (x : E4) (i : Fin 4) : E4 := E4.quat.symm (u x * axis i)

open scoped RealInnerProductSpace

lemma u_norm (x : E4) : ‖u x‖ = 1 := by simp [u]

lemma u_ne (x : E4) : u x ≠ 0 :=
  norm_pos_iff.mp (by rw [u_norm]; norm_num)

lemma u_smul (x : E4) : ‖x‖ • u x = E4.quat x := RoundSphere.smul_unitQuaternion x

lemma inner_quat (p a : ℍ) : ⟪p, p*a⟫ = Quaternion.normSq p * a.re := by
  simp [Quaternion.inner_def, Quaternion.normSq_def']
  ring

lemma norm_der {x : E4} (hx : x ≠ 0) (i : Fin 4) :
    fderiv ℝ (‖·‖) x (v x i) = (axis i).re := by
  have hn : ‖x‖ ≠ 0 := by simpa using hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero _ hn)
  simp only [sqrt_sq (norm_nonneg _)] at h
  rw [h.fderiv]
  simp only [smul_apply, nsmul_eq_mul, innerSL_apply_apply, smul_eq_mul]
  rw [← E4.quat.inner_map_map, v, E4.quat.apply_symm_apply, ← u_smul x, real_inner_smul_left,
    inner_quat, Quaternion.normSq_eq_norm_mul_self, u_norm x]
  push_cast
  field_simp

lemma u_smooth {x : E4} (hx : x ≠ 0) : ContDiffAt ℝ 1 u x :=
  (RoundSphere.contDiffOn_coe_unitQuaternion.contDiffAt (isOpen_ne.mem_nhds hx)).of_le (by simp)

lemma dlog_u {x : E4} (hx : x ≠ 0) (i : Fin 4) :
    (u x)⁻¹ * fderiv ℝ u x (v x i)
      = ‖x‖⁻¹ • (axis i - (axis i).re • (1:ℍ)) := by
  have hu := (u_smooth hx).differentiableAt one_ne_zero
  have hn := (contDiffAt_norm (n := 1) ℝ hx).differentiableAt one_ne_zero
  have eq := (hn.hasFDerivAt.smul hu.hasFDerivAt)
  rw [show (fun y : E4 => ‖y‖) • u = E4.quat from funext u_smul] at eq
  have eqv := DFunLike.congr_fun (eq.unique E4.quat.hasFDerivAt) (v x i)
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, norm_der hx] at eqv
  change _ = E4.quat (E4.quat.symm _) at eqv
  rw [E4.quat.apply_symm_apply] at eqv
  have eqv' := eq_sub_of_add_eq eqv
  rw [eq_inv_smul_iff₀ (by simpa using hx), ← mul_smul_comm, eqv', mul_sub,
    inv_mul_cancel_left₀ (u_ne x), mul_smul_comm, inv_mul_cancel₀ (u_ne x)]

/-- Pure imaginary quaternion formula for the curvature of
`A = χ(‖x‖) * (u⁻¹ du)` via Maurer–Cartan. -/
def cutF (χ : ℝ → ℝ) (x : E4) (w z : E4) : ℍ :=
  let R := fderiv ℝ (fun x : E4 => ‖x‖) x
  let θ (v : E4) := (u x)⁻¹ * fderiv ℝ u x v
  (deriv χ ‖x‖ * R w) • θ z - (deriv χ ‖x‖ * R z) • θ w
    + ((χ ‖x‖)^2 - χ ‖x‖) • (θ w * θ z - θ z * θ w)

def ff (F : Fin 4 → Fin 4 → ℍ) :=
  2 * (⟪F 0 1, F 2 3⟫ - ⟪F 0 2, F 1 3⟫ + ⟪F 0 3, F 1 2⟫)

lemma ff_cutF (χ : ℝ → ℝ) {x : E4} (hx : x ≠ 0) :
    ff (fun i j => cutF χ x (v x i) (v x j)) = radial χ ‖x‖ := by
  simp only [ff, cutF, dlog_u hx, norm_der hx]
  simp [axis, Quaternion.inner_def, radial]
  ring

lemma radial_compl (χ : ℝ → ℝ) (r : ℝ) :
    radial (fun t => 1 - χ t) r = -radial χ r := by
  simp only [radial, deriv_const_sub]
  ring

open scoped ContDiff in
lemma cutoff_exists {R : ℝ} (hR : 0 < R) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ᶠ x : E4 in 𝓝 0, χ ‖x‖ = 0) ∧
      (∀ r ≥ R, χ r = 1) ∧
      Integrable (fun x : E4 ↦ radial χ ‖x‖) ∧
      ∫ x : E4, radial χ ‖x‖ = -(4 * π^2) := by
  let φ : ContDiffBump (0 : ℝ) := ⟨R/2, R, by positivity, by linarith⟩
  let χ r := 1 - φ r
  have hsm : ContDiff ℝ ∞ χ := contDiff_const.sub φ.contDiff
  have hz : ∀ᶠ r in 𝓝 0, χ r = 0 := by
    filter_upwards [φ.eventuallyEq_one] with r hr
    exact sub_eq_zero.mpr hr.symm
  have hone (r : ℝ) (hr : R ≤ r) : χ r = 1 := by
    dsimp only [χ]
    rw [φ.zero_of_le_dist, sub_zero]
    simpa using hr.trans (le_abs_self r)
  have hint := integral_radial E4 E4.finrank (hsm.of_le (by simp))
    hz.self_of_nhds hR hone
  exact ⟨χ, hsm, tendsto_norm_zero.eventually hz, hone, by
    by_contra h
    rw [integral_undef h, eq_comm, neg_eq_zero] at hint
    exact (by positivity : 4 * π^2 ≠ 0) hint, hint⟩

end Yamabe.Clutching.Normalize

end

end OAI
