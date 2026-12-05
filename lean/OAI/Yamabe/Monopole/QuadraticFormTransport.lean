module

public import OAI.Yamabe.Monopole.HessianAtRegularOrbit
public import OAI.Yamabe.Monopole.OrbitGrade
import OAI.Yamabe.Monopole.SpinorCoordinates
import OAI.Yamabe.Monopole.PositivityCertificates
import OAI.Yamabe.MomentMap.RepresentationTangent

namespace OAI

/-!
The quadratic bounds in weight coordinates give intrinsic Hessian estimates on the spinor
space.
-/

noncomputable section
namespace Yamabe.Monopole.Calibration.Hessian

open Spinor
open Yamabe
open Yamabe.MomentMap (CoefficientSpace referenceVector pairing)
open Complex (I)
open scoped RealInnerProductSpace ComplexConjugate

def modl : CalibratedOrbit → Center
  | .regularOrbit => .reg
  | .plus => .plus
  | .minus => .minus

theorem sing_cmp (k : Fin 2) (w : Weight) :
    singular k w = CalibratedOrbit.singular k w := by
  rcases w with ⟨a,b,c⟩ | ⟨a,b,d⟩
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  · rfl

theorem star_cmp (w : Weight) :
    referenceVector w = CalibratedOrbit.regular w := by
  rcases w with ⟨a,b,c⟩ | ⟨a,b,d⟩
  · rfl
  · simp only [referenceVector, MomentMap.regular, CalibratedOrbit.regular, ite_self]
    rfl

theorem v_cmp (i : CalibratedOrbit) :
    (modl i).v = toMomentCoordinates i.v := by
  funext w
  rw [toMomentCoordinates_apply, CalibratedOrbit.v_apply]
  cases i
  · exact star_cmp w
  · exact sing_cmp 0 w
  · exact sing_cmp 1 w

-- Diagonal action.
theorem diag_cmp (a b c d : ℤ) (T : GaugeAlgebra) (ξ : Spinor)
    (h : ∀ r k, T (.inl (r,k)) = if k = 0 then (![a,b,c] r : ℤ) else 0)
    (h' : T (.inr ()) = d) :
    diagSpin (ev a b c d) (toMomentCoordinates ξ) = toMomentCoordinates (herm T ξ) := by
  have f (r i k) : doubleMat r T i k =
      if i = k then I * ((if i = 0 then ![a,b,c] r else -![a,b,c] r : ℤ) : ℂ) else 0 := by
    fin_cases i <;> fin_cases k <;> simp [doubleMat, cart, upper, h]
  have g (i k) : tripMat T i k =
      if i = k then I * ((if i = 0 then 2*b else if i = 1 then 0 else -(2*b) : ℤ) : ℂ) else 0 := by
    fin_cases i <;> fin_cases k <;> simp [tripMat, cart, upper, h] <;> ring
  have t (i) : charge T i = I * ((if i = 0 then d else -d : ℤ) : ℂ) := by
    fin_cases i <;> simp [charge, h']
  funext w
  rw [diagSpin, toMomentCoordinates_apply, toMomentCoordinates_apply, herm_def, Spinor.smul_apply]
  have haw : act T ξ w = I * (ev a b c d w * ξ w) := by
    rcases w with ⟨i,j,k⟩ | ⟨i,s,k⟩
    · simp [act_inl, ev, f, add_mul, mul_add, mul_assoc]
    · simp [act_inr, ev, f, g, t, add_mul, mul_add, mul_assoc]
  rw [haw, ← mul_assoc]
  simp

theorem grade_cmp (i : CalibratedOrbit) (ξ : Spinor) :
    diagSpin (grade (modl i)) (toMomentCoordinates ξ) = toMomentCoordinates (herm i.grade ξ) := by
  cases i <;> apply diag_cmp
  all_goals try (intro r k; fin_cases r; all_goals fin_cases k)
  all_goals simp [CalibratedOrbit.grade]

theorem stab_cmp (i : CalibratedOrbit) (ξ : Spinor) :
    diagSpin (stab (modl i)) (toMomentCoordinates ξ) = toMomentCoordinates (herm i.stab ξ) := by
  cases i <;> apply diag_cmp
  all_goals try (intro r k; fin_cases r; all_goals fin_cases k)
  all_goals simp [CalibratedOrbit.stab]

theorem re_pair (ξ : Spinor) (T : GaugeAlgebra) :
    (pairing (toMomentCoordinates ξ) (toMomentCoordinates (herm T ξ))).re = ⟪moment ξ 0, T⟫ := by
  rw [pairing_toMomentCoordinates, inner_moment_zero, real_inner_comm, real_inner_eq]

-- Common identity for the stabilizer term and the linearized cost.
theorem sq_pair (v ξ : Spinor) (T : GaugeAlgebra) :
    (omega ξ (herm T v)).normSq =
    ⟪momentB v ξ 1, T⟫^2 + ⟪momentB v ξ 2, T⟫^2 := by
  have e : omega ξ (act T v) = I * omega ξ (herm T v) := by
    rw [act_eq, omega_def, inner_smul_right, omega_def]
  have h := congrArg Complex.normSq (inner_momentB_cross v ξ T).symm
  rw [e, Complex.normSq_conj, map_mul, Complex.normSq_I, one_mul] at h
  rw [h]
  simp [Complex.normSq_apply, sq]

theorem stabNorm_cmp (i : CalibratedOrbit) (ξ : Spinor) :
    stabNorm (modl i) (toMomentCoordinates ξ) =
    Real.sqrt (∑ k, ⟪moment ξ k, i.stab⟫^2) := by
  rw [stabNorm, stab_cmp, re_pair, omega_toMomentCoordinates, sq_pair, Fin.sum_univ_three,
    ← moment_def, add_assoc]

def δ (i : CalibratedOrbit) (ξ : Spinor) : DualityComponents GaugeAlgebra := (2:ℝ) • momentB i.v ξ

theorem rsp (i : CalibratedOrbit) (a : Axis) :
    response (modl i) a = toMomentCoordinates (herm (GaugeAlgebra.basis a) i.v) := by
  rw [response, v_cmp, toMomentCoordinates_herm_basis]

theorem tang_cmp (i : CalibratedOrbit) (ξ : Spinor) (a : Axis) :
    tang (modl i) (toMomentCoordinates ξ) a = ⟪act (GaugeAlgebra.basis a) i.v, ξ⟫ := by
  rw [tang, rsp, pairing_toMomentCoordinates, act_eq, real_inner_eq, inner_smul_left]
  simp

theorem linm_cmp (i : CalibratedOrbit) (ξ : Spinor) (a : Axis) :
    linm (modl i) (toMomentCoordinates ξ) a = δ i ξ 0 a := by
  rw [linm, rsp, pairing_toMomentCoordinates, ← real_inner_eq,
    ← inner_momentB_zero, GaugeAlgebra.inner_basis_right]
  simp [δ]

theorem linn₂_cmp (i : CalibratedOrbit) (ξ : Spinor) (a : Axis) :
    linn₂ (modl i) (toMomentCoordinates ξ) a =
    (δ i ξ 1 a)^2 + (δ i ξ 2 a)^2 := by
  rw [linn₂, rsp, ← toMomentCoordinates_j, pairing_toMomentCoordinates,
    ← inner_conj_symm, Complex.normSq_conj, ← omega_def, sq_pair,
    GaugeAlgebra.inner_basis_right, GaugeAlgebra.inner_basis_right]
  simp [δ]; ring

theorem coords_sq (x : GaugeAlgebra) :
    ‖x‖^2 = ∑ a, (x a)^2 := by
  rw [← real_inner_self_eq_norm_sq, GaugeAlgebra.inner_eq]
  simp only [sq]

theorem cross_sq (x : DualityComponents GaugeAlgebra) :
    ∑ a, ((x 1 a)^2 + (x 2 a)^2) =
    ‖DualityComponents.crossPart x‖^2 := by
  rw [Finset.sum_add_distrib, ← coords_sq, ← coords_sq,
    DualityComponents.norm_sq_eq_sum, Fin.sum_univ_three]
  simp

theorem weight_sum (x : GaugeAlgebra) :
    ∑ a, weight a*(x a)^2 =
    ‖GaugeAlgebra.partB x‖^2 + 256*‖GaugeAlgebra.partH x‖^2 := by
  rw [coords_sq, coords_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : isB a ↔ Axis.node a = some 1 := by
    rcases a with ⟨k,l⟩ | _ <;> simp [isB]
  simp only [weight, h, GaugeAlgebra.partB_apply, GaugeAlgebra.partH_apply]
  split <;> simp

theorem weight_cross (x : DualityComponents GaugeAlgebra) :
    ∑ a, weight a*((x 1 a)^2 + (x 2 a)^2) =
    ‖DualityComponents.partB (DualityComponents.crossPart x)‖^2 + 256*‖DualityComponents.partH (DualityComponents.crossPart x)‖^2 := by
  simp only [mul_add, Finset.sum_add_distrib, weight_sum]
  simp [DualityComponents.norm_sq_eq_sum, Fin.sum_univ_three]
  ring

public theorem hessian (i : CalibratedOrbit) (ξ : Spinor)
    (hn : ∀ T, ⟪act T i.v, ξ⟫ = 0) :
    let d : DualityComponents GaugeAlgebra := (2:ℝ) • momentB i.v ξ
    3 * ‖ξ‖^2 ≤
      2 * (⟪moment ξ 0, i.grade⟫ - ‖ξ‖^2) +
      ‖GaugeAlgebra.partB (d 0)‖^2 +
      256 * (‖GaugeAlgebra.partH (d 0)‖^2 + ‖DualityComponents.crossPart d‖^2) +
      8 * Real.sqrt (∑ k, ⟪moment ξ k, i.stab⟫^2) := by
  have h := baseEstimate (modl i) (toMomentCoordinates ξ)
    (fun a => by rw [tang_cmp, hn])
  simp only [normSq_toMomentCoordinates, grade_cmp, re_pair, linm_cmp, linn₂_cmp, stabNorm_cmp] at h
  rw [Finset.sum_add_distrib, weight_sum, ← Finset.mul_sum, cross_sq] at h
  dsimp only [δ] at *
  linarith only [h]

theorem sharp_dn (ξ : Spinor)
    (hn : ∀ T, inner ℂ (act T CalibratedOrbit.regularOrbit.v) ξ = 0) :
    59/16 * ‖ξ‖^2 ≤ ‖DualityComponents.partB (dn ξ)‖^2 + 256 * ‖DualityComponents.partH (dn ξ)‖^2 := by
  have hn' (a : Axis) : pairing (response (modl .regularOrbit) a) (toMomentCoordinates ξ) = 0 := by
    rw [rsp, pairing_toMomentCoordinates, herm_def, inner_smul_left, hn, mul_zero]
  have h := sharpEstimate (toMomentCoordinates ξ) hn'
  rw [show Center.reg = modl .regularOrbit from rfl] at h
  simp only [normSq_toMomentCoordinates, linn₂_cmp, weight_cross] at h
  exact h

theorem basis_test (Y : Spinor)
    (h : ∀ a, omega Y (herm (GaugeAlgebra.basis a) CalibratedOrbit.regularOrbit.v) = 0)
    (T : GaugeAlgebra) : omega Y (herm T CalibratedOrbit.regularOrbit.v) = 0 := by
  let L : GaugeAlgebra →L[ℝ] ℂ := ((omega Y).restrictScalars ℝ).comp (herm.flip CalibratedOrbit.regularOrbit.v)
  have h' : ∀ a, L (GaugeAlgebra.basis a) = 0 := h
  change L T = 0
  rw [← GaugeAlgebra.basis.sum_repr' T]
  simp only [map_sum, map_smul, h', smul_zero, Finset.sum_const_zero]

theorem tangent_iso (T U : GaugeAlgebra) :
    omega (act T CalibratedOrbit.regularOrbit.v) (act U CalibratedOrbit.regularOrbit.v) = 0 := by
  have h : omega (herm T CalibratedOrbit.regularOrbit.v) (herm U CalibratedOrbit.regularOrbit.v) = 0 := by
    refine basis_test _ (fun b => ?_) U
    rw [omega_skew, neg_eq_zero]
    refine basis_test _ (fun a => ?_) T
    rw [← omega_toMomentCoordinates, toMomentCoordinates_herm_basis, toMomentCoordinates_herm_basis,
      ← v_cmp]
    exact MomentMap.tangent_isotropic _ _
  rw [act_eq, act_eq, map_smul, map_smul,
    _root_.smul_apply, h, smul_zero, smul_zero]

theorem dn_pair (ξ : Spinor) (T : GaugeAlgebra) :
    omega ξ (act T CalibratedOrbit.regularOrbit.v) = 0 ↔
    ⟪dn ξ 1, T⟫ = 0 ∧ ⟪dn ξ 2, T⟫ = 0 := by
  rw [← map_eq_zero_iff _ (starRingEnd ℂ).injective, ← inner_momentB_cross]
  simp [dn, Complex.ext_iff, real_inner_smul_left]

public theorem dn_ker (ξ : Spinor) :
    dn ξ = 0 ↔ ∀ T, omega ξ (act T CalibratedOrbit.regularOrbit.v) = 0 := by
  simp only [dn_pair]
  constructor
  · intro h
    simp [h]
  · intro h
    apply DualityComponents.ext
    intro k
    fin_cases k
    · simp [dn]
    · exact inner_self_eq_zero.mp (h _).1
    · exact inner_self_eq_zero.mp (h _).2

/-! Regular quadratic primitive -/

open Submodule

/-- Kernel of `dn` as a complex space. -/
def K : Submodule ℂ Spinor where
  carrier := {ξ | ∀ T, omega ξ (act T CalibratedOrbit.regularOrbit.v) = 0}
  zero_mem' := fun T => by simp
  add_mem' := by intro x y hx hy T; simp [hx T, hy T]
  smul_mem' := by intro z x hx T; simp [hx T]

theorem mem_K (ξ : Spinor) : ξ ∈ K ↔ dn ξ = 0 := (dn_ker ξ).symm

theorem act_mem (T : GaugeAlgebra) : act T CalibratedOrbit.regularOrbit.v ∈ K :=
  tangent_iso T

local notation "P" => starProjection Kᗮ

theorem perp (ξ : Spinor) (T : GaugeAlgebra) : inner ℂ (act T CalibratedOrbit.regularOrbit.v)
    (P ξ) = 0 :=
  Kᗮ.starProjection_apply_mem ξ _ (act_mem T)

theorem para (ξ : Spinor) : ξ - P ξ ∈ K := by
  rw [starProjection_orthogonal_val, sub_sub_cancel]
  exact K.starProjection_apply_mem ξ

theorem proj_eq (ξ : Spinor) : regA ξ = (2 : ℝ) • P ξ := by
  suffices dn.ker.starProjection ξ = K.starProjection ξ by
    rw [regA, _root_.smul_apply, starProjection_orthogonal_val,
      this, starProjection_orthogonal_val]
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · exact (mem_K _).mp (K.starProjection_apply_mem ξ)
  · intro w hw
    rw [Spinor.real_inner_eq, starProjection_inner_eq_zero ξ w ((mem_K _).mpr hw)]
    rfl

public theorem r_smul (z : ℂ) (ξ : Spinor) :
    regA (z • ξ) = z • regA ξ := by
  rw [proj_eq, proj_eq, map_smul, smul_comm]

public theorem r_act (T : GaugeAlgebra) :
    regA (act T CalibratedOrbit.regularOrbit.v) = 0 := by
  rw [proj_eq, starProjection_orthogonal_apply_eq_zero (act_mem T), smul_zero]

public theorem r_isom (g : Spinor →L[ℝ] Spinor) (hg : Isometry g)
    (h : ∀ ξ, dn (g ξ) = 0 ↔ dn ξ = 0) (ξ : Spinor) :
    regA (g ξ) = g (regA ξ) := by
  let f : Spinor →ₗᵢ[ℝ] Spinor :=
    ⟨g.toLinearMap, fun x => by simpa using hg.dist_eq x 0⟩
  suffices dn.ker.starProjection (g ξ) = g (dn.ker.starProjection ξ) by
    simp only [regA, _root_.smul_apply, starProjection_orthogonal_val,
      map_smul, map_sub, this]
  change dn.ker.starProjection (f ξ) = f (dn.ker.starProjection ξ)
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · exact (h _).mpr (dn.ker.starProjection_apply_mem ξ)
  · intro w hw
    obtain ⟨w, rfl⟩ := (LinearMap.injective_iff_surjective.mp
      (show Function.Injective f.toLinearMap from f.injective)) w
    change inner ℝ _ (f w) = 0
    rw [← map_sub, f.inner_map_map]
    exact starProjection_inner_eq_zero ξ w ((h w).mp hw)

public theorem r_bound (ξ : Spinor) :
    ‖regA ξ‖^2 ≤ 1.1 * ‖DualityComponents.partB (dn ξ)‖^2 + 300 * ‖DualityComponents.partH (dn ξ)‖^2 := by
  have hx := (mem_K _).mp (para ξ)
  rw [map_sub, sub_eq_zero] at hx
  rw [proj_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2), hx]
  linarith only [sharp_dn (P ξ) (perp ξ), sq_nonneg ‖DualityComponents.partB (dn (P ξ))‖,
    sq_nonneg ‖DualityComponents.partH (dn (P ξ))‖]

/-- `j` anti-commutes with the reflection, i.e. the subspace is Lagrangian.
Show the difference is in `K` by the definition and orthogonal to the
tangents by the same. It vanishes by `sharp_dn`. -/
theorem swap (ξ : Spinor) : j (P ξ) = j ξ - P (j ξ) := by
  apply sub_eq_zero.mp
  let e := j (P ξ) - (j ξ - P (j ξ))
  change e = 0
  have hd : dn e = 0 := by
    apply (mem_K _).mp
    refine K.sub_mem ?_ (para _)
    intro T
    rw [omega_def, j_j, inner_neg_left, inner_eq_zero_symm.mpr (perp ξ T), neg_zero]
  have he : e = P (j ξ) - j (ξ - P ξ) := by unfold e; rw [map_sub]; abel
  have ho (T : GaugeAlgebra) : inner ℂ (act T CalibratedOrbit.regularOrbit.v) e = 0 := by
    rw [he, inner_sub_right, perp]
    apply sub_eq_zero.mpr
    symm
    rw [inner_eq_zero_symm, ← omega_def]
    exact para ξ T
  have h := sharp_dn e ho
  rw [hd] at h
  norm_num at h
  exact norm_eq_zero.mp (by nlinarith only [h])

public theorem r_symm (ξ ζ : Spinor) :
    omega (ξ - regA ξ) ζ = omega (ζ - regA ζ) ξ := by
  rw [omega_skew _ ξ, omega_def, omega_def, proj_eq, proj_eq,
    two_smul, two_smul, map_sub, map_add, inner_sub_left, inner_add_left,
    swap, inner_sub_left, inner_sub_right, inner_add_right,
    inner_starProjection_left_eq_right]
  abel

end Yamabe.Monopole.Calibration.Hessian

end

end OAI
