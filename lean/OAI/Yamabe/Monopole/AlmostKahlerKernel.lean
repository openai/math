module

public import OAI.Yamabe.E4.Quaternion
public import OAI.Yamabe.Monopole.QuaternionBasic

namespace OAI

/-!
# The twelve-component alternation system

Package ω and β in the imaginary components of the quaternion-valued
product `star x * y`. Positive-spin corrections affect these forms by a
quaternion commutator. This file shows that the linear system for a
correction with prescribed alternations is injective, by evaluating
on the four basis triples.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Monopole.TwistedAlmostKahler.Correction

open scoped Quaternion
open Complex (I)
open E4 (quat)

/-- Project to the components corresponding to ω and β. -/
def proj : ℍ →ₗ[ℝ] ℝ × ℂ where
  toFun q := (q.imI, q.imJ - I * q.imK)
  map_add' x y := by ext <;> simp; ring
  map_smul' r x := by ext <;> simp; ring

theorem proj_def (q : ℍ) :
    proj q = (q.imI, q.imJ - I * q.imK) := rfl

def response (x y : E4) : ImaginaryQuaternion →ₗ[ℝ] ℝ × ℂ where
  toFun t := proj (star (quat x) * quat y * ImaginaryQuaternion.quat t -
    ImaginaryQuaternion.quat t * (star (quat x) * quat y))
  map_add' := by intros; simp only [map_add, mul_add, add_mul, add_sub_add_comm]
  map_smul' := by intros; simp [← smul_sub]

theorem response_def (x y : E4) (t : ImaginaryQuaternion) :
    response x y t = proj (star (quat x) * quat y * ImaginaryQuaternion.quat t -
      ImaginaryQuaternion.quat t * (star (quat x) * quat y)) := rfl

def triangle (x y z : E4) : (E4 →L[ℝ] ImaginaryQuaternion) →ₗ[ℝ] ℝ × ℂ where
  toFun T := response y z (T x) + response z x (T y) + response x y (T z)
  map_add' := by intros; simp only [add_apply, map_add]; abel
  map_smul' := by intros; simp [smul_add]

theorem triangle_def (x y z : E4) (T : E4 →L[ℝ] ImaginaryQuaternion) :
    triangle x y z T =
      response y z (T x) + response z x (T y) + response x y (T z) := rfl

open E4 (e0 e1 e2 e3)

/-- Signed alternations on basis triples. -/
def measurement : (E4 →L[ℝ] ImaginaryQuaternion) →ₗ[ℝ] (Fin 4 → ℝ × ℂ) :=
  LinearMap.pi ![triangle e1 e2 e3, -triangle e0 e2 e3,
    triangle e0 e1 e3, -triangle e0 e1 e2]

theorem measurement_def (T : E4 →L[ℝ] ImaginaryQuaternion) :
    measurement T = ![triangle e1 e2 e3 T, -triangle e0 e2 e3 T,
      triangle e0 e1 e3 T, -triangle e0 e1 e2 T] := by
  funext i; fin_cases i <;> rfl

theorem measurement_injective : Function.Injective measurement := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro T h
  rw [measurement_def] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  clear h
  simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, neg_eq_zero] at h0 h1 h2 h3
  simp [triangle_def, response_def, proj_def, e0, e1, e2, e3,
    Prod.ext_iff, Complex.ext_iff] at h0 h1 h2 h3
  suffices h : ∀ i j, (T (Rn.basis 4 i)) j = 0 by
    apply ContinuousLinearMap.coe_injective
    exact (Rn.basis 4).toBasis.ext (fun i => ImaginaryQuaternion.ext (h i))
  simp [Fin.forall_fin_succ]
  grind only

theorem measurement_bound : ∃ K : ℝ, 0 < K ∧ ∀ T, ‖T‖ ≤ K * ‖measurement T‖ := by
  obtain ⟨K,hK,h⟩ := measurement.injective_iff_antilipschitz.mp measurement_injective
  refine ⟨K, hK, fun T => ?_⟩
  simpa using h.le_mul_dist T 0

end Yamabe.Monopole.TwistedAlmostKahler.Correction

end

end OAI
