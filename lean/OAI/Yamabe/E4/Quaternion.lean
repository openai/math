module

public import Mathlib.Analysis.Quaternion
public import OAI.Yamabe.Rn.Coordinates

/-! Identification of Euclidean four-space with the quaternions. -/

namespace OAI

/-! Identification of Euclidean 4-space with the quaternions. -/

set_option autoImplicit false
@[expose] public noncomputable section

open scoped Quaternion RealInnerProductSpace
namespace Yamabe.E4

/-- Basis goes to 1, i, j, ji. This identification reverses the usual orientation. -/
def quat : E4 ≃ₗᵢ[ℝ] ℍ where
  toFun x := ⟨x 0, x 1, x 2, -x 3⟩
  invFun q := mk q.re q.imI q.imJ (-q.imK)
  map_add' := by intros; ext <;> simp [add_comm]
  map_smul' := by intros; ext <;> simp
  left_inv := by intro; simp
  right_inv := by intro; ext <;> simp
  norm_map' x := by
    change ‖(show ℍ from ⟨x 0, x 1, x 2, -x 3⟩)‖ = _
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      Quaternion.inner_def, norm_sq_eq_sum]
    simp [Fin.sum_univ_succ]
    ring

@[simp] lemma re_quat (x : E4) : (quat x).re = x 0 := rfl
@[simp] lemma imI_quat (x : E4) : (quat x).imI = x 1 := rfl
@[simp] lemma imJ_quat (x : E4) : (quat x).imJ = x 2 := rfl
@[simp] lemma imK_quat (x : E4) : (quat x).imK = -x 3 := rfl

@[simp] lemma quat_symm_apply (q : ℍ) (i : Fin 4) :
    quat.symm q i = ![q.re, q.imI, q.imJ, -q.imK] i := rfl

end Yamabe.E4

end

end OAI
