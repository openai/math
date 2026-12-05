module

public import OAI.Yamabe.Manifolds.Alternating.TopDegree
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orientation

namespace OAI

/-! The operator norm of a top degree form. -/

public section

namespace Yamabe.Manifolds.Alternating
open Module

variable {n : ℕ} {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma norm_eq_eval (b : OrthonormalBasis (Fin n) ℝ E) (α : Alternating E V n) :
    ‖α‖ = ‖α b‖ := by
  refine le_antisymm ?_ ?_
  · apply α.opNorm_le_bound (norm_nonneg _)
    intro v
    rw [apply_det b.toBasis α v, norm_smul, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    let : Fact (finrank ℝ E = n) :=
      ⟨(finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin _)⟩
    rw [← b.toBasis.orientation.volumeForm_robust b rfl]
    exact Orientation.abs_volumeForm_apply_le _ _
  · simpa only [b.orthonormal.1, Finset.prod_const_one, mul_one] using α.le_opNorm b

lemma norm_basisDet (b : OrthonormalBasis (Fin n) ℝ E) :
    ‖basisDet b.toBasis‖ = 1 := by
  rw [norm_eq_eval b]
  change ‖basisDet b.toBasis b.toBasis‖ = 1
  rw [basisDet_self, norm_one]

end Yamabe.Manifolds.Alternating

end

end OAI
