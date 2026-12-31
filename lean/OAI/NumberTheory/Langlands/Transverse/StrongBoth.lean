module

public import OAI.NumberTheory.Langlands.Transverse.BaseEcho
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongOpAPI.StrongOpAPI
import OAI.NumberTheory.Langlands.Transverse.Echo.StrongOp
import OAI.NumberTheory.Langlands.TransverseWeight

/-!
# Strong projection in both directions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac


open ArithmeticIntersections.Arith

variable [NeutralEchoAPI] [ECRetAPI] [ApproxAPI]

theorem strong_of_sizes (sizes : ∀ (B : Base) [B.Valid] [B.R.NeutralTensor],
    ∀ t : ℝ, 0 ≤ t → ∃ X : B.R.N, len B.R.N X = t) :
    BaseStrongAPI where
  strong B _ _ := (baseEcho B).some.strong (weighting_len _) (sizes B)

theorem strong_op_of_strong (h : BaseStrongAPI) : BaseStrongOpAPI where
  strong B _ _ := (baseEcho B).some.strong_op (h.strong B).all_sizes

end OAI.NumberTheory.Langlands.Transverse
