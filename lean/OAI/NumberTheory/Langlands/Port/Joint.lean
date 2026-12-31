module

public import OAI.NumberTheory.Langlands.TensorPortBasic
import OAI.NumberTheory.Langlands.Port.Swap
import OAI.NumberTheory.Langlands.Port.TensorLaws
import OAI.NumberTheory.Langlands.Port.Laws

/-!
# Joint determination after amplification

If ports from X⊗Y agree on both restrictions, they agree after
further composing into Z⊗Y on the left. Thus e.g. their actions on
arbitrary lattices agree (for positive target rank).
-/

public section

namespace OAI.NumberTheory.Langlands.Port

open scoped Ac

variable {C : Ac} [Tensor C] {X Y Z : C}

private theorem joint_factor (p : Port (X ⊗ₒ Y) Z) :
    p.trans (inl Z Y) =
      (((inl X Y).trans p).tensor (refl Y)).trans
        (.ofIso ((((inr X Y).trans p).tensor (refl Y)).insertIso (tBraid Y Y))) := by
  rw [← inl_trans_tensor p (refl Y), ← swap X Y, trans_assoc,
    ofIso_trans_port, ← trans_assoc, ← insertIso_trans, tensor_trans_tensor,
    tensor_trans_tensor, refl_trans]

theorem joint_trans_inl (p q : Port (X ⊗ₒ Y) Z)
    (hl : (inl X Y).trans p = (inl X Y).trans q)
    (hr : (inr X Y).trans p = (inr X Y).trans q) :
    p.trans (inl Z Y) = q.trans (inl Z Y) := by
  rw [joint_factor p, joint_factor q, hl, hr]

end OAI.NumberTheory.Langlands.Port
