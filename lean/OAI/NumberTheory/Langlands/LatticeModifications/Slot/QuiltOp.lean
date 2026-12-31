module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Swatch
public import OAI.NumberTheory.Langlands.WireSys.OpBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Quilts to the opposite
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot


open scoped Ac

variable {N : Ac} [Tensor N] {S : WireSys N} {X Y W : N}

theorem Swatch.toOp {x : S.pred (X ⊗ₒ Y)} (h : Swatch x) :
    Swatch (X := X.op) (Y := Y.op) (S.toOp (X ⊗ₒ Y) x) := by
  induction h with
  | cyl => rw [S.toOp_cyl]; exact .cyl _
  | lcyl => rw [S.toOp_lcyl]; exact .lcyl _
  | inf _ _ i j => rw [S.toOp_inf]; exact .sup i j
  | sup _ _ i j => rw [S.toOp_sup]; exact .inf i j

theorem Patch.toOp {x : S.pred ((X ⊗ₒ Y) ⊗ₒ W)} (h : Patch x) :
    Patch (X := X.op) (Y := Y.op) (W := W.op) (S.toOp ((X ⊗ₒ Y) ⊗ₒ W) x) := by
  induction h with
  | cyl h => rw [S.toOp_cyl]; exact .cyl h.toOp
  | lcyl => rw [S.toOp_lcyl]; exact .lcyl _
  | inf _ _ i j => rw [S.toOp_inf]; exact .sup i j
  | sup _ _ i j => rw [S.toOp_sup]; exact .inf i j

theorem stitch_toOp {a b : S.pred W} (hab : a ≤ b) (x : S.pred X) :
    stitch (S.toOp _ b) (S.toOp _ a) (S.toOp _ x) = S.toOp _ (stitch a b x) := by
  unfold stitch strip
  rw [grCut_alt (S.ten.lcyl_mono X hab), S.toOp_inf, S.toOp_sup, S.toOp_lcyl,
    S.toOp_lcyl, S.toOp_cyl]
  rfl

theorem Quilted.toOp {x : S.pred (X ⊗ₒ Y)} (h : Quilted x) :
    Quilted (X := X.op) (Y := Y.op) (S.toOp (X ⊗ₒ Y) x) := by
  intro ε he
  obtain ⟨W,a,b,le,pos,p,hp,err⟩ := h ε he
  refine ⟨W.op,S.toOp _ b,S.toOp _ a,le,?_,S.toOp ((X ⊗ₒ Y) ⊗ₒ W) p,hp.toOp,?_⟩
  · rw [S.rk_toOp,S.rk_toOp]
    exact sub_lt_sub_left pos _
  rw [S.rk_toOp, S.rk_toOp, sub_sub_sub_cancel_left]
  refine Eq.trans_le (congrArg (dist (S.toOp _ p)) (stitch_toOp le x)) ?_
  exact (S.dist_toOp ..).le.trans err

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
