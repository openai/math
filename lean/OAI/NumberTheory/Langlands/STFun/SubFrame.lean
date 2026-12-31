module

public import OAI.NumberTheory.Langlands.AF.SubFrame
public import OAI.NumberTheory.Langlands.MulFrame
public import OAI.NumberTheory.Langlands.TensorSbBasic

/-! # Tensor operation in frames -/

public section

namespace OAI.NumberTheory.Langlands.STFun

open scoped Ac

variable {C : Ac} {D : Ac} [Abel C] [Abel D] [SemTensor C] [SemTensor D]
  [TensorRightExact D]
  (F : STFun C D) {X Y : C} {X' Y' : D}

theorem atSub_tensor (h : F.toAF.RightExact) (i : IsoA (F X) X') (j : IsoA (F Y) Y')
    (S : Sb X) (T : Sb Y) :
    F.atSub (F.mulFrame i j) (S.tensor T) = (F.atSub i S).tensor (F.atSub j T) := by
  unfold AF.atSub
  rw [F.sub_tensor h, mulFrame_hom, ← Mor.seq_push, IsoA.hom_inv_seq, Sb.push_tensor]

end OAI.NumberTheory.Langlands.STFun
