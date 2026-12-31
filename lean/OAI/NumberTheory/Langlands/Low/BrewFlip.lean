module

public import OAI.NumberTheory.Langlands.Low.Brew
public import OAI.NumberTheory.Langlands.Low.Opposite

/-!
# Passing a passive system to the opposite
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac WindowOp

theorem flip_box {N C : Ac.{0}} [Tensor N]
    [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    [StarTensor C] [WindowTensor C] [Abel C.op]
    (F : TFun N (FB C)) {d} {X Y : N} (s : Sb (win d (F X))) (t : Sb (win d (F Y))) :
    box (flip F) (X := X.op) (Y := Y.op) s.op t.op = (dualBox F s t).op := by
  unfold box dualBox
  erw [s.op_eq_range, t.op_eq_range, ← Mor.range_tensor, ← Mor.range_seq, Sb.op_ker]
  change (_ ≫ₐ (_ ≫ₐ _)).range = _
  rw [← Mor.seq_assoc]
  rfl

variable [Wires.ExtensionKit.{0,0}]

@[instance_reducible]
def System.op {B : Cloud} [B.Central] [Abel B.C.op] {u} (A : System B u)
    [Abel A.C.op] : System B.op u where
  C := A.C.op
  F := flip A.F
  light := A.light.op

end OAI.NumberTheory.Langlands.Low
