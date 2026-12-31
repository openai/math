module

public import OAI.NumberTheory.Langlands.TFun.PFCoh
public import OAI.NumberTheory.Langlands.TensorTransformations
import OAI.NumberTheory.Langlands.BipSeq
import OAI.NumberTheory.Langlands.AF.AFIso

/-! PF over changed realization -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {C : Ac} [Tensor C] {D : Ac} [Tensor D] {R : Arith}
    {X Y : C} {A B : D}

namespace TI

variable {F G : TFun C R.G} (i : TI F G) (L : Form (F X)) (M : Form (F Y))

theorem pf_unit : F.pfUnit.reframe (i.app _) = G.pfUnit := by
  unfold TFun.pfUnit
  rw [← Form.reframe_trans]
  exact congrArg _ (IsoA.ext i.unit)

theorem pf_mul :
    (F.pfMul L M).reframe (i.app _) =
      G.pfMul (L.reframe (i.app X)) (M.reframe (i.app Y)) := by
  unfold TFun.pfMul
  rw [Form.tensor_reframe, ← Form.reframe_trans, ← Form.reframe_trans]
  exact congrArg _ (IsoA.ext (i.mul X Y))

theorem pf_bip :
    (F.pfBip L M).reframe (i.app _) =
      G.pfBip (L.reframe (i.app X)) (M.reframe (i.app Y)) := by
  symm
  unfold TFun.pfBip
  rw [Form.reframe_eq_iff_reframe_symm, IsoA.symm_symm,
    ← Form.reframe_trans, i.app_bip, ← Form.reframe_trans,
    ← IsoA.trans_assoc, IsoA.symm_trans_self, IsoA.refl_trans, Form.bip_reframe]

theorem pf_natural (e : IsoA X Y) :
    (L.reframe (F.iso e)).reframe (i.app Y) =
      (L.reframe (i.app X)).reframe (G.iso e) := by
  rw [← Form.reframe_trans, ← Form.reframe_trans]
  exact congrArg _ (IsoA.ext (i.natural _))

end TI

namespace TFun

variable (F : TFun C D) (G : TFun D R.G)
    (L : Form ((F.seq G) X)) (M : Form ((F.seq G) Y))

theorem seq_pfUnit :
    (F.seq G).pfUnit.reframe (G.iso F.unit.symm) = G.pfUnit := by
  rw [pfUnit, seq_unit, Form.reframe_trans, AF.iso_symm, ← Form.reframe_trans,
    IsoA.self_trans_symm, Form.reframe_refl]
  rfl

theorem seq_pfBip :
    ((F.seq G).pfBip L M).reframe (G.iso (F.bipIso X Y)) = G.pfBip L M := by
  unfold pfBip
  have s {P Q T : R.G} (i : IsoA P Q) (j : IsoA Q T) :
      (i.trans j).symm = j.symm.trans i.symm := rfl
  erw [AF.seq_bipIso, s, Form.reframe_trans, ← Form.reframe_trans,
    IsoA.symm_trans_self, Form.reframe_refl]

theorem seq_pfMul :
    ((F.seq G).pfMul L M).reframe (G.iso (F.mul X Y).symm) = G.pfMul L M := by
  unfold pfMul
  erw [STFun.seq_mul, Form.reframe_trans, AF.iso_symm, ← Form.reframe_trans,
    IsoA.self_trans_symm, Form.reframe_refl]

theorem seq_pfBip_frame (i : IsoA (F X) A) (j : IsoA (F Y) B) :
    ((F.seq G).pfBip L M).reframe (G.iso (F.bipFrame i j)) =
      G.pfBip (L.reframe (G.iso i)) (M.reframe (G.iso j)) := by
  rw [AF.bipFrame, AF.iso_trans, Form.reframe_trans, seq_pfBip, pf_bip]

theorem seq_pfMul_frame (i : IsoA (F X) A) (j : IsoA (F Y) B) :
    ((F.seq G).pfMul L M).reframe (G.iso (F.mulFrame i j)) =
      G.pfMul (L.reframe (G.iso i)) (M.reframe (G.iso j)) := by
  rw [STFun.mulFrame, AF.iso_trans, Form.reframe_trans, seq_pfMul, pf_mul]

end TFun
end OAI.NumberTheory.Langlands
