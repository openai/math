module

public import OAI.NumberTheory.Langlands.Sb.BoxPlus
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Pullbacks of joins of cylinders

In a right-exact tensor category. Key formula `boxPlus_eq_pull` for
the preimage under a projection in the first factor.
-/

public section

namespace OAI.NumberTheory.Langlands.Sb

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] [TensorRightExact C] {X Y Y' : C}

theorem boxPlus_eq_pull (U : Sb X) (V : Sb Y) :
    U.boxPlus V = (U.proj ▷ₐ Y).pull ((tLeft U.quot).sub V) := by
  have hu : (tRight Y).sub U = (U.proj ▷ₐ Y).ker :=
    (tRight_rightExact Y).sub_eq_ker_proj U
  have hv : (U.proj ▷ₐ Y).push ((tLeft X).sub V) = (tLeft U.quot).sub V := by
    rw [← top_tensor, push_tensor, Mor.push_top, U.proj_epic.range, Mor.aid_push, top_tensor]
  rw [boxPlus, ← hv, Mor.pull_push, ← hu, sup_comm]

theorem boxPlus_eq_ker (U : Sb X) (V : Sb Y) :
    U.boxPlus V = (U.proj ⊗ₐ V.proj).ker := by
  rw [U.boxPlus_eq_pull, ← wr_seq_wl _ V.proj, Mor.ker_seq,
    (tLeft_rightExact U.quot).sub_eq_ker_proj V]
  rfl

theorem boxPlus_inf_right (U : Sb X) (h : (tLeft U.quot).LeftExact) (V V' : Sb Y) :
    U.boxPlus (V ⊓ V') = U.boxPlus V ⊓ U.boxPlus V' := by
  simp only [boxPlus_eq_pull, h.sub_inf, Mor.pull_inf]

theorem boxPlus_pull_right (U : Sb X) (h : (tLeft U.quot).LeftExact)
    (f : Mor Y Y') (V : Sb Y') :
    U.boxPlus (f.pull V) = (X ◁ₐ f).pull (U.boxPlus V) := by
  have he : (tLeft U.quot).sub (f.pull V) =
      (U.quot ◁ₐ f).pull ((tLeft U.quot).sub V) := h.sub_pull f V
  rw [boxPlus_eq_pull, boxPlus_eq_pull, he,
    ← Mor.seq_pull, ← Mor.seq_pull, wr_seq_wl, wl_seq_wr]

theorem push_boxPlus_right_le (U : Sb X) (f : Mor Y Y') (V : Sb Y) :
    (X ◁ₐ f).push (U.boxPlus V) ≤ U.boxPlus (f.push V) := by
  unfold boxPlus
  simp only [Mor.push_sup, ← tensor_top, ← top_tensor, push_tensor, Mor.aid_push]
  exact sup_le_sup (tensor_mono le_rfl le_top) le_rfl

theorem boxPlus_tRight (U : Sb X) (V : Sb Y) (Z : C) :
    U.boxPlus ((tRight Z).sub V) =
    (tAssoc X Y Z).hom.push ((tRight Z).sub (U.boxPlus V)) := by
  unfold boxPlus
  rw [(tRight_rightExact Z).sub_sup, Mor.push_sup]
  simp only [← tensor_top, ← top_tensor, assoc_push_tensor, top_tensor_top]

end OAI.NumberTheory.Langlands.Sb
