module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Focus
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Projection and kernel of a rectangular map
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open ArithmeticIntersections
open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
  {X X' Y Y' : C}

omit [Tensor C] [TensorMeasured C] in
lemma axis_gap (f : Mor X X') (x : Sb X) : gap x f.ker = rk (f.push x) := by
  rw [← f.pull_bot, ← f.gap_gc, gap, inf_bot_eq, Sb.rk_bot, sub_zero]

lemma plane_gap (f : Mor X X') (g : Mor Y Y') (x : Sb X) (y : Sb Y) :
    gap (x.tensor y) (f ⊗ₐ g).ker = gap x f.ker * gap y g.ker := by
  rw [axis_gap, axis_gap, axis_gap, Sb.push_tensor, Sb.rk_tensor]

lemma cross_gap_top (x : Sb X) (y : Sb Y) :
    gap ⊤ (x.tensor ⊤ ⊔ (⊤ : Sb X).tensor y) = gap ⊤ x * gap ⊤ y := by
  have k := rk_sup_add_rk_inf (x.tensor (⊤ : Sb Y)) ((⊤ : Sb X).tensor y)
  have e : x.tensor ⊤ ⊓ (⊤ : Sb X).tensor y = x.tensor y := by
    rw [← Sb.rect_eq_tensor, ← Sb.rect_eq_tensor, IndepPair.rect_inf_rect, inf_top_eq,
      top_inf_eq, Sb.rect_eq_tensor]
  rw [e, Sb.rk_tensor, Sb.rk_tensor, Sb.rk_tensor] at k
  simp only [gap, top_inf_eq]
  rw [← Sb.top_tensor_top, Sb.rk_tensor]
  linarith

lemma ker_plane (f : Mor X X') (g : Mor Y Y') :
    f.ker.tensor ⊤ ⊔ (⊤ : Sb X).tensor g.ker = (f ⊗ₐ g).ker := by
  apply eq_of_le_of_rk_ge
  · apply sup_le <;> rw [← gap_eq_zero, plane_gap] <;> simp
  · have e := plane_gap f g ⊤ ⊤
    rw [← cross_gap_top, Sb.top_tensor_top, gap, gap, top_inf_eq, top_inf_eq] at e
    exact (sub_right_inj.mp e).le

lemma gap_cross (x x' : Sb X) (y y' : Sb Y) :
    gap (x.tensor y) (x'.tensor ⊤ ⊔ (⊤ : Sb X).tensor y') = gap x x' * gap y y' := by
  rw [← Sb.ker_proj x', ← Sb.ker_proj y', ker_plane, plane_gap]

lemma pull_plane (f : Mor X X') (y : Sb Y) :
    (f ⊗ₐ aid Y).pull ((⊤ : Sb X').tensor y) =
      f.ker.tensor ⊤ ⊔ (⊤ : Sb X).tensor y := by
  have h := ker_plane (aid X') y.proj
  simp only [Mor.ker_aid, Sb.bot_tensor, Sb.ker_proj, bot_sup_eq] at h
  rw [h, ← Mor.ker_seq, ← tMap_seq, Mor.seq_aid, Mor.aid_seq, ← ker_plane, Sb.ker_proj]

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
