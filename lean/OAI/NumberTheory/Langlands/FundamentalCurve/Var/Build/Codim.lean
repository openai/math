module

public import OAI.NumberTheory.Langlands.Sb.BoxPlusRank

/-!
# Codimension calculations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build

open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {X Y Z W : C}

def codim (s : Sb X) : ℝ := len C X - rk s

lemma codim_ker (f : Mor X Y) : codim f.ker = rk f.range :=
  (sub_eq_iff_eq_add').mpr ((len C).ker_add_rk f).symm

lemma codim_epic {f : Mor X Y} (h : f.Epic) :
    codim f.ker = len C Y := by rw [codim_ker, h.range, Sb.rk_top]

lemma codim_image {f : Mor X Y} (h : f.Epic) {s : Sb X} (l : f.ker ≤ s) :
    codim (f.push s) = codim s := by
  rw [codim, ← codim_epic h, codim, sub_sub, codim, add_comm, sub_right_inj]
  have := (len C).sb_push_add f s
  rw [inf_eq_right.mpr l] at this
  exact this

variable [Tensor C] [TensorMeasured C]

lemma codim_pair (s : Sb X) (t : Sb Y) :
    codim (s.boxPlus t) = codim s * codim t := by
  rw [codim, codim, codim, len_tObj, Sb.rk_boxPlus]; ring

lemma ker_pair (f : Mor X Z) (g : Mor Y W) :
    (f ⊗ₐ g).ker = f.ker.boxPlus g.ker := by
  symm
  apply eq_of_le_of_rk_ge
  · rw [← Mor.pull_bot (f ⊗ₐ g), ← Mor.push_le_iff, Sb.boxPlus, ← Sb.tensor_top, ← Sb.top_tensor]
    simp [Mor.push_sup, Sb.push_tensor]
  · apply le_of_eq
    rw [← sub_right_inj (a := len C _), ← codim, ← codim, codim_pair, codim_ker,
      codim_ker, codim_ker, Mor.range_tensor, Sb.rk_tensor]

lemma image_pair {f : Mor X Z} {g : Mor Y W} (hf : f.Epic) (hg : g.Epic)
    (s : Sb X) (t : Sb Y) :
    (f ⊗ₐ g).push (s.boxPlus t) = (f.push s).boxPlus (g.push t) := by
  rw [Sb.boxPlus, ← Sb.tensor_top, ← Sb.top_tensor, Mor.push_sup,
    Sb.push_tensor, Sb.push_tensor, Mor.push_top, Mor.push_top, hf.range, hg.range,
    Sb.tensor_top, Sb.top_tensor]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
