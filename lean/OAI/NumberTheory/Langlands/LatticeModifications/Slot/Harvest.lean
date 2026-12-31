module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.TensorMeasured

/-!
# Harvest the amplified cut
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open scoped Ac

variable {C : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
variable {X Y W : C}

def scrap (lo hi : Sb W) (x : Sb X) : Sb (X ⊗ₒ W) :=
  x.tensor hi ⊔ (⊤ : Sb X).tensor lo

theorem harvest (lo hi : Sb W) (le : lo ≤ hi) (x : Sb X) :
    ∃ (H Q : C) (i : Mor H W) (j : Mor H Q),
      len C Q = rk hi - rk lo ∧
      (aid X ⊗ₐ j).push ((aid X ⊗ₐ i).pull (scrap lo hi x)) =
        (tRight Q).sub x := by
  let a := hi.incl.pull lo
  have pa : hi.incl.push a = lo := by
    rw [Mor.push_pull, hi.range_incl, inf_eq_left.mpr le]
  refine ⟨_,_,hi.incl,a.proj,?_,?_⟩
  · have eq : (len C).sb lo = (len C).sb a :=
      pa ▸ (len C).sb_push_monic hi.incl_monic a
    change _ = _ - (len C).sb lo
    rw [eq]
    exact eq_sub_of_add_eq' ((len C).sb_add_quot a)
  have base : (aid X ⊗ₐ hi.incl).push (scrap a ⊤ x) = scrap lo hi x := by
    rw [scrap, Mor.push_sup, Sb.push_tensor, Sb.push_tensor, Mor.aid_push, Mor.aid_push, pa,
      Mor.push_top, hi.range_incl]
    rfl
  have m : (aid X ⊗ₐ hi.incl).Monic := (IsoA.refl X).hom_monic.tensor hi.incl_monic
  have ker : a.proj.push a = ⊥ := bot_unique ((a.proj.gc _ _).mpr (by simp))
  rw [← base, m.pull_push]
  rw [scrap, Mor.push_sup, Sb.push_tensor, Sb.push_tensor, Mor.aid_push,
    ker, Sb.tensor_bot, sup_bot_eq, Mor.push_top, Mor.epic_iff_range.mp a.proj_epic,
    Sb.tensor_top]

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
