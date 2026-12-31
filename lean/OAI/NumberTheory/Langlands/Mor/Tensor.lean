module

public import OAI.NumberTheory.Langlands.Compat
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.TensorScalar
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Rectangle tests in a right exact tensor category
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Mor

open scoped Ac

variable {C : Ac} [Abel C]

section

variable [SemTensor C] [TensorRightExact C] {X Y Z : C} (f : Mor (X ⊗ₒ Y) Z)

/-- The rectangle tests for an arrow. -/
def ram : RAM (Sb X) (Sb Y) (Sb Z) where
  rel a b c := f.push (a.tensor b) ≤ c
  mono hr ha hb hc := by exact (push_mono f (Sb.tensor_mono ha hb)).trans (hr.trans hc)
  bot_left _ _ := by simp
  bot_right _ _ := by simp
  top _ _ := le_top
  sup_left ha ha' := by rw [Sb.sup_tensor, push_sup]; exact sup_le ha ha'
  sup_right hb hb' := by rw [Sb.tensor_sup, push_sup]; exact sup_le hb hb'
  inf hc hc' := le_inf hc hc'

theorem ram_rel (a b c) : f.ram.rel a b c ↔ f.push (a.tensor b) ≤ c := Iff.rfl

theorem ram_compat {X' Y' Z' : C} (g : Mor (X' ⊗ₒ Y') Z')
    {x : Mor X X'} {y : Mor Y Y'} {z : Mor Z Z'}
    (h : x ⊗ₐ y ≫ₐ g = f ≫ₐ z) :
    f.ram.Compat g.ram x.push y.push z.pull := by
  intro a b c
  rw [ram_rel, ram_rel, ← Sb.push_tensor, ← seq_push, h, seq_push, push_le_iff]

theorem ram_balanced {x : Mor X X} {y : Mor Y Y} {z : Mor Z Z}
    (hx : x ▷ₐ Y ≫ₐ f = f ≫ₐ z) (hy : X ◁ₐ y ≫ₐ f = f ≫ₐ z) :
    f.ram.Balanced x.push y.push z.pull where
  left a b c := by simpa only [aid_push] using f.ram_compat f hx a b c
  right a b c := by simpa only [aid_push] using f.ram_compat f hy a b c

theorem ram_braid (a b c) : ((tBraid Y X).hom ≫ₐ f).ram.rel b a c ↔ f.ram.rel a b c := by
  rw [ram_rel, ram_rel, seq_push, Sb.braid_push_tensor]

theorem ram_sub {D : Ac} [Abel D] [SemTensor D] [TensorRightExact D]
    (F : STFun C D) (hF : F.toAF.RightExact)
    {a b c} (hr : f.ram.rel a b c) :
    ((F.mul X Y).hom ≫ₐ F.map f).ram.rel (F.sub a) (F.sub b) (F.sub c) := by
  rw [ram_rel, seq_push, ← F.sub_tensor hF, ← hF.sub_push]
  exact F.toAF.sub_mono hr

/-! Spectator insertion. -/

theorem ram_left {a b c} (hr : f.ram.rel a b c) {W : C} (w : Sb W) :
    ((tAssoc W X Y).hom ≫ₐ W ◁ₐ f).ram.rel (w.tensor a) b (w.tensor c) := by
  rw [ram_rel, seq_push, Sb.assoc_push_tensor, Sb.push_tensor, aid_push]
  exact Sb.tensor_mono le_rfl hr

theorem ram_right {a b c} (hr : f.ram.rel a b c) {W : C} (w : Sb W) :
    ((tAssoc X Y W).inv ≫ₐ f ▷ₐ W).ram.rel a (b.tensor w) (c.tensor w) := by
  rw [ram_rel, ← Sb.assoc_push_tensor, seq_push, ← seq_push (tAssoc X Y W).hom,
    IsoA.hom_inv, aid_push,
    Sb.push_tensor, aid_push]
  exact Sb.tensor_mono hr le_rfl

end

theorem ram_balanced_tScalar [Tensor C] [TensorRightExact C] {X Y Z : C}
    (f : Mor (X ⊗ₒ Y) Z) (a : Mor (tUnit C) (tUnit C)) :
    f.ram.Balanced (tScalar a X).push (tScalar a Y).push (tScalar a Z).pull :=
  f.ram_balanced (by rw [← tScalar_tensor_left, tScalar_nat])
    (by rw [← tScalar_tensor_right, tScalar_nat])

end OAI.NumberTheory.Langlands.Mor
