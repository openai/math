module

public import OAI.NumberTheory.Langlands.RelA.RelAdd

/-! # Negating relations

This is pointwise negation. It is involutive but *not* an additive
inverse operation on arbitrary relations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.RelA

open scoped Ac

variable {C : Ac} [Abel C] {X Y : C}

instance : Neg (RelA X Y) := ⟨fun r => r ≫ᵣ (-aid Y).asRel⟩

instance : Sub (RelA X Y) := ⟨fun r s => r + -s⟩

theorem neg_def (r : RelA X Y) : -r = r ≫ᵣ (-aid Y).asRel := rfl

theorem sub_def (r s : RelA X Y) : r - s = r + -s := rfl

theorem neg_rel {r : RelA X Y} {x : El X} {y : El Y} :
    (-r) x y ↔ r x (-y) := by simp [neg_def, seq_rel, neg_eq_iff_eq_neg]

instance : InvolutiveNeg (RelA X Y) where
  neg_neg _ := by ext; simp [neg_rel]

theorem neg_asRel (f : Mor X Y) : (-f).asRel = -f.asRel := by
  ext; simp [neg_rel, neg_eq_iff_eq_neg]

theorem sub_asRel (f g : Mor X Y) : (f - g).asRel = f.asRel - g.asRel := by
  rw [sub_eq_add_neg, sub_def, add_asRel, neg_asRel]

end OAI.NumberTheory.Langlands.RelA
