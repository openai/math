module

public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Associator for an action
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.TFun

open scoped Ac

variable {C D : Ac} [Tensor C] [Tensor D] (F : TFun C D)
variable {H K : D} {A A' B B' : C}

/-- The associator for the right action of C on D through the tensor functor F. -/
def joiner (H : D) (A B : C) :
    IsoA ((H ⊗ₒ F A) ⊗ₒ F B) (H ⊗ₒ F (A ⊗ₒ B)) :=
  (tAssoc H (F A) (F B)).trans ((tLeft H).iso (F.mul A B))

theorem joiner_hom (H : D) (A B : C) :
    (F.joiner H A B).hom =
      (tAssoc _ _ _).hom ≫ₐ H ◁ₐ (F.mul A B).hom := rfl

theorem joiner_first (f : Mor H K) (A B : C) :
    f ▷ₐ F A ▷ₐ F B ≫ₐ (F.joiner K A B).hom =
      (F.joiner H A B).hom ≫ₐ f ▷ₐ F (A ⊗ₒ B) := by
  rw [joiner_hom, joiner_hom, raₐ% tAssoc_nat, tMap_aid, Mor.seq_assoc, wr_seq_wl, wl_seq_wr]

theorem joiner_last (H : D) (A : C) (g : Mor B B') :
    (H ⊗ₒ F A) ◁ₐ F.map g ≫ₐ (F.joiner H A B').hom =
      (F.joiner H A B).hom ≫ₐ H ◁ₐ F.map (A ◁ₐ g) := by
  rw [joiner_hom, joiner_hom, ← tMap_aid H (F A), raₐ% tAssoc_nat, ← wl_seq, F.mul_nat_left, wl_seq, Mor.seq_assoc]

theorem joiner_assoc (H : D) (A B E : C) :
    (F.joiner H A B).hom ▷ₐ F E ≫ₐ (F.joiner H (A ⊗ₒ B) E).hom ≫ₐ
        H ◁ₐ F.map (tAssoc A B E).hom =
      (F.joiner (H ⊗ₒ F A) B E).hom ≫ₐ (F.joiner H A (B ⊗ₒ E)).hom := by
  simp only [joiner_hom, wr_seq, Mor.seq_assoc]
  rw [raₐ% tAssoc_nat]
  rw [← wl_seq, ← wl_seq, F.assoc, wl_seq, raₐ% tPentagon]
  rw [← tMap_aid H (F A), raₐ% tAssoc_nat, wl_seq]

end OAI.NumberTheory.Langlands.TFun
