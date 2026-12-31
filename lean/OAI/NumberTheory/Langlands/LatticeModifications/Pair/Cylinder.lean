module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cross
public import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Operating on cylinders
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open CategoryTheory.Langlands

open scoped Ac

variable {S : Ac} [Tensor S] [Abel S] [TensorExact S]
variable {X Y Z A B a b : S}

omit [Tensor S] [TensorExact S] in
lemma square_pull_range {f : Mor X Y} {g : Mor A B} (p : IsoA X A) (q : IsoA Y B)
    (h : f ≫ₐ q.hom = p.hom ≫ₐ g) :
    q.hom.pull g.range = f.range := by
  apply q.hom_monic.push_injective
  rw [q.hom_epic.push_pull, ← Mor.range_seq, h, Mor.range_seq, p.hom_epic.range, Mor.push_top]

lemma left_range (X : S) (f : Mor Y Z) : (tLeft X).sub f.range = (X ◁ₐ f).range :=
  (tLeft_exact X).sub_range _

lemma right_range (f : Mor X Y) (Z : S) : (tRight Z).sub f.range = (f ▷ₐ Z).range :=
  (tRight_exact Z).sub_range _

lemma left_pull (X : S) (f : Mor Y Z) (U : Sb Z) :
    (tLeft X).sub (f.pull U) = (X ◁ₐ f).pull ((tLeft X).sub U) :=
  (tLeft_exact X).sub_pull ..

lemma right_pull (f : Mor X Y) (Z : S) (U : Sb Y) :
    (tRight Z).sub (f.pull U) = (f ▷ₐ Z).pull ((tRight Z).sub U) :=
  (tRight_exact Z).sub_pull ..

lemma left_push (X : S) (f : Mor Y Z) (U : Sb Y) :
    (tLeft X).sub (f.push U) = (X ◁ₐ f).push ((tLeft X).sub U) :=
  (tLeft_exact X).sub_push ..

lemma right_push (f : Mor X Y) (Z : S) (U : Sb X) :
    (tRight Z).sub (f.push U) = (f ▷ₐ Z).push ((tRight Z).sub U) :=
  (tRight_exact Z).sub_push ..

lemma assoc_sub_l (U : Sb X) (Y Z : S) :
    (tAssoc X Y Z).hom.pull ((tRight (Y ⊗ₒ Z)).sub U) = (tRight Z).sub ((tRight Y).sub U) := by
  obtain ⟨W, f, rfl⟩ := U.exists_range
  rw [right_range, right_range, right_range]
  exact square_pull_range (tAssoc _ _ _) _ (assoc_wr ..)

lemma assoc_sub_m (X : S) (U : Sb Y) (Z : S) :
    (tAssoc X Y Z).hom.pull ((tLeft X).sub ((tRight Z).sub U)) =
      (tRight Z).sub ((tLeft X).sub U) := by
  obtain ⟨W, f, rfl⟩ := U.exists_range
  rw [right_range, left_range, left_range, right_range]
  exact square_pull_range (tAssoc _ _ _) _ (tAssoc_nat ..)

lemma assoc_sub_r (X Y : S) (U : Sb Z) :
    (tAssoc X Y Z).hom.pull ((tLeft X).sub ((tLeft Y).sub U)) =
      (tLeft (X ⊗ₒ Y)).sub U := by
  obtain ⟨W, f, rfl⟩ := U.exists_range
  rw [left_range, left_range, left_range]
  exact square_pull_range (tAssoc _ _ _) _ (assoc_wl ..)

omit [Abel S] [TensorExact S] in
lemma cross_left (f : Mor X Y) (Z W : S) :
    f ▷ₐ (Z ⊗ₒ W) ≫ₐ (cross _ _ _).hom = (cross _ _ _).hom ≫ₐ Z ◁ₐ (f ▷ₐ W) := by
  simpa only [tMap_aid] using cross_nat f (aid Z) (aid W)

omit [Abel S] [TensorExact S] in
lemma cross_middle (X : S) (g : Mor Y Z) (W : S) :
    X ◁ₐ (g ▷ₐ W) ≫ₐ (cross _ _ _).hom = (cross _ _ _).hom ≫ₐ g ▷ₐ (X ⊗ₒ W) := by
  simpa only [tMap_aid] using cross_nat (aid X) g (aid W)

lemma cross_sub_l (U : Sb X) (Y Z : S) :
    (cross X Y Z).hom.pull ((tLeft Y).sub ((tRight Z).sub U)) =
      (tRight (Y ⊗ₒ Z)).sub U := by
  obtain ⟨W, f, rfl⟩ := U.exists_range
  rw [right_range, left_range, right_range]
  exact square_pull_range (cross _ _ _) _ (cross_left ..)

lemma cross_sub_m (X : S) (U : Sb Y) (Z : S) :
    (cross X Y Z).hom.pull ((tRight (X ⊗ₒ Z)).sub U) =
      (tLeft X).sub ((tRight Z).sub U) := by
  obtain ⟨W, f, rfl⟩ := U.exists_range
  rw [right_range, right_range, left_range]
  exact square_pull_range (cross _ _ _) _ (cross_middle ..)

lemma cross_sub_r (X Y : S) (U : Sb Z) :
    (cross X Y Z).hom.pull ((tLeft Y).sub ((tLeft X).sub U)) =
      (tLeft X).sub ((tLeft Y).sub U) := by
  obtain ⟨W, f, rfl⟩ := U.exists_range
  rw [left_range, left_range, left_range, left_range]
  exact square_pull_range (cross _ _ _) _ (cross_nat ..)

lemma iso_pull_spectator (U : Sb X) (e : IsoA Y Z) :
    (X ◁ₐ e.hom).pull ((tRight Z).sub U) = (tRight Y).sub U := by
  obtain ⟨W, f, rfl⟩ := U.exists_range
  rw [right_range, right_range]
  exact square_pull_range ((tLeft _).iso e) ((tLeft _).iso e)
    ((wr_seq_wl _ _).trans (wl_seq_wr _ _).symm)

omit [TensorExact S] in
lemma cross_pull_eq_push (U : Sb (Y ⊗ₒ X ⊗ₒ Z)) :
    (cross X Y Z).hom.pull U = (cross Y X Z).hom.push U := by
  rw [IsoA.pull_eq_push, cross_inv]

omit [TensorExact S] in
lemma amp_eq (B : S) (U : Sb (X ⊗ₒ Y)) :
    amp B U = (cross _ _ _).hom.pull ((tLeft B).sub U) := (cross_pull_eq_push _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
