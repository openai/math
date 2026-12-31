module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Slab
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport

/-!
Pasting with commuting squares.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lab
open CategoryTheory DG

lemma Venue.Passport.comp_flat {ι : Type} {L : Lab ι} {A B C : L.Venue}
    {F : A.C ⟶ B.C} {G : B.C ⟶ C.C}
    (f : A.Passport B (.id _) 1 F) (g : B.Passport C (.id _) 1 G) :
    A.Passport C (.id _) 1 (F ≫ G) := by
  have := f.comp g
  rw [one_mul] at this
  exact this

variable {I ι κ : Type} {U : UFrame I} {L : Lab ι} {M : Lab κ}
  {A : I → Venue L} {B : I → Venue M} {X Y Z H : DGCat.{0}}
  {v : Z ⟶ (Catalog.family U A).book.C}
  {w : H ⟶ (Catalog.family U B).book.C}
  {f : ∀ i, (A i).C ⟶ (B i).C}

lemma Slab.pre {T : X ⟶ Y} {S : Z ⟶ H} {a : X ⟶ Z} {b : Y ⟶ H}
    (sl : Slab U A B S v w f) (sq : CommSq T a b S) :
    Slab U A B T (a ≫ v) (b ≫ w) f where
  cheap := sl.cheap
  eq := by rw [sq.w_assoc, sl.eq, Category.assoc]

end Lab

end OAI.NumberTheory.Langlands.LatticeModifications
