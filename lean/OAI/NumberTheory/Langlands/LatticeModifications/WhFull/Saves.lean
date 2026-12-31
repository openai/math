module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Inlet

/-!
# Transport of positive readings
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull

open CategoryTheory Oriel

variable {C D : Type*} [Category* C] [Category* D]

/-- The comparison needed on a packet. Not necessarily a natural isomorphism:
it transports all tests of arrows into M against arrows with trivial endomorphisms
over target (in the slightly stronger form of being left-cancellative on endomorphisms).
`ff` and `gg` are frame identifications. -/
def Saves (F G : C ⥤ D) (M : C) {A B : D} (ff : F.obj M ⟶ A) (gg : G.obj M ⟶ B)
    (k : A ⟶ B) : Prop :=
  ∀ {X : C} (f : X ⟶ M) {Z : D} (g : Z ⟶ A), (∀ u v : Z ⟶ Z, u ≫ g = v ≫ g → u = v) →
    (Same (F.map f ≫ ff) g ↔ Same (G.map f ≫ gg) (g ≫ k))

namespace Saves

variable {F G H : C ⥤ D} {M : C} {A B E : D} {ff : F.obj M ⟶ A} {gg : G.obj M ⟶ B}
  {hh : H.obj M ⟶ E} {k : A ⟶ B} {l : B ⟶ E}

theorem trans (s : Saves F G M ff gg k) (t : Saves G H M gg hh l) [Mono k] :
    Saves F H M ff hh (k ≫ l) := by
  intro X f Z g h
  rw [s f g h, t f (g ≫ k), Category.assoc]
  intro u v
  simp_rw [← Category.assoc, cancel_mono]
  exact h u v

theorem symm {i : A ≅ B} (s : Saves F G M ff gg i.hom) :
    Saves G F M gg ff i.inv := by
  intro X f Z g h
  rw [s f (g ≫ i.inv), Category.assoc, i.inv_hom_id, Category.comp_id]
  intro u v
  simp_rw [← Category.assoc, cancel_mono]
  exact h u v

theorem of_iso (i : F ≅ G) [Mono k] (e : i.hom.app M ≫ gg = ff ≫ k) :
    Saves F G M ff gg k := by
  intro X f Z g _
  have a := (Same.of_iso F G i f).post gg
  rw [Category.assoc, e, ← Category.assoc] at a
  exact ⟨fun s => a.symm.trans (s.post _), fun s => Same.cancel k (a.trans s)⟩

end Saves

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull
