module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Belt

/-!
# Arrows up to isomorphism
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory DG


variable {C D : Type} [Category.{0} C] [Category.{0} D]
variable {X Y X' Y' X'' Y'' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} {k : X'' ⟶ Y''}

/-- Same up to isomorphism. -/
def Echo (f : X ⟶ Y) (g : X' ⟶ Y') : Prop :=
  ∃ (e : X ≅ X') (d : Y ≅ Y'), f ≫ d.hom = e.hom ≫ g

namespace Echo

@[refl] lemma refl (f : X ⟶ Y) : Echo f f :=
  ⟨.refl _,.refl _,by simp⟩

lemma of_eq {g : X ⟶ Y} (e : f = g) : Echo f g := e ▸ refl _

@[symm] lemma symm : Echo f g → Echo g f
  | ⟨e,d,w⟩ => ⟨e.symm,d.symm,by
    rw [← cancel_epi e.hom, ← Category.assoc, ← w]
    simp⟩

lemma trans : Echo f g → Echo g k → Echo f k
  | ⟨e,d,w⟩, ⟨e',d',w'⟩ => ⟨e ≪≫ e',d ≪≫ d',by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc,w,
      Category.assoc,w',Category.assoc]⟩

lemma square (a : X ⟶ X') (b : Y ⟶ Y') [IsIso a] [IsIso b]
    (w : f ≫ b = a ≫ g) : Echo f g :=
  ⟨asIso a, asIso b, w⟩

lemma pre (a : X' ⟶ X) [IsIso a] : Echo (a ≫ f) f :=
  square a (𝟙 _) (Category.comp_id _)

lemma post (b : Y ⟶ Y') [IsIso b] : Echo (f ≫ b) f :=
  (square (𝟙 _) b (Category.id_comp _).symm).symm

lemma iso (p : Echo f g) (h : IsIso f) : IsIso g := by
  obtain ⟨e,d,w⟩ := p
  have : IsIso (e.hom ≫ g) := by rw [← w]; infer_instance
  exact IsIso.of_isIso_comp_left e.hom g

lemma map (F : C ⥤ D) : Echo f g → Echo (F.map f) (F.map g)
  | ⟨e,d,w⟩ => ⟨F.mapIso e,F.mapIso d,
    (F.map_comp _ _).symm.trans ((congrArg F.map w).trans (F.map_comp _ _))⟩

lemma reflect (F : C ⥤ D) [F.Full] [F.Faithful] (p : Echo (F.map f) (F.map g)) :
    Echo f g := by
  obtain ⟨e,d,w⟩ := p
  exact ⟨F.preimageIso e,F.preimageIso d,F.map_injective (by simpa)⟩

lemma via {F G : C ⥤ D} (i : F ≅ G) (f : X ⟶ Y) : Echo (F.map f) (G.map f) :=
  ⟨i.app _,i.app _,i.hom.naturality _⟩

lemma route {F G : C ⥤ D} (i : F = G) (f : X ⟶ Y) : Echo (F.map f) (G.map f) :=
  via (eqToIso i) f

end Echo

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
