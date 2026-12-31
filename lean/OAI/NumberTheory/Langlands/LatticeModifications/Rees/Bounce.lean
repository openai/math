module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Positive
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Rally

/-!
# Lifting bounce deformations

Suppose some stable category of realizations, with ordinary functor-valued
readout at positive indices: exact at each index, fully faithful on negative
orthogonal pairs. We lift pullback diagrams (bounce steps) into the category.
Given three corners already lifted (in fact two objects), the fourth is
made by a fiber; its positive readout recovers the wanted one, *naturally*
thanks to orthogonality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open _root_.CategoryTheory Limits DG


variable {C C' : TriCat.{0}}

/-- A bounce square (with sign on one half already applied). -/
def Card (C : TriCat.{0}) {F G L : C} (a : G ⟶ F) (b : G ⟶ L)
    (c : F ⟶ L) (d : L ⟶ L) : Prop :=
  C.tri (biprod.lift a b) (biprod.desc c d)

namespace Card

variable {F G L : C} {a : G ⟶ F} {b : G ⟶ L} {c : F ⟶ L} {d : L ⟶ L}

lemma ext (h : Card C a b c d) : C.ext G (F ⊞ L) L := ⟨_, _, h⟩

lemma make (C : TriCat.{0}) {F L : C} (c : F ⟶ L) (d : L ⟶ L) :
    ∃ (G : C) (a : G ⟶ F) (b : G ⟶ L), Card C a b c d := by
  obtain ⟨G,f,h⟩ := C.fiber (biprod.desc c d)
  refine ⟨G,f ≫ biprod.fst,f ≫ biprod.snd,?_⟩
  unfold Card
  have eq : biprod.lift (f ≫ biprod.fst) (f ≫ biprod.snd) = f := by ext <;> simp
  rwa [eq]

lemma map (h : Card C a b c d) {E : C ⥤ C'} (t : TriCat.Exact E) :
    Card C' (E.map a) (E.map b) (E.map c) (E.map d) := by
  have := t.additive
  have := preservesBinaryBiproducts_of_preservesBinaryProducts E
  refine (t h).of_iso (Iso.refl _) (E.mapBiprod _ _) (Iso.refl _) ?_ ?_
  · rw [biprod.map_lift_mapBiprod]; simp
  · rw [biprod.mapBiprod_hom_desc]; simp


lemma iso {G' : C} {a' : G' ⟶ F} {b' : G' ⟶ L}
    (h : Card C a b c d) (k : Card C a' b' c d) :
    ∃ i : G ≅ G', i.hom ≫ a' = a ∧ i.hom ≫ b' = b := by
  obtain ⟨i,e⟩ := TriCat.tri.fiber_iso h k
  refine ⟨i,?_,?_⟩
  · simpa using e =≫ biprod.fst
  · simpa using e =≫ biprod.snd

lemma of_iso (h : Card C a b c d) {F' G' L' : C}
    (i : F ≅ F') (j : G ≅ G') (k : L ≅ L') :
    Card C (j.inv ≫ a ≫ i.hom) (j.inv ≫ b ≫ k.hom)
      (i.inv ≫ c ≫ k.hom) (k.inv ≫ d ≫ k.hom) := by
  refine TriCat.tri.of_iso h j (biprod.mapIso i k) k ?_ ?_
  · ext <;> simp
  · ext <;> simp

end Card

variable {D : DGCat.{0}} [Stable D]

lemma Card.monic {G F L W : D.Obj} {a : G ⟶ F} {b : G ⟶ L} {c : F ⟶ L} {d : L ⟶ L}
    (h : Card D.triCat a b c d) (n : D.NoNeg W L) {u v : W ⟶ G}
    (ea : u ≫ a = v ≫ a) (eb : u ≫ b = v ≫ b) : u = v := by
  obtain ⟨_,t⟩ := TriCat.tri.rot' h (D.triCat.shift_neg_one L)
  apply t.lift_ext (fun _ => ((D.noNeg_shift.mp n) (-1) (by decide)).allEq _ _)
  ext <;> simp [ea,eb]


variable {I J : Type} [SmallCategory I] [SmallCategory J]

/-- An exact positive readout, fully faithful under negative orthogonality. -/
structure Clear (C : TriCat.{0}) (E : C ⥤ I ⥤ D.Obj) : Prop where
  ff : QuietFF E
  exact (x : I) : TriCat.Exact (C := C) (D := D.triCat) (E ⋙ (evaluation _ _).obj x)

namespace Bounce

variable {f g l f' g' l' : I ⥤ D.Obj}

lemma restrict (h : Bounce f g l) (r : J ⥤ I) : Bounce (r ⋙ f) (r ⋙ g) (r ⋙ l) := by
  obtain ⟨_,_,_,_,t⟩ := h
  exact ⟨Functor.whiskerLeft r _,Functor.whiskerLeft r _,Functor.whiskerLeft r _,
    Functor.whiskerLeft r _,fun _ => t _⟩

lemma of_iso (h : Bounce f g l) (i : f ≅ f') (j : g ≅ g') (k : l ≅ l') :
    Bounce f' g' l' := by
  obtain ⟨a,b,c,d,t⟩ := h
  exact ⟨j.inv ≫ a ≫ i.hom, j.inv ≫ b ≫ k.hom, i.inv ≫ c ≫ k.hom,
    k.inv ≫ d ≫ k.hom, fun x => Card.of_iso (t x) (i.app x) (j.app x) (k.app x)⟩

private lemma uniq {a : g ⟶ f} {b : g ⟶ l} {a' : g' ⟶ f} {b' : g' ⟶ l}
    {c : f ⟶ l} {d : l ⟶ l}
    (t : ∀ x, Card D.triCat (a.app x) (b.app x) (c.app x) (d.app x))
    (t' : ∀ x, Card D.triCat (a'.app x) (b'.app x) (c.app x) (d.app x))
    (q : Quiet g l) : Nonempty (g' ≅ g) := by
  choose i ea eb using fun x => (t x).iso (t' x)
  refine ⟨(NatIso.ofComponents i ?_).symm⟩
  intro x y u
  apply (t' y).monic (q x y)
  · rw [Category.assoc, ea, a.naturality, Category.assoc, a'.naturality,
      ← Category.assoc, ea]
  · rw [Category.assoc, eb, b.naturality, Category.assoc, b'.naturality,
      ← Category.assoc, eb]

/-- Realize a bounce step. -/
lemma raise {E : C ⥤ I ⥤ D.Obj} (v : Clear C E)
    (h : Bounce f g l) {F L : C} (i : E.obj F ≅ f) (j : E.obj L ≅ l)
    (qf : Quiet f l) (qg : Quiet g l) (ql : Quiet l l) :
    ∃ (G : C) (a : G ⟶ F) (b : G ⟶ L) (c : F ⟶ L) (d : L ⟶ L),
      Card C a b c d ∧ Nonempty (E.obj G ≅ g) := by
  obtain ⟨_,_,c,d,t⟩ := h.of_iso i.symm (Iso.refl _) j.symm
  obtain ⟨c,rfl⟩ := (v.ff (qf.of_iso i.symm j.symm)).surjective c
  obtain ⟨d,rfl⟩ := (v.ff (ql.of_iso j.symm j.symm)).surjective d
  obtain ⟨_,a,b,r⟩ := Card.make C c d
  exact ⟨_,_,_,_,_,r,uniq (a' := E.map a) (b' := E.map b) t
    (fun x => r.map (v.exact x)) (qg.of_iso (Iso.refl _) j.symm)⟩

end Bounce

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
