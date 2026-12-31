module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Buzz
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.BackBeat
public import OAI.NumberTheory.Langlands.DG.PostWhisk

/-! # Conjugating enhanced generator samples -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG

noncomputable section

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {R X Y Z : DGCat.{0}}
variable {I : Type*} {d : Filter I} [d.NeBot]
  {p : Buzz d X} {q : Buzz d Y}

def part (F : Enh X (Z ⇉ Y)) (z : Z.Obj) : Enh X Y :=
  (vert Y z).enh.comp F

lemma part_map (F : Enh X (Z ⇉ Y)) (z : Z.Obj) {x x'} (f : x ⟶ x') :
    (part F z).h.map f = atV (F.h.map f) z := by
  unfold part
  rw [DGCat.Obj.comp_h_map, Strict.enh_h_map]
  rfl

def changePart (F : Enh X (Z ⇉ Y)) {z z' : Z.Obj} (u : z ⟶ z') :
    (part F z).h ⟶ (part F z').h where
  app x := (F.ob x).h.map u
  naturality x x' f := by
    rw [part_map, part_map]
    exact (atV_nat (F.h.map f) u).symm


namespace Buzz

/-- One trivialization is enough for lifting boundedness and noNeg. -/
def like (p : Buzz d X) (x) : x ≅ p.a.h.obj x :=
  p.χ (Classical.choice (nonempty_of_neBot d)) x

section

variable [Stable Y]

lemma tone_neg {F G : Enh X Y} {x x' : X.Obj}
    (p : Buzz d X) (q : Buzz d Y)
    (h : Y.NoNeg (F.ob x) (G.ob x')) :
    Y.NoNeg (F.ob (p.a.ob x)) (q.a.ob (G.ob x')) :=
  h.of_iso (F.h.mapIso (p.like x)) (q.like _)

end

variable {A : Type} [SmallCategory A]

private def Same {C : Type} [Category C] {x y : C} (f : x ⟶ x) (g : y ⟶ y) : Prop :=
  ∃ i : x ≅ y, f ≫ i.hom = i.hom ≫ g

private lemma vertex {K : Shape} {a b : Diag K X} {f : a ⟶ a} {g : b ⟶ b}
    (x) (h : Same f g) : Same (atV f x) (atV g x) := by
  obtain ⟨i, h⟩ := h
  exact ⟨isoV i x, by rw [isoV_hom, ← atV_comp, ← atV_comp, h]⟩

private lemma transfer {C : Type} [Category C] {x y : C}
    {f f' : x ⟶ x} {g g' : y ⟶ y}
    (h : Same f g) (p : f = f') (q : g = g') : Same f' g' := p ▸ q ▸ h

section single

variable {F : Enh X Y}

lemma one [Stable Y] (i : A ⥤ X.Obj)
    (n : ∀ a a', Y.NoNeg (F.ob (i.obj a)) (F.ob (i.obj a')))
    (h : ∀ a, p.flit.Rings q.flit F.h (i.obj a)) :
    Sample i (postMap F p.g) (preMap F q.g) := by
  refine ⟨fun a a' => tone_neg p q (n a a'), fun a => (h a).key,
    fun a => ?_, fun {a b} u => ?_⟩
  · rw [atV_postMap, atV_preMap]
    exact (h a).key_g
  · rw [DGCat.Obj.comp_h_map, DGCat.Obj.comp_h_map]
    exact (h a).key_obj (h b) (i.map u)

omit [d.NeBot] in
lemma hear
    (e : F.comp p.a ≅ q.a.comp F)
    (h : postMap F p.g ≫ e.hom = e.hom ≫ preMap F q.g) :
    p.Echo q F.h := by
  intro x
  have k := vertex x (show Same _ _ from ⟨e, h⟩)
  exact transfer k (atV_postMap ..) (atV_preMap ..)

end single

section two

variable {F : Enh X (Z ⇉ Y)} {x : X.Obj}

omit [d.NeBot] in
private lemma push (p : Buzz d X) (F : Enh X (Z ⇉ Y)) (x z) :
    atV (atV (postMap F p.g) x) z = (part F z).h.map (atV p.g x) := by
  rw [atV_postMap, part_map]

omit [d.NeBot] in
private lemma pull (q : Buzz d Y) (F : Enh X (Z ⇉ Y)) (x z) :
    atV (atV (preMap F (post2 Z.bar q.g)) x) z = atV q.g ((part F z).ob x) := by
  rw [atV_preMap, atV_post2, atV_preMap]
  rfl

omit [d.NeBot] in
lemma hear_part
    (e : F.comp p.a ≅ (q.a.post Z.bar).comp F)
    (h : postMap F p.g ≫ e.hom = e.hom ≫ preMap F (post2 Z.bar q.g))
    (z) :
    p.Echo q (part F z).h := by
  intro x
  have k := vertex z (vertex x (show Same _ _ from ⟨e, h⟩))
  exact transfer k (push ..) (pull ..)

variable {B : Type} [SmallCategory B]

lemma two [Stable Y] (i : A ⥤ X.Obj) (l : B ⥤ Z.Obj)
    (hot : A → B → Prop)
    (c : ByRows (Y := Y) l hot)
    (n : ∀ a a' b b', hot a b → hot a' b' →
      Y.NoNeg ((part F (l.obj b)).ob (i.obj a)) ((part F (l.obj b')).ob (i.obj a')))
    (r : ∀ a b, hot a b →
      p.flit.Rings q.flit (part F (l.obj b)).h (i.obj a)) :
    Sample i (postMap F p.g) (preMap F (post2 Z.bar q.g)) := by
  refine byRows i l hot _ _ c ?_ (fun a b h => (r a b h).key) ?_ ?_ ?_
  · exact fun a a' b b' h h' =>
      tone_neg (F := part F (l.obj b)) (G := part F (l.obj b')) p q (n a a' b b' h h')
  · intro a b h
    rw [push, pull]
    exact (r a b h).key_g
  · intro a b b' h h' u
    change (F.ob (p.a.ob _)).h.map _ ≫ _ =
      _ ≫ (q.a.comp (F.ob _)).h.map _
    rw [DGCat.Obj.comp_h_map]
    exact (r a b h).key_functor (r a b' h') (changePart F (l.map u))
  · intro a a' b h h' u
    simp only [DGCat.Obj.comp_h_map, atV_post_enh]
    rw [← part_map, ← part_map]
    exact (r a b h).key_obj (r a' b h') (i.map u)

end two

end Buzz

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
