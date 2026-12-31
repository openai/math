module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Bounce
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Domination

/-!
# Lifting trails

A trail through a family of positive diagrams may borrow any member of the
family as cancelling corner in a bounce step. Suppose they all lift along
a clear readout. Then we can realize the trail too; along it realizations are
ordered by ranks, universally after exact transformations.

The trail can also be restricted to rows; this will bootstrap realizability
by testing on relations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open _root_.CategoryTheory Limits DG


variable {C C' : TriCat.{0}}

/-- Test all prices, universally after exact transformations. -/
def Below (C : TriCat.{0}) (F G : C) : Prop :=
  ∀ (C' : TriCat.{0}) (E : C ⥤ C') (_ : TriCat.Exact E) (P : Price C'),
    Dominated P (E.obj F) P (E.obj G)

namespace Below
variable {F G H : C}

lemma of_iso (i : F ≅ G) : Below C F G :=
  fun _ E _ _ => Dominated.iso (E.mapIso i)

lemma refl (C : TriCat.{0}) (F : C) : Below C F F :=
  of_iso (Iso.refl _)

lemma trans (h : Below C F G) (g : Below C G H) : Below C F H :=
  fun _ E e P => (h _ E e P).trans (g _ E e P)

end Below

lemma Card.below {F G L : C} {a : G ⟶ F} {b : G ⟶ L}
    {c : F ⟶ L} {d : L ⟶ L} (h : Card C a b c d) : Below C F G :=
  fun _ _ e P => dominated_of_ext P (h.map e).ext

variable {T : Turf} {I J K : Type} [SmallCategory I] [SmallCategory K]

/-- All values positive. -/
def Pos (f : I ⥤ T.D.Obj) : Prop := ∀ x, T.ok (f.obj x)


lemma Pos.quiet {f g : I ⥤ T.D.Obj} (s : T.Sound) (p : Pos f) (q : Pos g) :
    Quiet f g := fun _ _ => s _ _ (p _) (q _)

lemma Cooks.post {T' : Turf} {E : Enh T.D T'.D} (c : Cooks E)
    {f : I ⥤ T.D.Obj} (p : Pos f) : Pos (f ⋙ E.h) :=
  fun _ => c _ (p _)

/-- A path through positive diagrams. A bounce step borrows its cancelling
corner from the fixed family `l`. -/
def Trail (l : J → I ⥤ T.D.Obj) :
    (I ⥤ T.D.Obj) → (I ⥤ T.D.Obj) → Prop :=
  Relation.ReflTransGen fun f g =>
    Pos g ∧ (Nonempty (f ≅ g) ∨ ∃ j, Bounce f g (l j))

namespace Trail

variable {l : J → I ⥤ T.D.Obj} {f g : I ⥤ T.D.Obj}

lemma pos (r : Trail l f g) (p : Pos f) : Pos g := by
  cases r with
  | refl => exact p
  | tail _ e => exact e.1

lemma restrict (r : Trail l f g) (u : K ⥤ I) :
    Trail (fun j => u ⋙ l j) (u ⋙ f) (u ⋙ g) := by
  induction r with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih =>
    refine Relation.ReflTransGen.tail ih ⟨fun _ => e.1 _,?_⟩
    rcases e.2 with ⟨i⟩ | ⟨j,h⟩
    · exact Or.inl ⟨Functor.isoWhiskerLeft u i.some⟩
    · exact Or.inr ⟨j,h.restrict u⟩

variable {E : C ⥤ I ⥤ T.D.Obj} (v : Clear C E) (s : T.Sound)
  (pl : ∀ j, Pos (l j))
  (al : ∀ j, ∃ L, Nonempty (E.obj L ≅ l j))

include v s pl al

lemma raise {F : C} (p : Pos f) (i : E.obj F ≅ f) (r : Trail l f g) :
    ∃ G, Nonempty (E.obj G ≅ g) ∧ Below C F G := by
  induction r with
  | refl => exact ⟨_,⟨i⟩, Below.refl C F⟩
  | tail r e ih =>
    obtain ⟨G,⟨k⟩,b⟩ := ih
    rcases e.2 with ⟨t⟩ | ⟨j,h⟩
    · exact ⟨G,⟨k ≪≫ t.some⟩,b⟩
    · obtain ⟨_,⟨u⟩⟩ := al j
      obtain ⟨_,_,_,_,_,card,iso⟩ := h.raise v k u
        (Pos.quiet s (pos r p) (pl j))
        (Pos.quiet s e.1 (pl j))
        (Pos.quiet s (pl j) (pl j))
      exact ⟨_,iso,b.trans card.below⟩

lemma possible {j} (r : Trail l (l j) g) : ∃ G, Nonempty (E.obj G ≅ g) := by
  obtain ⟨_,⟨i⟩⟩ := al j
  obtain ⟨_,h,_⟩ := r.raise v s pl al (pl j) i
  exact ⟨_,h⟩

lemma below {j} {F G} (i : E.obj F ≅ l j) (k : E.obj G ≅ g)
    (r : Trail l (l j) g) : Below C F G := by
  obtain ⟨_,⟨h⟩,b⟩ := r.raise v s pl al (pl j) i
  have pg := r.pos (pl j)
  obtain ⟨e,_⟩ := v.ff.iso ((Pos.quiet s pg pg).of_iso h.symm k.symm) (h ≪≫ k.symm)
  exact b.trans (.of_iso e)

end Trail

lemma Rally.Path.trail {S : Type} [SmallCategory S] [Preadditive S]
    {r : Rack S} {src dst : Turf} {e : Rally src dst}
    {f : J → r.trip ⥤ src.D.Obj} {g h : r.trip ⥤ e.part.D.Obj}
    (p : e.Path r f g h) : Trail (fun j => f j ⋙ e.stair.h) g h := by
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ u ih => exact Relation.ReflTransGen.tail ih ⟨u.1,u.2.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
