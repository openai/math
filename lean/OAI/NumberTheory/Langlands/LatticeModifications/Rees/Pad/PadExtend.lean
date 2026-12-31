module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Pad

/-!
# Partial currying from positive diagrams

P4 §97 helper for extending positive evaluation data from good domains.
The safety condition for mixed arrows says the diagram vanishes if the domain
doesn't widen in the outer variable. We thus don't have to reason about
naturality of every comparison at the mixed arrows separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees.Pad

open CategoryTheory DG

variable {S X C D : Type} [SmallCategory S] [SmallCategory X]
  [SmallCategory C] [SmallCategory D] {d : S → X → Prop}

/-- If the domain doesn't widen, the diagram maps every mixed arrow to zero. -/
def Clean [Limits.HasZeroMorphisms C] (F : Pad d ⥤ C) : Prop :=
  ∀ ⦃A B : Pad d⦄ (f : A ⟶ B), (¬ ∀ x, d A.s x → d B.s x) → F.map f = 0

/-- Rowwise realization on the positive locus. -/
structure Rows (F : Pad d ⥤ C) (E : D ⥤ X ⥤ C) where
  obj : S → D
  iso (s : S) : (probe E (d s)).obj (obj s) ≅ row d s ⋙ F

namespace Rows

variable {F : Pad d ⥤ C} {E : D ⥤ X ⥤ C}
variable (R : Rows F E)

/-- Full faithfulness on intersections. -/
structure Full : Prop where
  double (s t : S) : Fully E (fun x => d s x ∧ d t x) (R.obj s) (R.obj t)
  triple (s t u : S) :
    Fully E (fun x => d s x ∧ d t x ∧ d u x) (R.obj s) (R.obj u)

/-- Positive identification. -/
def app (A : Pad d) : (E.obj (R.obj A.s)).obj A.x ≅ F.obj A :=
  (R.iso A.s).app ⟨A.x,A.ok⟩


@[instance_reducible]
def frame : Pad d ⥤ C where
  obj A := (E.obj (R.obj A.s)).obj A.x
  map {A B} f := (R.app A).hom ≫ F.map f ≫ (R.app B).inv
  map_id A := by rw [F.map_id, Category.id_comp]; exact Iso.hom_inv_id _
  map_comp f g := by simp [Category.assoc]

lemma along (s : S) {x y} (hx : d s x) (hy : d s y) (g : x ⟶ y) :
    R.frame.map (X := ⟨s,x,hx⟩) (Y := ⟨s,y,hy⟩) ⟨𝟙 _,g⟩ = (E.obj (R.obj s)).map g := by
  dsimp [frame]
  rw [← Category.assoc, Iso.comp_inv_eq]
  exact ((R.iso s).hom.naturality (X := ⟨x,hx⟩) (Y := ⟨y,hy⟩) g).symm

def across {s t : S} (f : s ⟶ t) :
    (probe E (fun x => d s x ∧ d t x)).obj (R.obj s) ⟶
    (probe E (fun x => d s x ∧ d t x)).obj (R.obj t) where
  app x := R.frame.map (X := ⟨s,x.val,x.ok.1⟩) (Y := ⟨t,x.val,x.ok.2⟩) ⟨f,𝟙 _⟩
  naturality {x y} g := by
    change (E.obj _).map _ ≫ _ = _ ≫ (E.obj _).map _
    rw [← R.along s x.ok.1 y.ok.1, ← R.along t x.ok.2 y.ok.2, ← R.frame.map_comp,
      ← R.frame.map_comp]
    exact congrArg R.frame.map (by ext <;> simp)


variable (h : R.Full)

def move (h : R.Full) {s t} (f : s ⟶ t) : R.obj s ⟶ R.obj t :=
  ((h.double s t).2 (R.across f)).choose

lemma alongCol {s t} {x : X} (hs : d s x) (ht : d t x) (f : s ⟶ t) :
    (E.map (R.move h f)).app x =
      R.frame.map (X := ⟨s,x,hs⟩) (Y := ⟨t,x,ht⟩) ⟨f,𝟙 _⟩ := by
  have e := ((h.double s t).2 (R.across f)).choose_spec
  exact congr($(e).app ⟨x,hs,ht⟩)

/-- Currying a partial positive diagram. -/
@[instance_reducible]
def extend (h : R.Full) : S ⥤ D where
  obj := R.obj
  map := R.move h
  map_id s := by
    refine (h.double s s).ext ?_
    rintro x ⟨hs,_⟩
    rw [R.alongCol h hs hs, E.map_id]
    exact R.frame.map_id ⟨s,x,hs⟩
  map_comp {s t u} f g := by
    refine (h.triple s t u).ext ?_
    rintro x ⟨hs,ht,hu⟩
    rw [E.map_comp, NatTrans.comp_app, R.alongCol h hs hu,
      R.alongCol h hs ht, R.alongCol h ht hu, ← R.frame.map_comp]
    exact congrArg R.frame.map (Arrow.ext rfl (Category.id_comp _).symm)

section

open Limits

variable [Preadditive C] [Preadditive D] [E.Additive]


omit [Preadditive D] [E.Additive] in
lemma clean_frame (clean : Clean F) : Clean R.frame := by
  intro A B f hf
  dsimp [frame]
  rw [clean f hf, zero_comp, comp_zero]

lemma frame_eq (clean : Clean F) {A B : Pad d} (f : A ⟶ B) :
    R.frame.map f = (asPad d E (R.extend h)).map f := by
  dsimp [asPad, extend]
  by_cases hg : ∀ x, d A.s x → d B.s x
  · rw [R.alongCol h A.ok (hg _ A.ok), ← R.along B.s (hg _ A.ok) B.ok, ← R.frame.map_comp]
    exact congrArg R.frame.map (Arrow.ext (Category.comp_id _).symm (Category.id_comp _).symm)
  have z : R.move h f.s = 0 := by
    refine (h.double A.s B.s).ext ?_
    rintro x ⟨hs,ht⟩
    rw [R.alongCol h hs ht, E.map_zero]
    exact R.clean_frame clean _ hg
  rw [z, R.clean_frame clean f hg, E.map_zero]
  exact zero_comp.symm

/-- Recognition isomorphism from partial currying. -/
def rendered (clean : Clean F) : (render d E).obj (R.extend h) ≅ F :=
  NatIso.ofComponents R.app (by
    intro A B f
    change (asPad d E (R.extend h)).map f ≫ _ = _
    rw [← R.frame_eq h clean]
    dsimp [frame]
    simp [Category.assoc])


/-- If the partial diagram is additive along columns, so is the extension. -/
lemma additive [Preadditive S] (ad : ∀ x : X, (col d x ⋙ F).Additive) :
    (R.extend h).Additive := by
  constructor
  intro s t f g
  refine (h.double s t).ext ?_
  rintro x ⟨hs,ht⟩
  dsimp [extend]
  rw [E.map_add, NatTrans.app_add, R.alongCol h hs ht,
    R.alongCol h hs ht, R.alongCol h hs ht]
  have ax := ad x
  let A : Pad d := ⟨s,x,hs⟩
  let B : Pad d := ⟨t,x,ht⟩
  have e : F.map (X := A) (Y := B) ⟨f+g,𝟙 _⟩ =
      F.map (X := A) (Y := B) ⟨f,𝟙 _⟩ + F.map (X := A) (Y := B) ⟨g,𝟙 _⟩ :=
    (col d x ⋙ F).map_add (X := ⟨s,hs⟩) (Y := ⟨t,ht⟩) (f := f) (g := g)
  dsimp [frame]
  rw [e, Preadditive.add_comp, Preadditive.comp_add]

end

end Rows

end OAI.NumberTheory.Langlands.LatticeModifications.Rees.Pad
