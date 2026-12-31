module

public import OAI.NumberTheory.Langlands.DG.FullDom
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Partial positive diagrams

A `Pad` is an elementary helper for raw data used in P4 §97 and its P5 applications:
the domain of the **positive** data. We always include *mixed*
arrows; in our applications their action will be forced when we know the
action on arrows in one variable at a time.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open CategoryTheory DG

variable {S X : Type}

/-- A domain in a rectangle adjoined with the full product hom sets. -/
structure Pad (d : S → X → Prop) where
  s : S
  x : X
  ok : d s x

namespace Pad

variable [SmallCategory S] [SmallCategory X] {d : S → X → Prop}

/-- Arrows in the pad. -/
@[ext] structure Arrow (A B : Pad d) where
  s : A.s ⟶ B.s
  x : A.x ⟶ B.x

instance : SmallCategory (Pad d) where
  Hom := Arrow
  id _ := ⟨𝟙 _, 𝟙 _⟩
  comp f g := ⟨f.s ≫ g.s, f.x ≫ g.x⟩
  id_comp _ := Arrow.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Arrow.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Arrow.ext (Category.assoc ..) (Category.assoc ..)

@[ext]
lemma hom_ext {A B : Pad d} {f g : A ⟶ B} (hs : f.s = g.s) (hx : f.x = g.x) :
    f = g :=
  Arrow.ext hs hx

@[simp] lemma id_s (A : Pad d) : Arrow.s (𝟙 A) = 𝟙 A.s := rfl
@[simp] lemma id_x (A : Pad d) : Arrow.x (𝟙 A) = 𝟙 A.x := rfl

@[simp] lemma comp_s {A B C : Pad d} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).s = f.s ≫ g.s := rfl
@[simp] lemma comp_x {A B C : Pad d} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).x = f.x ≫ g.x := rfl

variable (d)

/-- One row, s fixed. -/
@[instance_reducible]
def row (s : S) : FullDom (d s) ⥤ Pad d where
  obj x := ⟨s, x.val, x.ok⟩
  map f := ⟨𝟙 _, f⟩
  map_id _ := rfl
  map_comp _ _ := Arrow.ext (Category.id_comp _).symm rfl

/-- One column, x fixed. -/
@[instance_reducible]
def col (x : X) : FullDom (fun s => d s x) ⥤ Pad d where
  obj s := ⟨s.val, x, s.ok⟩
  map f := ⟨f, 𝟙 _⟩
  map_id _ := rfl
  map_comp _ _ := Arrow.ext rfl (Category.id_comp _).symm


/-- Map into a pad. -/
@[instance_reducible]
def mkFunctor {I : Type} [SmallCategory I] (F : I ⥤ S) (G : I ⥤ X)
    (ok : ∀ i, d (F.obj i) (G.obj i)) : I ⥤ Pad d where
  obj i := ⟨F.obj i, G.obj i, ok i⟩
  map f := ⟨F.map f, G.map f⟩
  map_id _ := Arrow.ext (F.map_id _) (G.map_id _)
  map_comp _ _ := Arrow.ext (F.map_comp ..) (G.map_comp ..)

/-- Projection. -/
@[instance_reducible]
def fst : Pad d ⥤ S where
  obj := Pad.s
  map := Arrow.s
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Projection. -/
@[instance_reducible]
def snd : Pad d ⥤ X where
  obj := Pad.x
  map := Arrow.x
  map_id _ := rfl
  map_comp _ _ := rfl

variable {C D : Type} [SmallCategory C] [SmallCategory D]
variable (E : D ⥤ X ⥤ C)

@[instance_reducible]
def asPad (F : S ⥤ D) : Pad d ⥤ C where
  obj A := (E.obj (F.obj A.s)).obj A.x
  map {A B} f := (E.map (F.map f.s)).app A.x ≫ (E.obj (F.obj B.s)).map f.x
  map_id A := by simp
  map_comp f g := by
    simp only [comp_s, comp_x, Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [NatTrans.naturality_assoc]


/-- Evaluate a diagram on a pad. -/
@[instance_reducible]
def render : (S ⥤ D) ⥤ Pad d ⥤ C where
  obj := asPad d E
  map {F G} u := {
    app A := (E.map (u.app A.s)).app A.x
    naturality {A B} f := by
      dsimp [asPad]
      rw [Category.assoc, NatTrans.naturality, ← Category.assoc, ← NatTrans.comp_app,
        ← E.map_comp, u.naturality, E.map_comp, NatTrans.comp_app, Category.assoc] }
  map_id _ := by ext; simp [asPad]
  map_comp _ _ := by ext; simp

/-- Evaluate on one row-domain. -/
@[instance_reducible]
def probe (p : X → Prop) : D ⥤ FullDom p ⥤ C :=
  E ⋙ (Functor.whiskeringLeft _ _ _).obj (FullDom.inc p)

lemma asPad_row {d : S → X → Prop} (F : S ⥤ D) {s : S} {x y : X}
    (hx : d s x) (hy : d s y) (g : x ⟶ y) :
    (asPad d E F).map (X := ⟨s,x,hx⟩) (Y := ⟨s,y,hy⟩) ⟨𝟙 _,g⟩ = (E.obj (F.obj s)).map g := by
  simp [asPad]

lemma asPad_col {d : S → X → Prop} (F : S ⥤ D) {s t : S} {x : X}
    (hs : d s x) (ht : d t x) (f : s ⟶ t) :
    (asPad d E F).map (X := ⟨s,x,hs⟩) (Y := ⟨t,x,ht⟩) ⟨f,𝟙 _⟩ = (E.map (F.map f)).app x := by
  simp [asPad]


variable {d} {E}

/-- A pair where Hom is computed by evaluation on a row domain. -/
def Fully (E : D ⥤ X ⥤ C) (p : X → Prop) (a b : D) : Prop :=
  Function.Bijective ((probe E p).map (X := a) (Y := b))

lemma Fully.ext {p : X → Prop} {a b : D} (h : Fully E p a b) {f g : a ⟶ b}
    (e : ∀ x, p x → (E.map f).app x = (E.map g).app x) : f = g := by
  apply h.1
  exact NatTrans.ext (funext fun x => e x.val x.ok)

/-- Full faithfulness from row/pair tests. -/
lemma bijective_render (F G : S ⥤ D)
    (single : ∀ s, Fully E (d s) (F.obj s) (G.obj s))
    (pairs : ∀ s t, Fully E (fun x => d s x ∧ d t x) (F.obj s) (G.obj t)) :
    Function.Bijective ((render d E).map (X := F) (Y := G)) := by
  constructor
  · intro u v e
    ext s
    refine (single s).ext fun x hx => ?_
    exact congr($(e).app ⟨s,x,hx⟩)
  intro v
  change asPad d E F ⟶ asPad d E G at v
  let get (s : S) : (probe E (d s)).obj (F.obj s) ⟶ (probe E (d s)).obj (G.obj s) := {
    app x := v.app ⟨s, x.val, x.ok⟩
    naturality {x y} g := by
      have n := v.naturality ((row d s).map g)
      dsimp [row] at n
      rw [asPad_row, asPad_row] at n
      exact n }
  choose u spec using fun s => (single s).2 (get s)
  have su (s x) (h : d s x) :
      (E.map (u s)).app x = v.app ⟨s,x,h⟩ := congr($(spec s).app ⟨x,h⟩)
  refine ⟨⟨u, ?_⟩, NatTrans.ext (funext fun A => su A.s A.x A.ok)⟩
  intro s t f
  refine (pairs s t).ext ?_
  rintro x ⟨a,b⟩
  rw [E.map_comp, E.map_comp, NatTrans.comp_app, NatTrans.comp_app, su s x a, su t x b,
    ← asPad_col E (d := d) F a b, ← asPad_col E (d := d) G a b, v.naturality]

end Pad

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
