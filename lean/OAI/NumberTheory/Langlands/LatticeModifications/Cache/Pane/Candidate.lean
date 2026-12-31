module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Constructing functors from prescribed objects and jointly faithful tests.
Used twice: to define a functor on raw X using a single test (forget to
the source); then to define a functor on the positive Pad using a family
of tests (all sufficiently high Y readings). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
open CategoryTheory Limits

variable {X Y D J : Type} [SmallCategory X] [SmallCategory Y] [SmallCategory D]

structure Candidate (V : J → Y ⥤ D) where
  obj : X → Y
  target : J → X ⥤ D
  iso : ∀ j x, (V j).obj (obj x) ≅ (target j).obj x
  faith : ∀ {x y} {a b : obj x ⟶ obj y}, (∀ j, (V j).map a = (V j).map b) → a = b

namespace Candidate
variable {V : J → Y ⥤ D} (c : Candidate (X := X) V)

/-- Arrow realizing prescribed values. -/
def Matches {x y : X} (f : x ⟶ y) (a : c.obj x ⟶ c.obj y) : Prop :=
  ∀ j, (V j).map a ≫ (c.iso j y).hom = (c.iso j x).hom ≫ (c.target j).map f

def Ripe : Prop := ∀ {x y : X} (f : x ⟶ y), ∃ a, c.Matches f a

variable {c} {x y : X}

lemma Matches.uniq {f : x ⟶ y} {a b} (ha : c.Matches f a) (hb : c.Matches f b) :
    a = b := c.faith (fun j => by rw [← cancel_mono (c.iso j y).hom, ha, hb])

namespace Ripe
variable (h : c.Ripe)

@[instance_reducible]
def make : X ⥤ Y where
  obj := c.obj
  map f := (h f).choose
  map_id x := Matches.uniq (h _).choose_spec (fun j => by simp)
  map_comp f g := Matches.uniq (h _).choose_spec (fun j => by
    rw [Functor.map_comp, Category.assoc, (h g).choose_spec, ← Category.assoc,
      (h f).choose_spec, Category.assoc, Functor.map_comp])

lemma matches_map (f : x ⟶ y) : c.Matches f (h.make.map f) := (h f).choose_spec

def iso (j : J) : h.make ⋙ V j ≅ c.target j :=
  NatIso.ofComponents (c.iso j) (fun f => h.matches_map f j)

variable [Preadditive Y] [Preadditive D] [∀ j, (V j).Additive]

lemma add {f g l : x ⟶ y} (e : ∀ j, (c.target j).map l =
      (c.target j).map f + (c.target j).map g) :
    h.make.map l = h.make.map f + h.make.map g :=
  (h.matches_map l).uniq fun j => by
    rw [Functor.map_add, Preadditive.add_comp, h.matches_map, h.matches_map, e,
      Preadditive.comp_add]

instance [Preadditive X] [∀ j, (c.target j).Additive] : h.make.Additive where
  map_add {_ _ _ _} := h.add fun j => (c.target j).map_add

lemma additive {B : Type} [SmallCategory B] [Preadditive B] (l : B ⥤ X)
    (e : ∀ j, (l ⋙ c.target j).Additive) : (l ⋙ h.make).Additive where
  map_add {_ _ _ _} := h.add (fun j => (l ⋙ c.target j).map_add)

end Ripe

lemma matches_zero [HasZeroMorphisms Y] [HasZeroMorphisms D]
    [∀ j, (V j).PreservesZeroMorphisms]
    {f : x ⟶ y} (h : ∀ j, (c.target j).map f = 0) :
    c.Matches f 0 := fun j => by simp [h j]

end Candidate
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
