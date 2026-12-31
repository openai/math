module

public import Mathlib.CategoryTheory.Limits.IsLimit

/-! # Gluable demands for fillers -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealCell

open CategoryTheory Limits

universe u

variable {C : Type u} [Category.{0} C]

/-- A presheaf demand over Y, with gluing. -/
structure Demand (Y : C) where
  obj : C → Type
  pull {X A} : (A ⟶ X) → obj X → obj A
  p {X} : obj X → (X ⟶ Y)
  id {X} (x : obj X) : pull (𝟙 X) x = x
  comp {X A B} (f : B ⟶ A) (g : A ⟶ X) (x : obj X) :
    pull (f ≫ g) x = pull f (pull g x)
  w {X A} (f : A ⟶ X) (x : obj X) :
    p (pull f x) = f ≫ p x
  glue {J : Type} [SmallCategory J] {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c)
    (a : ∀ i, obj (F.obj i)) (w : ∀ i j (f : i ⟶ j), pull (F.map f) (a j) = a i) :
    ∃ u : obj c.pt, ∀ i, pull (c.ι.app i) u = a i
  ext {J : Type} [SmallCategory J] {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c)
    {a b : obj c.pt} (h : ∀ i, pull (c.ι.app i) a = pull (c.ι.app i) b) : a = b

variable {Y : C}

def Demand.yoneda {X} (p : X ⟶ Y) : Demand Y where
  obj A := A ⟶ X
  pull f g := f ≫ g
  p g := g ≫ p
  id _ := Category.id_comp _
  comp _ _ _ := Category.assoc ..
  w _ _ := Category.assoc ..
  glue hc a w := by
    exact ⟨hc.desc { pt := X
                     ι := { app := a
                            naturality := fun i j f => (w i j f).trans (Category.comp_id _).symm } },
      hc.fac _⟩
  ext hc _ _ h := hc.hom_ext h

def Lifts {A B} (f : A ⟶ B) (p : Demand Y) (b : B ⟶ Y) : Prop :=
  ∀ a, p.p a = f ≫ b → ∃ l, p.pull f l = a ∧ p.p l = b

theorem Lifts.comp {A B D} {f : A ⟶ B} {g : B ⟶ D} {p : Demand Y} {b : D ⟶ Y}
    (hf : Lifts f p (g ≫ b)) (hg : Lifts g p b) : Lifts (f ≫ g) p b := by
  intro a ha
  rw [Category.assoc] at ha
  obtain ⟨l,rfl,e⟩ := hf a ha
  obtain ⟨m,rfl,h⟩ := hg l e
  exact ⟨m,p.comp ..,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.SealCell
