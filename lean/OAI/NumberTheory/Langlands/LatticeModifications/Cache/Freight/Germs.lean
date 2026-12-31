module

public import Mathlib.Order.Filter.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Iso

/-! Bookkeeping for arrows up to almost-everywhere equality on a family. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open CategoryTheory Filter

universe u v
variable {T : Type} {l : Filter T}

/-- Category of sequences with arrows modulo equality near a filter. -/
structure Germs (l : Filter T) (C : Type u) where
  obj : T → C

namespace Germs
variable {C : Type u} [Category.{v} C]
variable {x y z w : Germs l C}

abbrev Family (x y : Germs l C) := ∀ t, x.obj t ⟶ y.obj t

def rel (x y : Germs l C) : Setoid (Family x y) where
  r f g := ∀ᶠ t in l, f t = g t
  iseqv := {
    refl _ := .of_forall fun _ => rfl
    symm h := h.mono fun _ => Eq.symm
    trans h k := (h.and k).mono fun _ g => g.1.trans g.2
  }

instance : Quiver (Germs l C) where
  Hom x y := Quotient (rel x y)

/-- Arrow represented by a family. -/
def of (f : Family x y) : x ⟶ y := Quotient.mk _ f

theorem eq (f g : Family x y) : of f = of g ↔ ∀ᶠ t in l, f t = g t :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem surj (f : x ⟶ y) : ∃ g, of g = f := Quotient.exists_rep _

instance : CategoryStruct (Germs l C) where
  id _ := of fun _ => 𝟙 _
  comp := Quotient.lift₂ (fun f g => of fun t => f t ≫ g t) <| by
    intro f g f' g' h k
    rw [eq]
    change ∀ᶠ t in l, f t = f' t at h
    exact (h.and k).mono fun _ e => congrArg₂ _ e.1 e.2

theorem id : 𝟙 x = of (fun _ => 𝟙 _) := rfl

theorem comp (f : Family x y) (g : Family y z) :
    of f ≫ of g = of (fun t => f t ≫ g t) := rfl

instance : Category (Germs l C) where
  id_comp f := by obtain ⟨g,rfl⟩ := surj f; simp [id, comp]
  comp_id f := by obtain ⟨g,rfl⟩ := surj f; simp [id, comp]
  assoc f g h := by
    obtain ⟨f,rfl⟩ := surj f; obtain ⟨g,rfl⟩ := surj g; obtain ⟨h,rfl⟩ := surj h
    simp [comp]

def rep (f : x ⟶ y) : Family x y := (surj f).choose

theorem of_rep (f : x ⟶ y) : of (rep f) = f := (surj f).choose_spec

theorem rep_of (f : Family x y) : ∀ᶠ t in l, rep (of f) t = f t :=
  (eq ..).mp (of_rep _)

theorem ext (f g : x ⟶ y) : f = g ↔ ∀ᶠ t in l, rep f t = rep g t := by
  rw [← eq, of_rep, of_rep]

theorem rep_id : ∀ᶠ t in l, rep (𝟙 x) t = 𝟙 _ := rep_of _

theorem rep_comp (f : x ⟶ y) (g : y ⟶ z) :
    ∀ᶠ t in l, rep (f ≫ g) t = rep f t ≫ rep g t := by
  rw [← eq, of_rep, ← comp, of_rep, of_rep]

