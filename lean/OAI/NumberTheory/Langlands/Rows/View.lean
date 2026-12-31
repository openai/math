module

public import OAI.NumberTheory.Langlands.LMSRegular

/-!
# Looking at a single grade

A view is an additive category mapping to the underlying category,
such that every nonzero object maps to a row (up to isomorphism)
of a single fixed grade. Thus "frames" identifying a given object
with a row are unique up to row iso. For the ungraded case we have
a tautological view.

This does not require compatibility of the view with tensor structure.
Used to apply the LMS stability calculus to predicates in additive
categories (`LMS.SceneBridge`).
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Rows

open scoped Ac

structure View (C : Ac) [Tensor C] [Rows C] (D : Ac) where
  F : AF D C
  grade : Grade C
  cover {X : D} (hx : ¬ IsZeroA X) :
    ∃ A : Row C, A.grade = grade ∧ Nonempty (IsoA A.obj (F X))

namespace View

variable {C : Ac} [Tensor C] [Rows C] {D : Ac}
  {A B E : Row C} {X Y Z : D}

structure Frame (v : View C D) (X : D) (A : Row C) where
  iso : IsoA A.obj (v.F X)
  grade : A.grade = v.grade

theorem exists_frame (v : View C D) (hx : ¬ IsZeroA X) :
    ∃ A, Nonempty (v.Frame X A) := by
  obtain ⟨A, ha, ⟨e⟩⟩ := v.cover hx
  exact ⟨_, ⟨⟨e, ha⟩⟩⟩

namespace Frame

variable {v : View C D}

theorem not_isZero (i : v.Frame X A) : ¬ IsZeroA X :=
  fun hx => A.not_isZero ((v.F.map_isZero hx).of_iso i.iso)

theorem same (i : v.Frame X A) (j : v.Frame Y B) : A.Same B :=
  i.grade.trans j.grade.symm

def map (i : v.Frame X A) (j : v.Frame Y B) (f : Mor X Y) : Mor A.obj B.obj :=
  i.iso.hom ≫ₐ v.F.map f ≫ₐ j.iso.inv

theorem map_seq (i : v.Frame X A) (j : v.Frame Y B) (k : v.Frame Z E)
    (f : Mor X Y) (g : Mor Y Z) :
    i.map k (f ≫ₐ g) = i.map j f ≫ₐ j.map k g := by simp [map]

@[simp] theorem map_aid (i : v.Frame X A) : i.map i (aid X) = aid _ := by simp [map]

@[simp] theorem map_zero (i : v.Frame X A) (j : v.Frame Y B) : i.map j 0 = 0 := by simp [map]

theorem map_add (i : v.Frame X A) (j : v.Frame Y B) (f g : Mor X Y) :
    i.map j (f + g) = i.map j f + i.map j g := by simp [map, Mor.add_seq, Mor.seq_add]

theorem map_neg (i : v.Frame X A) (j : v.Frame Y B) (f : Mor X Y) :
    i.map j (-f) = -i.map j f := by simp [map]

def mapIso (i : v.Frame X A) (j : v.Frame Y B) (e : IsoA X Y) : A.Iso B :=
  ⟨i.iso.trans ((v.F.iso e).trans j.iso.symm), i.same j⟩

theorem mapIso_hom (i : v.Frame X A) (j : v.Frame Y B) (e : IsoA X Y) :
    (i.mapIso j e).hom = i.map j e.hom := rfl

theorem dim_eq (i : v.Frame X A) (j : v.Frame X B) : A.dim = B.dim :=
  (i.mapIso j (.refl X)).dim_eq

def transport (i : v.Frame X A) (e : IsoA X Y) : v.Frame Y A :=
  ⟨i.iso.trans (v.F.iso e), i.grade⟩

def sum (i : v.Frame X A) (j : v.Frame Y B) : v.Frame (bip X Y) (i.same j).sum :=
  ⟨(bip.iso i.iso j.iso).trans (v.F.bipIso ..).symm, i.grade⟩

end Frame

section regular
variable [Regular C]

/-- Tautological view for ungraded systems. -/
@[instance_reducible]
def regular (C : Ac) [Tensor C] [Rows C] [Regular C] : View C C where
  F := .id C
  grade := 1
  cover h := ⟨.of h, rfl, ⟨.refl _⟩⟩

def self (A : Row C) : (regular C).Frame A.obj A :=
  ⟨.refl _, Subsingleton.elim ..⟩

theorem self_map (A B : Row C) (f : Mor A.obj B.obj) :
    (self A).map (self B) f = f := by
  change aid _ ≫ₐ f ≫ₐ aid _ = _
  simp

end regular

end View
end OAI.NumberTheory.Langlands.Rows
