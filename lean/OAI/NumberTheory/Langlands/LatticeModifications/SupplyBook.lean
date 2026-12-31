module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Finset.Basic
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import OAI.NumberTheory.Langlands.AcBasic

@[expose] public section
noncomputable section

/-!
# Equality of arrows with endpoints

Used e.g. when testing literal agreement of books on a subset.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {C : Ac}

/-- Equality of arrows, including their endpoint objects. -/
inductive ArrowEq {X Y : C} (f : Mor X Y) : {X' Y' : C} → Mor X' Y' → Prop
  | rfl : ArrowEq f f

namespace ArrowEq

variable {X Y X' Y' Z W Z' W' : C} {f : Mor X Y} {f' : Mor X' Y'}

theorem refl (f : Mor X Y) : ArrowEq f f := .rfl

theorem ofEq {g : Mor X Y} : f = g → ArrowEq f g := by rintro rfl; exact .rfl

theorem eq {g : Mor X Y} (h : ArrowEq f g) : f = g := by cases h; rfl

theorem src (h : ArrowEq f f') : X = X' := by cases h; rfl

theorem tgt (h : ArrowEq f f') : Y = Y' := by cases h; rfl

theorem symm (h : ArrowEq f f') : ArrowEq f' f := by cases h; exact .rfl

theorem trans {g : Mor Z W} (h : ArrowEq f f') (h' : ArrowEq f' g) :
    ArrowEq f g := by
  cases h; exact h'

theorem seq {g : Mor Y Z} {g' : Mor Y' Z'} (h : ArrowEq f f') (k : ArrowEq g g') :
    ArrowEq (f ≫ₐ g) (f' ≫ₐ g') := by
  cases h; cases k; exact .rfl

theorem tensor [SemTensor C] {g : Mor Z W} {g' : Mor Z' W'}
    (h : ArrowEq f f') (k : ArrowEq g g') : ArrowEq (f ⊗ₐ g) (f' ⊗ₐ g') := by
  cases h; cases k; exact .rfl

theorem wl [SemTensor C] (h : ArrowEq f f') (k : Z = Z') :
    ArrowEq (Z ◁ₐ f) (Z' ◁ₐ f') := by cases h; cases k; exact .rfl

theorem wr [SemTensor C] (h : ArrowEq f f') (k : Z = Z') :
    ArrowEq (f ▷ₐ Z) (f' ▷ₐ Z') := by cases h; cases k; exact .rfl

theorem map (h : ArrowEq f f') {D : Ac} (F : AF C D) :
    ArrowEq (F.map f) (F.map f') := by cases h; exact .rfl

end ArrowEq

/-- Transport an arrow by endpoint equalities. -/
def castArrow {X Y X' Y' : C} (h : X = X') (k : Y = Y') (f : Mor X Y) : Mor X' Y' :=
  k ▸ h ▸ f

theorem castArrow_arrowEq {X Y X' Y' : C} (h : X = X') (k : Y = Y') (f : Mor X Y) :
    ArrowEq (castArrow h k f) f := by
  cases h; cases k; exact .rfl

end OAI.NumberTheory.Langlands.LatticeModifications

/-!
# Books of section spaces

A non-dependent representation of words, multiplication, and agreement.
We keep multiplication everywhere as *data*, only imposing axioms for
valid words (disjoint inventories).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

/-- Data of a section system with sections living in the passive
tensor category N. -/
structure Book (N : Ac.{0}) (α : Type) [Tensor N] where
  v : Finset α → N
  unit : Mor (tUnit N) (v ∅)
  /-- Multiplication when A, B disjoint and C their union;
  unused otherwise. -/
  mul (A B C : Finset α) : Mor (v A ⊗ₒ v B) (v C)

variable {α : Type} [DecidableEq α]

/-- Word concatenation. -/
structure CatWords (A B C : Finset α) : Prop where
  disj : Disjoint A B
  eq : A ∪ B = C

namespace Book

variable {N : Ac.{0}} [Tensor N]

/-- Valid on all words from the given finite dictionary. -/
structure Valid (b : Book N α) (F : Finset α) : Prop where
  unit_iso : b.unit.IsIso
  assoc {A B C D E H} : CatWords A B D → CatWords D C H →
    CatWords B C E → CatWords A E H → H ⊆ F →
    b.mul A B D ▷ₐ b.v C ≫ₐ b.mul D C H =
      (tAssoc _ _ _).hom ≫ₐ b.v A ◁ₐ b.mul B C E ≫ₐ b.mul A E H
  braid {A B C} : CatWords A B C → C ⊆ F →
    b.mul A B C = (tBraid _ _).hom ≫ₐ b.mul B A C
  lunit {A} : A ⊆ F → b.unit ▷ₐ b.v A ≫ₐ b.mul ∅ A A = (tLUnit _).hom
  runit {A} : A ⊆ F → b.v A ◁ₐ b.unit ≫ₐ b.mul A ∅ A = (tRUnit _).hom

/-- Literal agreement on a dictionary. -/
structure Agrees (F : Finset α) (b b' : Book N α) : Prop where
  obj {A} : A ⊆ F → b.v A = b'.v A
  unit : ArrowEq b.unit b'.unit
  mul {A B C} : CatWords A B C → C ⊆ F → ArrowEq (b.mul A B C) (b'.mul A B C)

end Book

end OAI.NumberTheory.Langlands.LatticeModifications

/-! # Degrees for words -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {α : Type} [DecidableEq α] {A B C D : Finset α}

/-- Embed words as degrees. -/
def deg (A : Finset α) (a : α) : ℤ := if a ∈ A then 1 else 0

@[simp] theorem deg_empty : deg (∅ : Finset α) = 0 := by ext; simp [deg]

theorem deg_injective : Function.Injective (deg (α := α)) := by
  intro A B h; ext a
  have := congrFun h a
  by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;> simp_all [deg]

@[simp] theorem deg_eq_iff : deg A = deg B ↔ A = B := deg_injective.eq_iff

theorem deg_union (h : Disjoint A B) : deg (A ∪ B) = deg A + deg B := by
  ext a
  by_cases ha : a ∈ A
  · have hb : a ∉ B := (Finset.disjoint_left.mp h ha)
    simp [deg, ha, hb]
  · simp [deg, ha]

theorem CatWords.add (h : CatWords A B C) : deg A + deg B = deg C := by
  rw [←h.eq, deg_union h.disj]

theorem deg_three (h : deg A + deg B + deg C = deg D) :
    CatWords A B (A ∪ B) ∧ CatWords (A ∪ B) C D := by
  have hab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have := congrFun h a
    simp only [Pi.add_apply, deg, ite_eq_left ha, ite_eq_left hb] at this
    split at this <;> split at this <;> contradiction
  rw [←deg_union hab] at h
  have hc : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have := congrFun h a
    simp only [Pi.add_apply, deg, ite_eq_left ha, ite_eq_left hb] at this
    split at this <;> contradiction
  rw [←deg_union hc] at h
  exact ⟨⟨hab,rfl⟩,⟨hc,deg_injective h⟩⟩

theorem deg_cat (h : deg A + deg B = deg C) : CatWords A B C := by
  simpa only [show ∅ ∪ A = A from bot_sup_eq A] using
    (deg_three (A := ∅) (B := A) (C := B) (D := C) (by simpa using h)).2

theorem CatWords.left (h : CatWords A B C) : A ⊆ C := by
  rw [←h.eq]
  exact Finset.subset_union_left

theorem CatWords.right (h : CatWords A B C) : B ⊆ C := by
  rw [←h.eq]
  exact Finset.subset_union_right

theorem CatWords.symm (h : CatWords A B C) : CatWords B A C :=
  ⟨h.disj.symm,(Finset.union_comm _ _).trans h.eq⟩

theorem deg_sd (h : A ⊆ B) : deg (B \ A) = deg B - deg A := by
  have z : CatWords (B \ A) A B := ⟨Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h⟩
  exact eq_sub_of_add_eq z.add

/-- Degree a word on the given dictionary. -/
def IsDeg (F : Finset α) (x : α → ℤ) : Prop :=
  ∃ A ⊆ F, deg A = x

end OAI.NumberTheory.Langlands.LatticeModifications
