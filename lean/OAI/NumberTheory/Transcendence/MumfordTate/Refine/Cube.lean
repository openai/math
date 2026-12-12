module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Image

/-! # Cubes of intersections

Shape of a diagram consisting of a space and all intersections among
a finite family. We will often use it for (possibly repeated)
fiber products instead of literal intersections.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Opposite

namespace OAI.NumberTheory.Transcendence

/-- Cubical diagram shape with final vertex ∅. -/
abbrev Cube (ι : Type) := (Finset ι)ᵒᵖ

namespace Cube
variable {ι : Type}

abbrev empty : Cube ι := op ∅
abbrev one (i : ι) : Cube ι := op {i}

def face {a b : Cube ι} (h : b.unop ⊆ a.unop) : a ⟶ b := (homOfLE h).op

theorem subset {a b : Cube ι} (f : a ⟶ b) : b.unop ⊆ a.unop := leOfHom f.unop

@[simp] theorem face_comp {a b c : Cube ι} (h : b.unop ⊆ a.unop) (h' : c.unop ⊆ b.unop) :
    face (a := a) (b := b) h ≫ face (b := c) h' = face (h'.trans h) :=
  Subsingleton.elim _ _

@[simp] theorem face_id (a : Cube ι) : face (a := a) (b := a) le_rfl = 𝟙 a :=
  Subsingleton.elim _ _

abbrev stop (a : Cube ι) : a ⟶ empty := face (Finset.empty_subset _)
abbrev tooth {a : Cube ι} {i : ι} (h : i ∈ a.unop) : a ⟶ one i :=
  face (Finset.singleton_subset_iff.mpr h)

variable {C D : Type*} [Category* C] [Category* D]

/-- A cube presenting intersections by fiber products. Last two
hypotheses say a is the union, d the intersection (remaining
inclusions already follow from the arrows). -/
def IsCartesian (X : Cube ι ⥤ C) : Prop :=
  ∀ {a b c d} (ab : a ⟶ b) (ac : a ⟶ c) (bd : b ⟶ d) (cd : c ⟶ d),
    (∀ i ∈ a.unop, i ∈ b.unop ∨ i ∈ c.unop) →
    (∀ i ∈ b.unop, i ∈ c.unop → i ∈ d.unop) →
    IsPullback (X.map ab) (X.map ac) (X.map bd) (X.map cd)

theorem IsCartesian.comp {X : Cube ι ⥤ C} (h : IsCartesian X)
    (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F] : IsCartesian (X ⋙ F) :=
  fun ab ac bd cd ha hd ↦ (h ab ac bd cd ha hd).map F

theorem IsCartesian.ofIso {X Y : Cube ι ⥤ C} (h : IsCartesian X) (e : X ≅ Y) :
    IsCartesian Y := by
  intro a b c d ab ac bd cd ha hd
  apply (h ab ac bd cd ha hd).of_iso (e.app a) (e.app b) (e.app c) (e.app d)
    <;> apply e.hom.naturality

/-- The punctured cube (origin ∅ removed). -/
abbrev Punct (ι : Type) :=
  {a : Cube ι // a.unop.Nonempty}

/-! ## Cutting perpendicular to an axis -/

/-- Axis set after deleting i. -/
abbrev Rest (i : ι) := {j // j ≠ i}

def lower (i : ι) : Cube (Rest i) ⥤ Cube ι where
  obj a := op <| a.unop.map <| Function.Embedding.subtype _
  map h := face (Finset.map_subset_map.mpr (subset h))

@[simp] theorem lower_empty (i : ι) : (lower i).obj empty = empty := rfl

@[simp] theorem lower_one {i : ι} (j : Rest i) : (lower i).obj (one j) = one j.1 := rfl

@[simp] theorem lower_card {i : ι} (a : Cube (Rest i)) :
    ((lower i).obj a).unop.card = a.unop.card := Finset.card_map _

@[simp] theorem lower_missing {i : ι} (a : Cube (Rest i)) : i ∉ ((lower i).obj a).unop := by
  intro h
  obtain ⟨j, _, e⟩ := Finset.mem_map.mp h
  exact j.2 e

@[simp] theorem lower_mem {i : ι} (j : Rest i) (a : Cube (Rest i)) :
    j.1 ∈ ((lower i).obj a).unop ↔ j ∈ a.unop :=
  Finset.mem_map' (Function.Embedding.subtype _)

def upper (i : ι) : Cube (Rest i) ⥤ Cube ι where
  obj a := op <| Finset.cons i _ (lower_missing a)
  map h := face (by
    exact (Finset.cons_subset_cons (hs := lower_missing _) (ht := lower_missing _)).mpr
      (subset ((lower _).map h)))

@[simp] theorem upper_empty (i : ι) : (upper i).obj empty = one i := rfl

@[simp] theorem upper_card {i : ι} (a : Cube (Rest i)) :
    ((upper i).obj a).unop.card = a.unop.card + 1 :=
  (Finset.card_cons (lower_missing a)).trans (by rw [lower_card])

@[simp] theorem upper_here {i : ι} (a : Cube (Rest i)) :
    i ∈ ((upper i).obj a).unop :=
  (Finset.mem_cons (h := lower_missing a)).mpr (.inl rfl)

@[simp] theorem upper_mem {i : ι} (j : Rest i) (a : Cube (Rest i)) :
    j.1 ∈ ((upper i).obj a).unop ↔ j ∈ a.unop :=
  (Finset.mem_cons (h := lower_missing a)).trans
    ((or_iff_right j.2).trans (lower_mem j a))

def hinge (i : ι) : upper i ⟶ lower i where
  app a := face (fun _ h ↦ (Finset.mem_cons (h := lower_missing a)).mpr (.inr h))

theorem cases_axis (i : ι) {motive : ι → Prop} (r : motive i) (s : ∀ j : Rest i, motive j.val) :
    ∀ j, motive j := fun j ↦ by
  by_cases h : j = i
  · subst j
    exact r
  · exact s ⟨j,h⟩

theorem IsCartesian.lower_comp {X : Cube ι ⥤ C} (h : IsCartesian X) (i : ι) :
    IsCartesian (lower i ⋙ X) := by
  intro a b c d ab ac bd cd ha hd
  apply h
  · refine cases_axis i (by simp) ?_
    intro j
    simpa only [lower_mem] using ha j
  · refine cases_axis i (by simp) ?_
    intro j
    simpa only [lower_mem] using hd j

theorem IsCartesian.upper_comp {X : Cube ι ⥤ C} (h : IsCartesian X) (i : ι) :
    IsCartesian (upper i ⋙ X) := by
  intro a b c d ab ac bd cd ha hd
  apply h
  · refine cases_axis i (by simp) ?_
    intro j
    simpa only [upper_mem] using ha j
  · refine cases_axis i (by simp) ?_
    intro j
    simpa only [upper_mem] using hd j

theorem IsCartesian.hinge_sq {X : Cube ι ⥤ C} (h : IsCartesian X) (i : ι)
    {a b : Cube (Rest i)} (f : a ⟶ b) :
    IsPullback
      (X.map ((hinge i).app a)) (X.map ((upper i).map f))
      (X.map ((lower i).map f)) (X.map ((hinge i).app b)) := by
  apply h
  · refine cases_axis i (by simp) ?_
    simpa only [upper_mem, lower_mem] using
      (show ∀ j ∈ a.unop, j ∈ a.unop ∨ j ∈ b.unop from fun _ ↦ Or.inl)
  · refine cases_axis i (by simp) ?_
    simp only [lower_mem, upper_mem]
    exact fun _ _ ↦ id

theorem lower_injective (i : ι) : Function.Injective (lower i).obj := by
  intro a b h
  apply unop_injective
  ext j
  rw [← lower_mem j, h, lower_mem]

theorem upper_injective (i : ι) : Function.Injective (upper i).obj := by
  intro a b h
  apply unop_injective
  ext j
  rw [← upper_mem j, h, upper_mem]

/-- Vertex bijection for split cube.
Upper goes first since it becomes the source in cone conventions. -/
theorem split_bijective (i : ι) :
    Function.Bijective (Sum.elim (upper i).obj (lower i).obj) := by
  classical
  refine ⟨Sum.elim_injective.mpr ⟨upper_injective i, lower_injective i, ?_⟩, ?_⟩
  · intro a b h
    exact lower_missing b (h ▸ upper_here a)
  · intro a
    let b : Cube (Rest i) := op (a.unop.subtype _)
    by_cases ha : i ∈ a.unop
    · refine ⟨Sum.inl b, ?_⟩
      change (upper i).obj b = a
      apply unop_injective
      refine Finset.ext (cases_axis i (by simp [ha]) ?_)
      simp only [upper_mem]
      exact fun _ ↦ Finset.mem_subtype
    · refine ⟨Sum.inr b, ?_⟩
      change (lower i).obj b = a
      apply unop_injective
      refine Finset.ext (cases_axis i (by simp [ha]) ?_)
      simp only [lower_mem]
      exact fun _ ↦ Finset.mem_subtype

theorem rest_card (i : ι) [Fintype ι] [Fintype (Rest i)] :
    Fintype.card (Rest i) + 1 = Fintype.card ι := by
  classical
  have h := Fintype.card_subtype_compl (· = i)
  have := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [h]
  simp; omega

end Cube
end OAI.NumberTheory.Transcendence
