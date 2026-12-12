module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Sign
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Ops

import Mathlib.Algebra.Module.BigOperators

/-! # Cells of cubes

* `baseCell` for relative cohomology modulo the subspaces.
* `punctBase` for cohomology of the union.
* `augBase` with cone isomorphic to `baseCell`.

Here these are the universal cells on the indexing category itself;
mapping them out gives the cells for particular cubes.
-/

@[expose] public section
noncomputable section
open CategoryTheory Opposite
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence.Cube
open ZArrow

variable {ι : Type} [LinearOrder ι]

/-- Differential: signed face maps. -/
def d (a b : Cube ι) : a ⟶ℤ b :=
  if h : b.unop ⊆ a.unop then δ a b • of (face h) else 0

lemma d_eq (a b : Cube ι) (f : a ⟶ b) : d a b = δ a b • of f :=
  dite_eq_left (subset f)

lemma d_zero {a b : Cube ι} (h : δ a b = 0) : d a b = 0 := by simp [d, h]

lemma d_deg (a b : Cube ι) (h : a.unop.card ≠ b.unop.card + 1) : d a b = 0 :=
  d_zero (of_not_not (h <| card_of_δ ·))

@[simp] lemma d_empty (a : Cube ι) : d empty a = 0 := d_zero (δ_empty _)

lemma d_d (a b c : Cube ι) :
    comp (d a b) (d b c) = (δ a b * δ b c) •
      (if h : c.unop ⊆ a.unop then of (face h) else (0 : a ⟶ℤ c)) := by
  by_cases h : δ a b = 0
  · simp [d_zero h, h]
  by_cases h' : δ b c = 0
  · simp [d_zero h', h']
  rw [d_eq _ _ (face (subset_of_δ h)), d_eq _ _ (face (subset_of_δ h')),
      dite_eq_left ((subset_of_δ h').trans (subset_of_δ h))]
  rw [zsmul_comp, comp_zsmul, of_comp_of, face_comp, mul_smul]

variable [Fintype ι]

lemma dd (a c : Cube ι) : ∑ b, comp (d a b) (d b c) = 0 := by
  simp only [d_d, ← Finset.sum_smul, δδ, zero_smul]

variable (ι) in
@[implicit_reducible]
def baseCell : Cell (Cube ι) where
  ι := Cube ι
  deg a := a.unop.card
  X := fun a ↦ a
  d := d
  d_deg a b h := d_deg a b (by omega)
  dd := dd

@[simp] lemma baseCell_ι : (baseCell ι).ι = Cube ι := rfl
@[simp] lemma baseCell_deg (a : Cube ι) : (baseCell ι).deg a = a.unop.card := rfl
@[simp] lemma baseCell_X (a : Cube ι) : (baseCell ι).X a = a := rfl
@[simp] lemma baseCell_d : (baseCell ι).d = d := rfl

omit [LinearOrder ι] [Fintype ι] in
def punctEquiv : Punct ι ⊕ Unit ≃ Cube ι :=
  Equiv.ofBijective (Sum.elim Subtype.val (fun _ ↦ empty)) (by
    constructor
    · refine Sum.elim_injective.mpr ⟨Subtype.val_injective, fun _ _ _ ↦ rfl, ?_⟩
      rintro ⟨a,h⟩ ⟨⟩ e
      exact h.ne_empty (congrArg unop e)
    · intro a
      by_cases h : a.unop.Nonempty
      · exact ⟨Sum.inl ⟨a,h⟩,rfl⟩
      · exact ⟨Sum.inr (), congrArg op (Finset.not_nonempty_iff_eq_empty.mp h).symm⟩)

omit [LinearOrder ι] [Fintype ι] in
@[simp] lemma punctEquiv_inl (a : Punct ι) : punctEquiv (.inl a) = a.val := rfl

omit [LinearOrder ι] [Fintype ι] in
@[simp] lemma punctEquiv_inr (u : Unit) : punctEquiv (.inr u) = (empty : Cube ι) := rfl

omit [LinearOrder ι] in
lemma sum_punct {M : Type*} [AddCommMonoid M] (f : Cube ι → M) :
    ∑ a, f a = ∑ a : Punct ι, f a.val + f empty := by
  rw [← punctEquiv.sum_comp, Fintype.sum_sum_type]; simp

lemma dd_punct (a c : Cube ι) :
    ∑ b : Punct ι, comp (d a b.val) (d b.val c) = 0 := by
  have h := dd a c
  rw [sum_punct] at h
  simpa using h

variable (ι) in
/-- Punctured-cube cell, with negative of usual differential. -/
@[implicit_reducible]
def punctBase : Cell (Cube ι) where
  ι := Punct ι
  deg a := (a.val.unop.card : ℤ) - 1
  X := Subtype.val
  d a b := -d a.val b.val
  d_deg a b h := neg_eq_zero.mpr (d_deg _ _ (by omega))
  dd a c := by simpa using dd_punct a.val c.val

@[simp] lemma punctBase_ι : (punctBase ι).ι = Punct ι := rfl
@[simp] lemma punctBase_deg (a : Punct ι) :
    (punctBase ι).deg a = a.val.unop.card - (1 : ℤ) := rfl
@[simp] lemma punctBase_X (a : Punct ι) : (punctBase ι).X a = a.val := rfl
@[simp] lemma punctBase_d (a b : Punct ι) : (punctBase ι).d a b = -d a.val b.val := rfl

variable (ι) in
def augBase : punctBase ι ⟶ Cell.single empty where
  f a _ := d a.val empty
  f_deg a _ h := d_deg _ _ (by simp at h ⊢; omega)
  comm := by simp [dd_punct]

@[simp] lemma augBase_f (a : Punct ι) (u : Unit) :
    (augBase ι).f a u = d a.val empty := rfl

variable (ι) in
def augBaseIso : Cell.cone (augBase ι) ≅ baseCell ι := by
  refine Cell.diagIso punctEquiv
    (Sum.rec (fun _ ↦ of (𝟙 _)) (fun _ ↦ of (𝟙 _)))
    (Sum.rec (fun _ ↦ of (𝟙 _)) (fun _ ↦ of (𝟙 _))) ?_ ?_ ?_ ?_
  · rintro (a | a) <;> simp
  · rintro (a | a) (b | b) <;> simp
  · rintro (a | a) <;> simp
  · rintro (a | a) <;> simp

end OAI.NumberTheory.Transcendence.Cube
