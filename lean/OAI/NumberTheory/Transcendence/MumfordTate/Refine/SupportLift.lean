module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Support
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Full

/-! # Lifting a cell to its support

`A.suppCell` is the same complex as `A`, over its support (a finite
inverse category). Also `A.exists_lift`: to lift a cell through
a faithful functor it is enough to lift individual vertices, with
prescribed extensions of maps out of them.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence.Cell
open ZArrow
variable {C D : Type*} [Category* C] [Category* D]
variable (A : Cell C)

attribute [local implicit_reducible] suppIncl

@[simp] lemma suppIncl_obj (i : A.Supp) : A.suppIncl.obj i = A.X i.idx := rfl

@[implicit_reducible] def suppCell : Cell A.Supp :=
  A.lift A.suppIncl Supp.mk (fun _ ↦ Iso.refl _) (by
    intro i j
    simp only [replace_d, Iso.refl_hom, Iso.refl_inv, suppIncl_obj, comp_id, id_comp]
    exact (FreeAbelianGroup.mem_range_map A.suppIncl.map _).mpr (supp_edge (A := A) (.mk i) (.mk j)))

@[simp] lemma suppCell_ι : A.suppCell.ι = A.ι := rfl
@[simp] lemma suppCell_deg : A.suppCell.deg = A.deg := rfl
@[simp] lemma suppCell_X : A.suppCell.X = Supp.mk (A := A) := rfl

@[simp] lemma suppCell_d (i j) : mapZ A.suppIncl (A.suppCell.d i j) = A.d i j := by
  simp [suppCell]

lemma suppCell_map : A.suppCell.map A.suppIncl = A := by
  change { A with d := _, d_deg := _, dd := _ } = A
  congr 1
  funext i j; exact suppCell_d A i j

def suppIso : A.suppCell.map A.suppIncl ≅ A :=
  sameIso _ (fun _ ↦ rfl) (suppCell_d A)

@[simp] lemma suppIso_hom_f : A.suppIso.hom.f = delta A.X := rfl
@[simp] lemma suppIso_inv_f : A.suppIso.inv.f = delta A.X := rfl

lemma suppIso_hom_spot (i : A.ι) : A.suppIso.hom.Spot i i (of (𝟙 (A.X i))) :=
  ⟨⟨by simp, fun _ h ↦ by simp [Ne.symm h]⟩, fun _ h ↦ by simp [h]⟩

lemma suppIso_inv_spot (i : A.ι) : A.suppIso.inv.Spot i i (of (𝟙 (A.X i))) :=
  ⟨⟨by simp, fun _ h ↦ by simp [Ne.symm h]⟩, fun _ h ↦ by simp [h]⟩

variable (F : D ⥤ C) [F.Faithful] (P : D → Prop)

lemma exists_lift_support (h : ∀ i, Refine.CanExtend F P (A.X i)) :
    ∃ X : A.Supp ⥤ D, Nonempty (X ⋙ F ≅ A.suppIncl) ∧ ∀ i, P (X.obj i) :=
  Refine.lift_inverse F P A.suppIncl Supp.deg
    (fun _ _ ↦ Supp.deg_lt) (fun _ ↦ inferInstance) (fun i ↦ h i.idx)

lemma exists_lift (h : ∀ i, Refine.CanExtend F P (A.X i)) :
    ∃ B : Cell D, Nonempty (B.map F ≅ A) ∧ ∀ i, P (B.X i) := by
  obtain ⟨X, ⟨e⟩, hx⟩ := A.exists_lift_support F P h
  exact ⟨A.suppCell.map X,
    ⟨(A.suppCell.mapCompIso X F).symm ≪≫ A.suppCell.mapNatIso e ≪≫ A.suppIso⟩,
    fun i ↦ hx (Supp.mk (A := A) i)⟩

/-- Induction on cells by presentations over finite indexing categories.
`induction A using Cell.finiteInduction` reduces arbitrary A to a
presentation `S.map X`. -/
@[elab_as_elim] lemma finiteInduction {motive : Cell C → Prop}
    (presentation : ∀ {J : Type} [SmallCategory J] [FinCategory J]
      (S : Cell J) (X : J ⥤ C), motive (S.map X)) :
    motive A :=
  (A.suppCell_map) ▸ presentation A.suppCell A.suppIncl

end OAI.NumberTheory.Transcendence.Cell
