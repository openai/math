module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.ATBasic

/-! If a strong symmetric semimonoidal functor carries the unit
to an object isomorphic to the unit, the unit comparison exists
uniquely. We construct it via the triangle law on the image.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D : Ac} [Tensor C] [Tensor D]

private theorem unitFull {U : D} (e : IsoA (tUnit D) U) :
    (tLeft U).Full ∧ (tLeft U).Faithful := by
  let i : AI (tLeft U) (AF.id D) := {
    app X := ((tRight X).iso e.symm).trans (tLUnit X)
    natural f := by
      change U ◁ₐ f ≫ₐ e.inv ▷ₐ _ ≫ₐ (tLUnit _).hom =
        (e.inv ▷ₐ _ ≫ₐ (tLUnit _).hom) ≫ₐ f
      rw [Mor.seq_assoc, ← tLUnit_nat, raₐ% wl_seq_wr, raₐ% wr_seq_wl] }
  exact ⟨(AF.Full.id D).of_iso i.symm,(AF.Faithful.id D).of_iso i.symm⟩

namespace STFun

open CategoryTheory.Langlands

variable (F : STFun C D)

/-- Non-normalized left action by F(unit). -/
def leftAction (X : C) : IsoA (F (tUnit C) ⊗ₒ F X) (F X) :=
  (F.mul _ _).trans (F.iso (tLUnit X))

/-- Non-normalized right action by F(unit). -/
def rightAction (X : C) : IsoA (F X ⊗ₒ F (tUnit C)) (F X) :=
  (F.mul _ _).trans (F.iso (tRUnit X))

theorem action_triangle (X Y : C) :
    (tAssoc (F X) (F (tUnit C)) (F Y)).hom ≫ₐ F X ◁ₐ (F.leftAction Y).hom =
      (F.rightAction X).hom ▷ₐ F Y := by
  apply (F.mul X Y).hom_isIso.cancel_right.mp
  change (_ ≫ₐ _ ◁ₐ ((F.mul _ _).hom ≫ₐ F.map (tLUnit Y).hom)) ≫ₐ _ =
    ((F.mul _ _).hom ≫ₐ F.map (tRUnit X).hom) ▷ₐ _ ≫ₐ _
  rw [wl_seq, Mor.seq_assoc, Mor.seq_assoc, F.mul_nat_left, ← raₐ% F.assoc]
  rw [← F.map_seq, tTriangle, wr_seq, Mor.seq_assoc,F.mul_nat_right]

theorem rightAction_eq (X : C) :
    (F.rightAction X).hom =
      (tBraid (F X) (F (tUnit C))).hom ≫ₐ (F.leftAction X).hom := by
  change _ ≫ₐ F.map (tRUnit X).hom = _ ≫ₐ _ ≫ₐ F.map (tLUnit X).hom
  rw [← tBraid_tLUnit,F.map_seq,raₐ% F.braid]

variable (u : IsoA (tUnit D) (F (tUnit C)))

theorem exists_unit (h : Nonempty (IsoA (tUnit D) (F (tUnit C)))) :
    ∃ u : IsoA (tUnit D) (F (tUnit C)),
      F (tUnit C) ◁ₐ u.hom ≫ₐ (F.rightAction (tUnit C)).hom = (tRUnit _).hom := by
  obtain ⟨e⟩ := h
  let v := (tRUnit _).trans (F.rightAction (tUnit C)).symm
  obtain ⟨a,b⟩ := unitFull e
  let u := a.preimageIso b v
  refine ⟨u,?_⟩
  have k : F (tUnit C) ◁ₐ u.hom = v.hom :=
    congrArg IsoA.hom (a.iso_preimageIso b v)
  rw [k]; simp [v]

variable (hu : F (tUnit C) ◁ₐ u.hom ≫ₐ (F.rightAction (tUnit C)).hom = (tRUnit _).hom)
include hu

theorem unit_left (X : C) :
    u.hom ▷ₐ F X ≫ₐ (F.leftAction X).hom = (tLUnit _).hom := by
  apply (unitFull u).2
  change _ ◁ₐ _ = _ ◁ₐ _
  apply (tAssoc (F (tUnit C)) (tUnit D) (F X)).hom_isIso.cancel_left.mp
  rw [tTriangle,wl_seq, ← raₐ% tAssoc_nat₂,F.action_triangle, ← wr_seq,hu]

theorem unit_right (X : C) :
    F X ◁ₐ u.hom ≫ₐ (F.rightAction X).hom = (tRUnit _).hom := by
  rw [rightAction_eq, raₐ% tBraid_nat,F.unit_left u hu,tBraid_tLUnit]

omit hu

/-- Equip F with unit comparison. -/
@[instance_reducible] def upgrade (h : Nonempty (IsoA (tUnit D) (F (tUnit C)))) : TFun C D where
  toSTFun := F
  unit := (F.exists_unit h).choose
  lunit := F.unit_left _ (F.exists_unit h).choose_spec
  runit := F.unit_right _ (F.exists_unit h).choose_spec

include hu in
theorem upgrade_unit_eq :
    (F.upgrade ⟨u⟩).unit = u := by
  apply IsoA.ext
  apply (unitFull u).2
  apply (F.rightAction (tUnit C)).hom_isIso.cancel_right.mp
  exact ((F.upgrade ⟨u⟩).runit (tUnit C)).trans hu.symm

end STFun

end OAI.NumberTheory.Langlands
