module

public import OAI.NumberTheory.Langlands.CellCoord

/-!
# Variable rank cells as retracts of rows

Only need complements to constant rank, not splitting as a sum of rows.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac
open LForm bip
universe u

/-- Every FB admits some complement up to a positive constant rank. -/
class FBComplement (C : Ac.{u}) [Abel C] [TauDepth C] [Measured C] [LocalCore C] : Prop where
  completes (X : FB C) : ∃ Y : FB C, FB.Active (bip Y X)

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]

section
variable [LocalCore C] [SemTensor C] [TailTensor C]

instance (priority := low) [Subsingleton (Eval C)] : FBComplement C :=
  ⟨fun X => ⟨TailTensor.unit, FB.active_of_pos (by
    change 0 < len C (bip (win 1 TailTensor.unit) (win 1 X))
    rw [Length.bip, FB.eq_of_evlen TailTensor.evlen_unit]
    exact add_pos_of_pos_of_nonneg one_pos ((len C).nonneg _))⟩⟩

theorem LForm.slot [GenericSeed.{u}] [LengthComplete C] [FBComplement C]
    {P : FG C} (L : LForm P) :
    ∃ (Q : FG C) (M : LForm Q) (A : Row (FB C)), Nonempty ((M.sum L).Coord A) := by
  obtain ⟨Y,h⟩ := FBComplement.completes L.model
  exact ⟨_, _, h.row, ⟨⟨(baseChart Y).sum L.chart⟩⟩⟩
end

variable [GenericSeed.{u}] [LengthComplete C] {P Q : FG C} {L : LForm P} {M : LForm Q}

namespace CForm

theorem eject_snd (x : CForm P) (y : CForm Q) :
    project (short_inl P Q).epic (sum x y) = y :=
  eq_of_forall_ge_iff fun _ => by
    rw [project_le, integral_from_sum, inr_snd, inl_snd, and_iff_right (integral_zero ..),
      integral_aid]

theorem eject_inr (x : CForm P) (y : CForm Q) :
    restrict (short_inr P Q).monic (sum x y) = y :=
  eq_of_forall_le_iff fun _ => by
    rw [le_restrict, integral_to_sum, inr_snd, inr_fst, and_iff_right (integral_zero ..),
      integral_aid]

end CForm

namespace LForm.Cell

open Geometry.Langlands

lemma slot_same : EBT.Same
    (Finish.mk ((L.sum M).project (short_inl P Q).epic)) (Finish.mk M) := by
  rw [project_sum_snd]

def eject (x : Cell (L.sum M)) : Cell M :=
  EBT.Cell.rebase slot_same (project (short_inl P Q).epic x)

lemma val_eject (x : Cell (L.sum M)) :
    (eject x).val = CForm.project (short_inl P Q).epic x.val := rfl

lemma lip_eject : LipschitzWith 1 (eject (L := L) (M := M)) := by
  have h := (EBT.Cell.isometry_rebase (slot_same (L := L) (M := M))).lipschitzWith.comp
    (lip_project (short_inl P Q).epic)
  rw [one_mul] at h
  exact h

@[simp]
lemma eject_sum (x : Cell L) (y : Cell M) : eject (sum x y) = y :=
  EBT.Cell.ext (CForm.eject_snd ..)

lemma iso_slot (x : Cell L) : Isometry (sum (M := M) x) :=
  Isometry.of_dist_eq (fun y z => le_antisymm (by simpa using dist_sum x x y z)
    (by simpa using lip_eject.dist_le_mul (sum x y) (sum x z)))

lemma slot_sup (x : Cell L) (y z : Cell M) :
    sum x (y ⊔ z) = sum x y ⊔ sum x z := by
  apply EBT.Cell.ext
  simpa using CForm.sum_sup x.val x.val y.val z.val

lemma slot_inf (x : Cell L) (y z : Cell M) :
    sum x (y ⊓ z) = sum x y ⊓ sum x z := by
  apply EBT.Cell.ext
  simpa using CForm.sum_inf x.val x.val y.val z.val

lemma rk_slot (y : Cell M) :
    rk (sum (0 : Cell L) y) = rk y := by
  have h := EBT.Cell.gap_sub_gap (sum (0 : Cell L) y) (sum 0 0)
  rw [gap_sum, gap_sum, sum_zero] at h
  simpa [EBT.Cell.gap_sub_gap] using h.symm

end LForm.Cell

theorem LForm.slotCAT [LocalCore C] [SemTensor C] [TailTensor C]
    [LMS.CompletionTheory.{u}] [FBComplement C] : CAT0 (Cell L) := by
  obtain ⟨_, M, _, ⟨a⟩⟩ := L.slot
  let f := Cell.sum (M := L) (0 : Cell M)
  refine ⟨fun x y t ht ht' => ?_⟩
  obtain ⟨z,h⟩ := a.cat.comparison (f x) (f y) t ht ht'
  refine ⟨Cell.eject z, fun w => ?_⟩
  have e : dist (Cell.eject z) w ≤ dist z (f w) := by
    simpa [f] using Cell.lip_eject.dist_le_mul z (f w)
  have k : Isometry f := Cell.iso_slot _
  have p := h (f w)
  simp only [k.dist_eq] at p
  exact (pow_le_pow_left₀ dist_nonneg e _).trans p

end OAI.NumberTheory.Langlands
