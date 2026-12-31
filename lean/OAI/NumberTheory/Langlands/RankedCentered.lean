module

public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.CAT0IsometricInheritance

/-!
# Centered scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L]

variable (L) in
/-- Finite second-moment scores of zero mean. -/
@[ext]
structure Centered where
  val : Score2 L
  mean_zero : val.mean = 0

attribute [simp] Centered.mean_zero

namespace Centered

instance : CoeOut (Centered L) (Score2 L) := ⟨val⟩
attribute [coe] Centered.val

theorem val_injective : Function.Injective (val (L := L)) :=
  fun _ _ => Centered.ext

end Centered

variable [CutOK L]

theorem continuous_scoreMean : Continuous (fun x : Score2 L => x.mean) := by
  have h : Continuous (fun x : Score2 L => pairing x (Score2.constant 1)) := by
    unfold pairing
    fun_prop
  simpa [Score2.pairing_eq] using h

namespace Centered

open Langlands

instance : MetricSpace (Centered L) := MetricSpace.induced val val_injective inferInstance

instance : Zero (Centered L) := ⟨⟨0, by simp⟩⟩

instance : Add (Centered L) :=
  ⟨fun x y => ⟨x.val + y.val, by simp [Score.mean_add x.val.l2.l1 y.val.l2.l1]⟩⟩

@[simp] theorem val_zero : (0 : Centered L).val = 0 := rfl
@[simp] theorem val_add (x y : Centered L) : (x+y).val = x.val + y.val := rfl

instance : AddCommMagma (Centered L) where
  add_comm _ _ := val_injective (by simp [add_comm])

instance : AddZeroClass (Centered L) where
  add_zero _ := val_injective (by simp)
  zero_add _ := val_injective (by simp)

theorem dist_eq (x y : Centered L) : dist x y = dist x.val y.val := rfl

theorem isometry_val : Isometry (val (L := L)) := fun _ _ => rfl

@[fun_prop] theorem continuous_val : Continuous (val (L := L)) := isometry_val.continuous

omit [CutOK L] in
theorem range_val :
    Set.range (val (L := L)) = {x : Score2 L | x.mean = 0} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩; exact y.mean_zero
  · exact fun h => ⟨⟨x,h⟩,rfl⟩

theorem closed : IsClosed (Set.range (val (L := L))) := by
  rw [range_val]
  exact isClosed_eq continuous_scoreMean continuous_const

instance [CompleteSpace (Score2 L)] : CompleteSpace (Centered L) :=
  (completeSpace_iff_isComplete_range isometry_val.isUniformInducing).mpr closed.isComplete

theorem convex : GeoConvex (Set.range (val (L := L))) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ t ht ht'
  rw [Score2.interp_eq _ _ ht ht', range_val]
  change (_ + _ : Score2 L).mean = 0
  rw [Score2.toScore_add, Score.mean_add (Score2.l2 _).l1 (Score2.l2 _).l1]
  simp [Score.mean_scale _ (sub_nonneg.mpr ht'), Score.mean_scale _ ht]

private theorem cat : CAT0 (Centered L) :=
  isometry_val.cat_of_convex_range convex

instance : CAT0Cone (Centered L) := by
  let := cat (L := L)
  refine isometry_val.catCone_of_dilate rfl (fun x r hr => ?_)
  rw [Score2.dilate_eq, range_val]
  change (x.val.scale r).mean = 0
  simp [Score.mean_scale _ hr]

variable (x y : Centered L)

@[simp] theorem val_interp (t : ℝ) : (interp x y t).val = interp x.val y.val t :=
  isometry_val.interp ..

@[simp] theorem val_dilate (c : ℝ) : (dilate c x).val = dilate c x.val :=
  isometry_val.dilate rfl ..

theorem coneAdd_eq : coneAdd x y = x + y := by
  apply val_injective
  rw [val_add, ← Score2.coneAdd_eq, coneAdd, coneAdd, val_dilate, val_interp]

theorem pairing_eq : pairing x y = pairing x.val y.val := rfl

end Centered

end OAI.NumberTheory.Langlands
