module

public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.Lens

/-!
# Fixed finite labels through an ultraproduct
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open Lab Filter

variable {I : Type} (U : UFrame I)

/-- Used for fixed labels. (No need to constrain label families here since only
using the mirrors of the label lens.) -/
abbrev fixedFamily : LabelFamily I where
  U := U
  K _ := finiteKit
  ok _ := True
  ok_unit := trivial
  ok_prod _ _ := trivial

namespace FixedLens

variable {A B : Lab finiteKit}

lemma exists_value (x : I → A) : ∃ a, ∀ᶠ i in U.f, x i = a := by
  have h : ∃ᶠ i in U.f, ∃ a, x i = a := Frequently.of_forall fun _ => ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := frequently_exists.mp h
  exact ⟨a, Ultrafilter.frequently_iff_eventually.mp ha⟩

def val (x : I → A) := (exists_value U x).choose

lemma eventually_val (x : I → A) : ∀ᶠ i in U.f, x i = val U x :=
  (exists_value U x).choose_spec

lemma eq_val_iff (a : A) (x : I → A) : a = val U x ↔ ∀ᶠ i in U.f, a = x i :=
  ⟨by rintro rfl; exact (eventually_val U x).mono fun _ h => h.symm, fun h =>
    let ⟨_, h₁, h₂⟩ := (h.and (eventually_val U x)).exists
    h₁.trans h₂⟩

lemma map_val (f : A → B) (x : I → A) :
    f (val U x) = val U (fun i => f (x i)) :=
  (eq_val_iff ..).mpr ((eventually_val U x).mono fun _ h => congrArg f h.symm)

abbrev mirror (A : Lab finiteKit) : U.fixedFamily.LabRep A where
  seq _ := A
  ok := trivial
  cls := val U
  surj a := ⟨fun _ => a, ((eq_val_iff ..).mpr (Eventually.of_forall fun _ => rfl)).symm⟩
  eq_iff := by
    intro x y
    rw [eq_val_iff]
    exact eventually_congr ((eventually_val U x).mono fun _ h => by rw [h])

end FixedLens

open FixedLens

/-- Lens looking at fixed finite labels. -/
abbrev fixedLens : LabLens U.fixedFamily finiteKit where
  mirror := mirror U
  unit := by
    unfold mirror LabelFamily.LabRep.unit
    congr
  prod A B := by
    have he : @val _ U (A.prod B) =
        fun x => (@val _ U A (fun i => (x i).1), @val _ U B (fun i => (x i).2)) :=
      funext fun x => Prod.ext (map_val U (B := A) Prod.fst x) (map_val U (B := B) Prod.snd x)
    unfold mirror LabelFamily.LabRep.prod
    congr
  map f := ⟨fun _ => f, map_val U f⟩

lemma reps_fixed {A B : Lab finiteKit} (f : A → B) :
    (U.fixedLens.base A).Reps (U.fixedLens.base B) f (fun _ => f) :=
  map_val U f

end OAI.NumberTheory.Langlands.UFrame
