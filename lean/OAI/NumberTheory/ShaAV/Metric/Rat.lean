module
public import OAI.NumberTheory.ShaAV.AV.Basic
public import OAI.NumberTheory.ShaFiniteness.Green.Number

/-! # Algebraic points -/

public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness

namespace SAV

variable {K : Amb}

namespace PV

variable {X : PV} {x : X}

lemma Rat.exists_numberField (hx : X.Rat alg x) :
    ∃ K : Amb, NumberField K ∧ X.Rat K x :=
  ⟨IntermediateField.adjoin ℚ (Set.range (X.coord x)),
    numberField_adjoin (Set.finite_range _) (by rintro _ ⟨i, rfl⟩; exact hx i),
    fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

lemma Rat.alg [NumberField K] (hx : X.Rat K x) : X.Rat alg x :=
  hx.mono (le_alg _)

end PV

namespace AV

lemma defined_alg (X : AV) [X.Algebraic] : X.Defined alg := by
  obtain ⟨K, _, h⟩ := Algebraic.exists_defined (X := X)
  exact h.mono (le_alg _)

namespace Defined

variable {X : AV} (h : X.Defined K)

/-- Group of K-rational points. -/
@[expose] def ratGroup : AddSubgroup X where
  carrier := {x | X.Rat K x}
  add_mem' := h.rat_add
  neg_mem' := h.rat_neg
  zero_mem' := h.rat_zero

lemma mem_ratGroup {x : X} : x ∈ h.ratGroup ↔ X.Rat K x := .rfl

end Defined

end AV
end SAV
