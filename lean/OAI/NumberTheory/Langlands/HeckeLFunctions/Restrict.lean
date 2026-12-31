module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Restrict

/-! Restricting a setup. -/

@[expose] public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Langlands.FundamentalCurve.Sites OAI.NumberTheory.Langlands.FundamentalCurve.Forms
namespace OAI.NumberTheory.Langlands.HeckeLFunctions

variable {k : Type} [Field k] {C D : Display k} {P : Type}

lemma Orders.restrict_denom (L : Orders D P) (F : DisplayMap C D) (X : C.Test) :
    (L.restrict F).denom X = L.denom (F.obj X) := by
  ext x
  rw [mem_denom, mem_denom]
  constructor
  · intro h
    induction h with
    | @basic x s h => exact .basic (s := s) h
    | mul _ _ h h' => exact .mul h h'
    | dvd h _ ih => exact .dvd h ih
  · intro h
    change (F.obj X).base.unop at x
    induction h with
    | @basic x s h => exact .basic (s := s) h
    | mul _ _ h h' => exact .mul h h'
    | dvd h _ ih => exact .dvd h ih

namespace Lift.Setup

variable (U : Setup D P) (F : DisplayMap C D)

/-- Restrict setup. -/
def restrict : Setup C P where
  ord := U.ord.restrict F
  family := U.family.restrict F

variable [AddCommGroup P] [Module ℝ P] [Lattice P]
  [U.Good] [IsSite C] [IsSite D]

instance : (U.restrict F).Good where
  law := inferInstanceAs (U.ord.restrict F).Law
  gates X s p hp hpos := by
    obtain ⟨g,h⟩ := Good.gates (U := U) (F.obj X) s p hp hpos
    exact ⟨g, hp, Frac.le_restrict_on F _ X h.mem, h.small, h.large⟩
  exact := by
    intro X Y f
    have h := Good.exact (U := U) (F.map f)
    rw [F.base_map] at h
    exact h
  denom X := (Good.denom (U := U) (F.obj X)).trans (U.ord.restrict_denom F X).symm

lemma compare_restrict :
    U.Compare (U.restrict F) F .id where
  mapping := U.family.mapping_restrict F
  ord := U.ord.comparable_restrict F

end Lift.Setup
end OAI.NumberTheory.Langlands.HeckeLFunctions
