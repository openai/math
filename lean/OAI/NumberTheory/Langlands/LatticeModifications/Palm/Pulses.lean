module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark

/-!
# Mark arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open CategoryTheory DG Collapse

variable {C : DGCat.{0}}

/-- An arrow agreeing up to target identification with a mark. -/
def Pulses (m : Mark C) {X Y : C.Obj} (f : X ⟶ Y) :=
  ∃ i : Y ≅ m.obj X, f ≫ i.hom = m.arrow X

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
