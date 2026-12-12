module

public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.HeightCriterion

/-! Local radical term, in Place/step conventions. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Arith Classical in
def OAI.NumberTheory.Vojta.Unbounded.localRad {ι E : Type} [Field E] [NumberField E]
    (a : ι → E) (v : Place E) : ℝ :=
  if ∀ i j, v.abv (a i) = v.abv (a j) then 0 else OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v
