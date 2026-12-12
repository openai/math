module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.PeriodSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Plane.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.TateField

/-! # Elliptic periods over the solvable field -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Groups

/-- Compositum of the mixed Tate period field and the field of periods of
1-motivic systems with solvable Mumford–Tate group. -/
def Fsol : IntermediateField qbar ℂ :=
  FT ⊔ solField IsOneMotivic

/-- **Paper 2, cor:elliptic** -/
def PeriodTheorem : Prop :=
  IndependenceOver Fsol

/-- Inputs for the combined result. -/
class CombinedInput : Prop where
  independent : AlgebraicIndependent qbar baseValues
  mem : ∀ i, baseValues i ∈ FT
  exists_generic : ∃ p : RSys.Pred qbar HT,
    p.IsGeneric ∧ IsOneMotivic ≤ p ∧ FT ≤ solField p

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
