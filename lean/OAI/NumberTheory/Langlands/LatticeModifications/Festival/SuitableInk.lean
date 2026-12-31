module

public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner

/-! # Supplying a specific palette for the donor tour -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Festival

open ArithmeticIntersections Arith Mixed Reel Meters
variable [HaveSun] {B : Base} [B.Valid] [SlopeTensor B.R]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable (f : Festival B P R)
variable [GenericKit.{0}] [VelocityKit.{0}]

/-- Witnesses as in Headliner.tickets with this choice of m. -/
def SuitableInk (m : Marking B) : Prop :=
  ∃ (s : Spindle B.R) (d : Flow B s) (a : Archive B),
    s.Valid B.pal Set.univ 1 ∧ d.Good P ∧ a.Valid ∧
    d.marking P ≤ m ∧ f.mark ≤ m ∧
    m.Sound ∧ m.Joint ∧ Marking.Joint (a.marking ⊔ m)

theorem Headliner.suitableInk {f : Festival B P R} (h : f.Headliner) :
    f.SuitableInk h.tickets.choose_spec.choose_spec.choose :=
  ⟨_, _, h.tickets.choose_spec.choose_spec.choose_spec⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Festival
