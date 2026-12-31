module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.AtSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotCost

/-!
# Rank, degree and spectator for slots
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]

/-- Facts used in renewal. -/
structure SlotFacts (m : PrimeMotion P G) (close : Bool) (l : t.Label G)
    (w : ℝ) (g : Profile G) : Prop where
  rank (X) : R.rank ((m.atSlot close l w g).g X) =
    g.mass * (m.horiz close).R.rank X
  affine : (m.atSlot close l w g).Affine g.moment
    (l.slotCost g + (w - g.mass) * g.moment)
  mover : (m.slotMover close l w g).Coh

class AtSlotAPI : Prop where
  facts
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {l : t.Label G} {m : PrimeMotion P G}
      [R.NeutralTensor]
      (h : l.RunSetup m) (close : Bool) {w g} (hg : l.SlotOK w g) :
    SlotFacts m close l w g

end OAI.NumberTheory.Langlands.FundamentalCurve
