module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pennant.PennantStage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeHorizontal

/-!
# Lifting at a Lie level
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]

/-- Readiness and moves at a Lie level. -/
structure Pennant.LiftKit (X : Pennant P L G) (l : t.Label G) (m : PrimeMotion P G)
    (close : Bool) : Prop where
  ready {f} : l.SlotOK 0 f → X.Ready (m.D.sub.stage close) l f
  slotOK_right {f} : l.SlotOK 0 f → ∀ z, l.SlotOK 0 (f.right z)
  translate {f} : l.SlotOK 0 f → ∀ z,
    X.Moves (m.D.sub.stage close) (m.D.sub.stage close)
      (m.D.translate close z) f (f.right z)

class PennantLiftAPI : Prop where
  liftKit
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      [R.NeutralTensor]
      {l : t.Label G} {m : PrimeMotion P G}
      (h : l.RunSetup m) {X : Pennant P L G} (hx : X.Valid l m) (close : Bool) :
    X.LiftKit l m close

end OAI.NumberTheory.Langlands.FundamentalCurve
