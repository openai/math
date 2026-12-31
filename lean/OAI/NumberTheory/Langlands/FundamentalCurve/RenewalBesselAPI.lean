module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotCost
public import OAI.NumberTheory.Langlands.HilbRep.HilbertAPI
public import Mathlib.Topology.Bases

/-!
# Bessel, and separability
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections ED

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]

variable [R.NeutralTensor]

/-- Claims for one level. -/
structure BesselClaims [Division]
    (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R) : Prop where
  bessel (close : Bool) {f} (hf : l.RegularLSC f) :
    (m.heightRep s close).Bessel f (l.slotCost f)
  separable (close : Bool) :
    TopologicalSpace.SeparableSpace (m.height s close)

class BesselAPI [Division] : Prop where
  claims {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G] {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      (h : l.RunSetup m) (hs : s.Valid) :
    BesselClaims l m s

end OAI.NumberTheory.Langlands.FundamentalCurve
