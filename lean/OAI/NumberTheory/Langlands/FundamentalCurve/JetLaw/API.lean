module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Law
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Control
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Basic

/-!
# Jet law for phases (statement)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open ArithmeticIntersections Arith

/-- Global-local law for jet expressions in tape or slot packets.
See `Law`; apply it to a lattice expression using `Law.apply`. -/
class API : Prop where
  phase {R : Arith} [Ambient R] [IsDense R] {P : PrimePlaces R} {A : R.Bundle}
    {L} {t : Tape P L} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] {l : t.Label G} {m : PrimeMotion P G}
    {port : Jet.Port L} {w : ℝ} {f : Profile G}
    (ph : l.Phase m) (hf : t.Full) (γ : ReturnGerm P)
    (fit : port.Fits w f) (ha : A.Neutral) :
    Law m.sample γ t.mult (port.F l w) f (Jet.jet l m.sample port w f A)
  control {R : Arith} [Ambient R] [IsDense R] {P : PrimePlaces R} {s}
    (hp : P.ValidOn s) (hs : IsSparse sᶜ) (γ : ReturnGerm P) (A : R.Bundle) :
    Control γ A

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
