module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Pulse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveDefs

/-!
# P2: theorems at a tape prime
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open ArithmeticIntersections

structure Theorem : Prop where
  /-- `fc:M:cosets`. -/
  cosets {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {l : t.Label G} {m : PrimeMotion P G} :
    l.Phase m → t.Full → ∀ p ∈ t.uses, ∀ e,
      Pulse (tangent m p e) p ∧ Cosets l e (tangent m p e) ∧ Detected l e (tangent m p e)
  /-- `fc:M:contact` and `fc:M:restoration`. -/
  contact {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {l : t.Label G} {m : PrimeMotion P G} :
    l.Phase m → t.Full →
    IsLieWave m.retainedᶜ m.law (lieWave m.retainedᶜ m.law) ∧
      ∀ W, IsLieWave m.retainedᶜ m.law W →
        (∀ p ∈ t.uses, Contact l p (tangent m p) W.Ω) ∧ Restoration l m W.Ω

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
