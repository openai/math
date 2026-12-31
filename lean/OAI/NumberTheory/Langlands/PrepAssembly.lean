module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Mechanic
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsSlotsAPI
public import OAI.NumberTheory.Langlands.BaseAmbient

public section

namespace OAI.NumberTheory.Langlands

open FundamentalCurve ArithmeticIntersections Arith

variable [HaveTapeTransfer] [ModesTheory.{0}] [WaveTheory.{0}]
  [Jet.SetupAPI] [SlotsAPI]

theorem ArithmeticIntersections.Tape.Label.Speaks.mechanic
    {R : Arith} [Ambient R] {P : PrimePlaces R}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G] {m : PrimeMotion P G} {L : ℝ} {t : Tape P L} {l : t.Label G}
    (h : l.Speaks m) : l.Mechanic := by
  obtain ⟨_,p,-⟩ := h.phase
  exact p.mechanic (p.slotSetup h.full).slots.ambient

theorem FundamentalCurve.BraidPrepTheory.assembled [HaveTiltTrick] : BraidPrepTheory where
  braidPrep h := h.mechanic.toBraidPrep

end OAI.NumberTheory.Langlands
