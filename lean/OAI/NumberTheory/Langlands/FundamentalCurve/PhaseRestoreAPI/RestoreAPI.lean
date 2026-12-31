module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Transition

/-!
# Restoration at the same level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections

/-- Invariance under change of prime motion, including restoring any
primes on the tape. -/
class PhaseRestoreAPI : Prop where
  phase_of_transition_id {B : Base} [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L} {l : t.Label G} {m n : PrimeMotion B.P G} :
    m.Transition n (.id _) → m.IsLevel → n.IsLevel →
    l.Phase m → t.Full → n.retained ⊆ t.uses → l.Phase n

end OAI.NumberTheory.Langlands.FundamentalCurve
