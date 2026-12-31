module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase

/-!
# Generation implies horizon (fc:lev:generation)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon

open ArithmeticIntersections Arith

/-- Tape horizon from local rules, separation, and generation; does not require Lie. -/
class API : Prop where
  generation {R : Arith} [LengthComplete R.G] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {l : t.Label G} {m : PrimeMotion P G} (h : l.PrePhase m)
    (hd : Dense (Subgroup.closure {z | ∃ p ∈ m.retained, ∃ e, z = m.alpha p e} :
      Set (TimeGroup G))) : m.Horizon

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon
