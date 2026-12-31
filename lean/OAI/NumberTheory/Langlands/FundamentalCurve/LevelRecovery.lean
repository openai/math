module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.TanStab
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tensor

/-!
# Realization, motion uniqueness and amplification (statements)
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Filter

/-- At every evaluation off finitely many primes the tangent distances
on the cover determine uniquely the displacement of log-prime time,
simultaneously for all levels extending the cover (at primes retained). -/
class CoverRecoveryAPI : Prop where
  recovery (B : Base) [B.Valid] [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {D : B.R.wires.SubRightAct (TimeGroup G)} (h : IsCover B D) :
    ∀ᶠ p in cofinite, ∀ m : PrimeMotion B.P G, m.IsLevel → D ≤ m.D →
      p ∈ m.retained → ∀ e g,
      (D.TanStab (B.P.spec p) e (Multiplicative.ofAdd (logPrime p), g) ↔ g = m.h p e)

/-- Amplify a scalar tape to witness a given level. Nominal bandwidth. -/
class LevelAmplifyAPI : Prop where
  amplify (B : Base) [B.Valid] [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {m : PrimeMotion B.P G} (hm : m.IsLevel)
    {t : Tape B.P (1/50)} (ht : t.Valid) (hf : t.Full) (hu : t.uses = Set.univ) :
    ∃ C : B.R.Bundle, C.Neutral ∧ C.rank = 1 ∧ (t.amplify C).Full ∧
      ∃ l : (t.amplify C).Label G, l.Phase m

end OAI.NumberTheory.Langlands.FundamentalCurve
