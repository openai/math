module

public import OAI.NumberTheory.Langlands.Cover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.WireSys.Attained

/-!
# From levels to covers and back

Statements to be provided by blocks for

* horizontal systems;
* attainment;
* qualification/realization (a coarse output; finer tracking of
  tape and primes elsewhere).
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Filter

/-- Every Lie level gives a horizontal cover. -/
class LevelCoverAPI : Prop where
  cover (B : Base) [B.Valid] [B.R.NeutralTensor] {G : Type} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    (m : PrimeMotion B.P G) :
    m.IsLevel → IsCover B m.D

/-- Completeness for attainment. -/
class LevelAttainmentAPI : Prop where
  attained (B : Base) [B.Valid] [B.R.NeutralTensor] {G : Type} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    (m : PrimeMotion B.P G) :
    m.IsLevel → m.D.sub.sys.Attained

/-- Realization of covers on compact Lie groups. -/
class CoverRealizationAPI : Prop where
  realize (B : Base) [B.Valid] [B.R.NeutralTensor] {G : Type} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    (D : B.R.wires.SubRightAct (TimeGroup G)) :
    IsCover B D →
    ∃ m : PrimeMotion B.P G,
      m.IsLevel ∧ m.retained ∈ cofinite ∧ D ≤ m.D

end OAI.NumberTheory.Langlands.FundamentalCurve
