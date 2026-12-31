module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Proj
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
import OAI.NumberTheory.Langlands.MotionArtin
import OAI.NumberTheory.Langlands.BaseArtin

/-! Validity of a tower and main existence assertion.

-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Filter

namespace Tower

variable {B : Base}

/-- Projections to Artin level motions via Galois. -/
def GalCompatible (T : Tower B) : Prop :=
  ∀ F : GField, T.Proj (B.artin F) (TimeGroup.map (GalCompact.artin T.K F))

/-- The tower gives compatible cofinite levels for all Lie quotients
of its compact group; every (even cosparse) level is represented. -/
class Valid (T : Tower B) : Prop where
  level : ∀ q, (T.motion q).IsLevel
  retained_cofinite : ∀ q, (T.motion q).retained ∈ cofinite
  transition : ∀ {q r} (h : q ≤ r),
    (T.motion r).Transition (T.motion q) (TimeGroup.map (LieQuotient.projOfLE h))
  exists_proj {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] (m : PrimeMotion B.P G) :
    m.IsLevel → ∃ f, T.Proj m f
  gal : T.GalCompatible

end Tower

/-- Every prescribed base has a tower. -/
class HaveTower : Prop where
  valid : ∀ (B : Base) [B.Valid], ∃ T : Tower B, T.Valid

end OAI.NumberTheory.Langlands.FundamentalCurve
