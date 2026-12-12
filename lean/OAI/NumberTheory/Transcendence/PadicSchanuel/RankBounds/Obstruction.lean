module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds.LayerRanks
public import OAI.NumberTheory.Transcendence.PadicSchanuel.TestMeasurements
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.WeightProfiles

/-!
# The archimedean rank obstruction

Residue rank bounds give a lower bound on a linear combination of the test
measurements. With sufficiently separated degrees this bound is positive,
contradicting the feasibility inequality obtained from the comparison with
the p-adic place.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Matrix

/-- At spaced degrees, the cell bounds rule out feasibility. -/
def Obstruction : Prop :=
  ∀ [StateSpace.Facts] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
    (r : FilteredTestSystem) (s : MeasurementStage j) (L : ℕ) [Fact L.Prime],
    0 < r.h → r.h ≤ r.n → DegreesSeparated j.d.clock.activity r.n r.d r.R →
    ∀ (E : ℕ) (B : Bool → GL r.Wire (UltraGerm s.f.V ℂ)),
      let X := fun arc => r.shape.lens E (B arc)
      E + 10 * r.R ≤ s.N →
      (∀ arc, (X arc).ScaledTame s.K.tall s.S s.N) →
      r.ResidueTraceRankBounds s.K s.S (fun arc => (X arc).act.coor) →
      ¬ r.Feasible (r.measurements s L X)

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds
