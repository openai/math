module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Theta
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurve

/-!
# §§G4–6 ⇒ Grid API (*Arithmetic estimates*)

Assembly nodes for clients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Filter Topology
open LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Vec

/-- Consequence of sweep, for Grid clients. -/
class Conservation : Prop where
  conserves [Digit] [Arena.Facts] {P : PairGauge} (hP : Matches P)
      {α : Type} (B : Batch α) [B.VanishingBatch] [∀ i, (B.arena i).Spry]
      {K : LogScale B.U} (wt : B.Trace K) :
    Grid.Conserves B P K

/-- Existence of paths for Grid, with uniformity. -/
class Causeway : Prop where
  pathway [Digit] [Arena.Facts] (b₀ : Bond) :
    ∃ b : Bond, ∃ c : ℝ, 0 ≤ c ∧
      ∀ {P : PairGauge} (_ : Matches P)
        {d : Therm → Bond} (_ : d Therm.unit = b₀)
        {α : Type} (B : Batch α) [B.VanishingBatch] [∀ i, (B.arena i).Spry]
        (K : LogScale B.U)
        (a : Activation B) (_ : a.TracedActivation K d)
        (r : SurfaceMetric.LevelThreeModel) (_ : a.Theta K r.p)
        (t : Therm) (_ : 0 < t.width) (_ : 0 < t.l) (_ : t.u < 1),
      ∃ x, Grid.Path P K (a.N t) (a.P t) b c x

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
