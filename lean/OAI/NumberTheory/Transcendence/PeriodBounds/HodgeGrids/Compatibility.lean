module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Definition
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements


@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid

open LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

/-- Grids with matching central node agree in macro order on the
common index square. Same thermal setup and measurement gauge. -/
class GridOverlapLaws : Prop where
  agrees [Digit] [Arena.Facts] {α : Type} {B : Batch α} [B.VanishingBatch]
      [∀ i, (B.arena i).Spry]
      {K : LogScale B.U} (trace : B.Trace K) {P : PairGauge} (hP : Vec.Matches P)
      {N M : ℕ} {t : Therm} {speed speed' : ℕ → ℝ}
      {W V : Square B t}
      (left : Core P K N speed W) (right : Core P K M speed' V)
      (pin : W.node (0,0) = V.node (0,0)) {i}
      (hi : In N i) (hi' : In M i) :
      W.node i = V.node i

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid
