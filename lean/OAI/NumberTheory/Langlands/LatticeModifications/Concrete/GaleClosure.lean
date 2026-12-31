module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Gauge
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.SoundProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.GaugeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.TideProof
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.HayClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Wall AG Space
open scoped AG.Concrete

variable (R : Roster)

public section

@[scoped instance]
theorem brookeSound : Brooke.Sound R := by
  exact Brooke.sound

@[scoped instance]
theorem brookeGauge : Brooke.Gauge R := by
  have := R.basisTheorem
  have := angleLawTheorem R
  exact Brooke.gauge

@[scoped instance]
theorem brookeTide : Brooke.Tide R := by
  have := angleLawTheorem R
  exact Brooke.tide

end
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
