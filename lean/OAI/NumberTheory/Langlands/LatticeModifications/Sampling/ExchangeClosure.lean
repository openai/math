module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Exchange
public import OAI.NumberTheory.Langlands.AG.Concrete.Closure
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.UltraClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ExchangeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RetentionClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SprayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonPairClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SoundnessClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SilkLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePruning
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Room
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP

/-! # Shells and stress to sales -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall
open scoped AG.Concrete

public local instance salesChow (G : Ground) : ChowField G.k := chowField G.k G.p

public theorem exchangeTheorem (R : Roster) : Exchange R := by
  have := retentionAPITheorem
  have := ultraChartedTheorem R.k
  have := sprayAPI R.toGround
  have := wingIsolationTheorem R
  have := roomLawTheorem R
  have := R.meadowQPTheorem
  have := pruning R.toGround
  have := soundness R
  have := shellLaw
  exact exchange R buttonAPI buttonPairAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
