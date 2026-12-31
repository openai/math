module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Margin
import OAI.NumberTheory.Langlands.LatticeModifications.Amplify.Union
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.PerfectDescentClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.AffineLimitClosure
import OAI.NumberTheory.Langlands.AG.CohomologyClosure
import OAI.NumberTheory.Langlands.AG.HigherClosure
import OAI.NumberTheory.Langlands.AG.ProperDescentClosure

/-! Componentwise amplification for portrait probes. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Amplify

open AG

attribute [local instance]
  chartDim perfectAmpleAPI ampleAPI affineLimitLaw higher AG.serre properDescent

public theorem closure : ArtPortrait.Glue := by
  intro p _ k _ _ _ _ X hx hu hc L ha
  exact componentwise hc p hu ha

end OAI.NumberTheory.Langlands.LatticeModifications.Amplify
