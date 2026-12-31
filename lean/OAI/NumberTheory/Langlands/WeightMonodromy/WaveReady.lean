module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.API
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.WildResult

/-!
# Shared interface bundling two major inputs

For efficient assembly of large proof closures.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

class WaveReady : Prop where
  wild : Restr.WildRestrictionThm
  incidence : Incidence.IncidenceTheorem

theorem WaveReady.restrict [WaveReady] : Restr.RestrictionThm :=
  WaveReady.wild.basic

end OAI.NumberTheory.Langlands.WeightMonodromy
