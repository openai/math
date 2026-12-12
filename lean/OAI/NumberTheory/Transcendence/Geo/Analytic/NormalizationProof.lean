module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Normalization
import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmp
import OAI.NumberTheory.Transcendence.Geo.Betti.UCT

/-! Assembly step for rational normalization of integration. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Analytic

open Betti

theorem IntegrationNormalized.assemblyStep
    (d : IntegralClassDetects) (r : ManifoldTopRank) : IntegrationNormalized :=
  IntegrationNormalized.of_inputs d r
    (fun K _ => ((SS.frame K).evalH_bijective ℚ _).1)
    qiso_restrictSmooth

end OAI.NumberTheory.Transcendence.Analytic
