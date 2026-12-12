module

public import OAI.NumberTheory.Transcendence.Deep.Leading.LogGamma
public import OAI.NumberTheory.Transcendence.Geo.Log.Injective

public section

namespace OAI.NumberTheory.Transcendence.Geo

theorem LogGammaInj.assemblyStep [LogSch.DivisorFacts] : LogGammaInj where
  inj := logsOpen_sections_injective

end OAI.NumberTheory.Transcendence.Geo
