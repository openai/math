module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactModelResults
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactTargetTheorem

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement

theorem TargetTheorem.assemblyStep [ModelResults] [Deep.AbsoluteComparison] :
    TargetTheorem :=
  ModelResults.result Deep.comparisonPP

end OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement
