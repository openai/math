module

public import OAI.NumberTheory.Transcendence.Eff.DNF
public import OAI.NumberTheory.Transcendence.Eff.QE
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Coverage
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Ring

/-! # Representation of Kontsevich–Zagier periods -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

theorem kontsevich_zagier_period_coverage : KZ.Relations.Coverage :=
  KZ.Relations.assemblyStepCoverage
    (@KZ.assemblyStepRingDescription
      (@Effective.DNF.assemblyStepQE (@Effective.EffQE.assemblyStep)))

end OAI.NumberTheory.Transcendence.MumfordTate
