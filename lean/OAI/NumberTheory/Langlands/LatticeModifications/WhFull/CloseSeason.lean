module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Season
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Forecast
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Ward
import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Cinder
import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Closure

/-! # WhFull: CloseSeason -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull

public theorem weatherLaw : WeatherLaw := by
  have := Impeller.sootLaw
  have := Bursary.loanBank
  constructor
  intro _ _ _ _ _ P h
  apply forecast h
  · exact fun g w => g.cinder w
  · exact fun g => g.gleam

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull
