module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelBuild
import OAI.NumberTheory.Langlands.FundamentalCurve.Central
import OAI.NumberTheory.Langlands.QuotientSeparation

/-! Lie quotient separation and central section: closure. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem LieQuotientSeparationAPI.proved : LieQuotientSeparationAPI := by
  constructor
  intro K _ _ _ _ _ x y e
  by_contra h
  obtain ⟨q,hq⟩ := LieQuotient.separates h
  exact hq (e q)

public theorem CentralSectionAPI.proved : CentralSectionAPI :=
  centralSectionAPI

end OAI.NumberTheory.Langlands.FundamentalCurve
