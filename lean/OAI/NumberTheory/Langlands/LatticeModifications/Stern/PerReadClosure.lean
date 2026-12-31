module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.PerRead
import OAI.NumberTheory.Langlands.LatticeModifications.Stern.PeriodImage
import OAI.NumberTheory.Langlands.LatticeModifications.Stern.BuoyClosure

/-! # The single-test reading rule -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

public theorem perRead : PerRead := by
  exact @perRead_of_buoy buoyAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
