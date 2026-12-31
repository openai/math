module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Geo
import OAI.NumberTheory.Langlands.Fr.Long
import OAI.NumberTheory.Langlands.Fr.Valuation
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Bill
import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.FilmProof
import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.ActionFee
import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Acting

/-! Closure of the single-packet meter tree bill.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

attribute [local instance] Fr.spanAPI Fr.degreeAPI Rates.playAPI film

public theorem geoAPI : GeoAPI := by
  exact {
    fee := fires_fee (acting _ _ _)
    blank := blank
    columns := caned
  }

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree
