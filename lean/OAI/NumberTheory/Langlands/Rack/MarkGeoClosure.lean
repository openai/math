module

public import OAI.NumberTheory.Langlands.Rack.RayLift
public import OAI.NumberTheory.Langlands.Rack.MarkGeo
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.Rack.Law
import OAI.NumberTheory.Langlands.TitsMap
import OAI.NumberTheory.Langlands.Rack.MarkGeoProof

/-! Closing marked geometry. -/

namespace OAI.NumberTheory.Langlands.Rack

public theorem rayLift : RayLift where
  carry f hf ξ := by
    have h := Isometry.of_dist_eq hf
    exact ⟨titsMap f ξ, titsMap_speed h ξ, fun x t ↦ (titsMap_ray h ξ x t).symm,
      titsMap_busemann h ξ⟩

public theorem markGeoAPI : MarkGeoAPI :=
  @markGeo_of natTransferWorks transferAPI rayLift

end OAI.NumberTheory.Langlands.Rack
