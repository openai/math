module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sun
import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceSector
import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceIndoor
import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.BoilerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.ServiceClosure

/-! Sun Kit -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

public theorem sunKit : SunKit := by
  have := Custodian.serviceKit.{1}
  have := Boiler.broadcastKit.{1}
  constructor
  intro _ _ _ _ _ _ _ _ _ _ _ _ H fit P τ awake wd f D weft cover
  obtain ⟨M,reg⟩ := cover.regular weft
  refine ⟨M,?_⟩
  intro I C _ _ _ _ _ _ _ _ _ _ U _ V T t z g B r m k mem fits member morning pl exp year wx
  let d := Ride.start fit morning.climate fits morning.valid member g
  have u : Ride.Rise (d := d) k := ⟨awake.base d,Ride.start_allows ..,morning⟩
  exact d.furnace wd awake rfl exp mem reg u pl year wx

end OAI.NumberTheory.Langlands.LatticeModifications
