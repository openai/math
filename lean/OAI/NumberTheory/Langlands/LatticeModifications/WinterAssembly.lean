module

public import OAI.NumberTheory.Langlands.LatticeModifications.WinterKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch.Regular
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Recital
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Income
import OAI.NumberTheory.Langlands.LatticeModifications.ProvincePass
import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceDepth
import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceSector
import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceIndoor

/-! Assembly of the Winter outputs -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Boiler Campaign Custodian

public theorem winterAssembly
    [WarrantLaw.{0,0}] [HaveLayout] [RecitalLaw.{0,1,0}]
    [BT.AptAPI.{0}] [BroadcastKit.{1}] [ServiceKit.{1}] [FurnaceKit] :
    WinterKit := by
  constructor
  intro _ _ _ T F _ _ S hd
  choose dial ign using fun M => FurnaceKit.ignite M T.list S.clock.totalDim T.tunes hd
  let ω : FrostCode S.clock.totalDim :=
    ⟨T.temp,fun n => temp_pos _ _,dial,fun M => (ign M).size⟩
  refine ⟨ω,?_⟩
  intro p l K R _ H fit P rig box shelf rider sail
  have h := Fleet.awake_of_rider box shelf rider
  have warm : H.Warming fit := Fleet.warming rig shelf
  refine {
    awake := ⟨T,h⟩
    warming := warm
    lunch := Fleet.lunch rig warm sail
    deep := h.deepFill rig
    economy := h.economy rig
    employer := h.employer hd
    steams := ?_
  }
  intro y f D weft covers
  obtain ⟨M,reg⟩ := covers.regular weft
  exact ⟨M,h.steams hd (ω := ω) ign reg⟩

end OAI.NumberTheory.Langlands.LatticeModifications
