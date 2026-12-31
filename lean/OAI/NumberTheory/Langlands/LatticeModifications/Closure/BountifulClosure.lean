module

public import OAI.NumberTheory.Langlands.LatticeModifications.Census.Bountiful
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Citrus
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.RadiantClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.CitrusClosure
import OAI.NumberTheory.Langlands.LatticeModifications.WinterClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.BoxesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.ShelfClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.VitalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rider
import OAI.NumberTheory.Langlands.LatticeModifications.SailWide
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.TollBridgeClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-!
# Activation of winter law
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Filter Wall
open scoped Concrete

theorem Closure.bountiful [GenericKit.{0}] [VelocityKit.{0}] :
    ∀ᶠ r in Reservoir.wellspring.full, r.citrus.Bountiful := by
  let := Campaign.warrantLaw_supply.{0,0}
  filter_upwards [Reservoir.wellspring.fits, Closure.radiant] with r hf rad
  intro F _ _ S hd
  obtain ⟨ω,hw⟩ := winterKit.issue maker S hd
  refine ⟨ω, ?_⟩
  intro p l K R H hs rig sw
  have vital : H.Vital.{0} l := Closure.vital rig sw hs l
  exact hw H _ _ rig (rig.boxLaw sw) (CloseBox.shelfLaw rig sw hd hs l)
    (rad.rider vital) (rad.sailWide (Closure.citrus_basic _ hf.toFlows) vital)

end OAI.NumberTheory.Langlands.LatticeModifications
