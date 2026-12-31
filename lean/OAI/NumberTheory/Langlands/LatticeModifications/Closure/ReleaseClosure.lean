module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Release
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Publish
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.VitalOneClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.ShinesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.LayoutClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Companion
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.SonataClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Bounce
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Reservoir
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.CitrusClosure
import OAI.NumberTheory.Langlands.LatticeModifications.OrthoShelfLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.LightsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.TollBridgeClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.RadiantClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.AmbiClosure

/-! Press release. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open scoped AG.Concrete Concrete
open scoped Sconce
open Wall PressureRoots

theorem release [HaveLocale] [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}] :
    Release := by
  have : Reservoir.wellspring.full.NeBot := Reservoir.wellspring_neBot
  let := Campaign.haveLayout
  let := Campaign.haveLandings'
  obtain ⟨r, fits, alight, rad, amb⟩ :=
    (Reservoir.wellspring.fits.and (alights.and (radiant.and ambi))).exists
  refine ⟨r.min, ?_⟩
  intro F _ _ S p l _ _ g rig sweep Λ w transcript
  have lights : Sconce.Lights g l := by
    refine sconceLightsWith rig l ?_
    intro u h P
    exact vitalOne rig sweep l _ _ u.has u.v P h.valid (h.cap P) (by
      rw [funext u.width]; exact tendsto_const_nhds)
  refine publish fits (citrus_basic _ fits.toFlows) (citrus_grafts _)
    alight rad (vitalOne rig sweep l)
    (fun b => drum rig sweep l _ rad b (.inr ⟨amb, bounce l⟩))
    (rig.shelfLaw ?_) transcript
  have := Campaign.warrantLaw_supply.{0,0}
  intro I U ci y r C ab dep m len co se ta st wi D v P A has n valid
  exact lights.shelfSingle rig r D has n valid

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
