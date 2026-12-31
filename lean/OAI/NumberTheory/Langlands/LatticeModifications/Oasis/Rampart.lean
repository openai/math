module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Activate
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Cement
import OAI.NumberTheory.Langlands.LatticeModifications.Cleavage
import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.FareMono
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Tiling

/-!
# Era freight via almanac authority
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Filter _root_.Topology Anchor Almanac Stereo Rates
open scoped Ac

variable [GenericKit.{0}] {B : Backdrop} {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {o : Outpost B} {l : S.Scope o.p}

lemma cement (h : Shine o) : Cement S o := by
  obtain ⟨_,⟨_⟩⟩ := h
  refine ⟨fun _ => Shipment.rk_actual S o, ?_⟩
  intro p h W pos x y u v
  simp only [Shipment.actual_box S o h,Sash.red_box]
  exact (Mor.gap_push ((p.sash S o h).port W).hom ..).trans
    (Epic.gap_pair pos.le ..)


variable [VelocityKit.{0}] [Serre.Available.{0}] {G : Foundry B S} {s : G.Shop}
  {a : S.QuakeShape} {D : Daylight S} {R : Rig s o l} {g : Dial l a}

lemma Gate.reign (gate : Gate D R g) (room : EngineRoom D R g)
    (up : Upgrade D R g) (master : Master o l) :
    Reign D R g := by
  apply gate.reign_of_expand room up master
  intro I U x k lic ord Ω d gd
  obtain ⟨_,gt,port,c,le⟩ := gd.round
  exact ⟨_,gt,(gate.pavilion.credentials lic ord).sale_mono gd.toValid gt.toValid port c le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
