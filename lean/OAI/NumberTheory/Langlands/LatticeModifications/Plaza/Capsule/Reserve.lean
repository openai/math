module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Capsule
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.LocalMarket.Local
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Aura
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Funds
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Site.Sides

/-!
# Creator's charge: Abbey on either side
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open _root_.Filter Pair
open ArithmeticIntersections Arith Supply Solo Pair.Illum Exchange Exchange.Glacier

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

namespace Capsule

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab in
private theorem score {ι σ : Type} {L : Lab ι} {M : Lab σ} {A : Scene L}
    {c : Seal.Mode} {r : Route ι σ} {X : BP.Gadget A M} {w k χ}
    (h : BP.Credit c r X (some w) k χ) :
    BP.Score c r X ⟨True, w⟩ k χ := by
  obtain ⟨q, ch, f, t, e⟩ := h
  refine ⟨q, ch, f, t, (fun _ => e), ?_⟩
  exact fun x y _ => (sub_eq_zero.mpr (e x)).trans (sub_eq_zero.mpr (e y)).symm

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Reamp.{0}] [Serre.Available.{0}] [DG.Db.Law] [VelocityKit.{0}]
  {W : Palace S} {D : Daylight S} {r : Wall.Reservoir}

variable {I : Type} {U : UFrame I} {H : Station W U} {p : H.Pulse}
  {b : Bool} {c : Seal.Mode}
variable [W.Installed] [Solo.Desk W]

theorem backed (kiosk : Capsule W r D) (h : H.Site D r) (clear : H.Clear D r b p) :
    (H.P.seat.lights p.o I).Backed U ((H.θ.site H.t).side b) H.a H.recd
      (H.P.seat.dials I) (fun _ => S.clock.totalDim) := by
  have rank := h.rank_side b
  have age := rank.age h.viable.duty.toAwake
  obtain ⟨_, loft⟩ := kiosk.loft H b p h clear
  exact ⟨_, H.P.seat.funds p.o age (loft.brilliance rank).lit⟩

variable [XP.Service] [Lab.BookLaw]

theorem laud (kiosk : Capsule W r D) (h : H.Site D r) (clear : H.Clear D r b p)
    {v χ} (m : Maker (H.P.seat.lights p.o I) U ((H.θ.site H.t).side b)
      H.a H.recd c H.m v χ) :
    H.p.Laud ((H.θ.site H.t).side b) H.i c χ := by
  have valid := (kiosk.backed h clear).valid c c
  obtain ⟨_, loft⟩ := kiosk.loft H b p h clear
  obtain ⟨w, budget, e⟩ := m.credited valid
  exact ⟨_, _, _, loft, c, ⟨True, w⟩, budget, True.intro, score e⟩

theorem attractive [Abbey W] (kiosk : Capsule W r D)
    (h : H.Site D r) (clear : H.Clear D r b p) {e : H.spool} {wide}
    (x : Borealis.Bare e ((H.θ.site H.t).side b) H.recd c wide)
    {v χ} (m : Maker (H.P.seat.lights p.o I) U ((H.θ.site H.t).side b)
      H.a H.recd c H.m v χ) :
    Attractive H.bank x χ := by
  have ne := (h.rank_side b).ne
  have sub : (H.θ.site H.t).side b ⊆ H.θ.pair.face := by
    cases b
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have counts := Abbey.counts h.viable h.attained h.ci ne (h.fits sub) (kiosk.laud h clear m)
  intro z good _ _ _ _ a _ fit
  have protection := counts x.finder x.mount x.isOpen x.lens good fit
  obtain ⟨_, pos, bd⟩ := protection.cap
  exact ⟨_, protection.pay pos bd⟩

end Capsule

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
