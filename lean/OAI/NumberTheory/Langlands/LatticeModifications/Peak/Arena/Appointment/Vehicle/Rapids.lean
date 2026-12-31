module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.River
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.BadgeReceipt
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastShift
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Sales

/-!
# Firing paid shots over the receipt

P4 `peak:tester`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter Topology
open scoped Ac

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

namespace Appointment.Vehicle

variable (h : a.Vehicle) {x : Sheet v.machine.N v.Yaw}
include h

lemma valid_locks (m : MarkedFee v.st v.head x) :
    Receipts.Valid v.st.U (padlock P.edict.region x.box) :=
  h.riches.padlock_valid
    (m.toClear.onBook (h.bond.basic.heading.bright m.live).1.nonneg) h.bond.basic.bank

variable [Bakery.Kit] (g : a.Ground n)
include g

lemma covers (m : MarkedFee v.st v.head x) (u : v.Pick) (c) :
    ∀ᶠ y in v.st.U.f, CoverFees ((P.office u).duo.cut x.tag.yaw c y)
      (P.edict.region y) (x.box y) := by
  obtain ⟨_,w⟩ := h.ward u
  exact m.marked.choose_spec.covers w.toAdjusted m.toParcel
    (h.bond.basic.heading.bright m.live).1
    (((g.month u).sales g.mount g.lanes _ _ m.live c).free (g.mount.zone m.live) c)
    h.riches h.bond.basic.bank

lemma fires [HarborCore] (m : MarkedFee v.st v.head x) {c} {f : Shot v.machine x.box}
    (p : ∀ u, Through v.st.U (P.office u).toViewer ((P.office u).duo.cut x.tag.yaw c)
      f (padlock P.edict.region x.box)) :
    P.edict.fired c x f := by
  intro u
  obtain ⟨_,w⟩ := h.ward u
  refine (h.harbor u).invoice (Voucher.badgeInvoice ?_ w.toAdjusted)
    (h.valid_locks m) (p u)
  exact ⟨m.toParcel,(h.bond.basic.heading.bright m.live).1,m.marked,
    (g.month u).sales g.mount g.lanes _ _ m.live c⟩

end Appointment.Vehicle
end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
