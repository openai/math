module
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex.Fixture.Credential
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Flux

/-! # Eligible probes using the final-lane budget -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
open _root_.CategoryTheory DG Lab

open PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]

namespace Fixture
open XP Touchdown

variable (e : Fixture K T)

abbrev fanFee := XP.fan e.u.F e.a
abbrev fanStencil := Fee.stencil e.u.F e.fanFee
abbrev FanWheel (s : ℕ → ℕ) := e.t.Wheel e.u.F e.u.m s e.fanFee
abbrev Calibrated {s} (z : e.FanWheel s) :=
  (z.ruler (XP.dial e.fanFee)).Calibrated e.bill.edict e.fanStencil
abbrev Proper {s} (z : e.FanWheel s) := e.t.Paid e.u.U e.u.F e.a e.fanFee z

/--
Receipt for any valid wheel on the covering fan.
`within`: all pencil packets within whole-wheel inventory.
Thus if that inventory meets Last, so do the packets.
`local_maps`: even the maps use only bottom region.
`usage` also covers the whole-wheel inventory at once.
-/
structure FanReceipt {s} (z : e.FanWheel s) : Prop where
  calibrated : e.Calibrated z
  covers : e.fanStencil.Covers e.lab
  high : e.bill.studio.High calibrated.pencil
  usage : Usage e.u.U (e.u.m.station e.u.U e.u.F).K e.u.F e.bill.edict.roles z.atlas.whole
  within (l) : ∀ᶠ i in e.u.U.f, (calibrated.pencil.f.obj l).val.box.use i ⊆ z.atlas.whole i
  local_maps {l m} (a : l ⟶ m) : (z.reel.map a).Uses e.u.U ⊥

variable {e}


theorem FanReceipt.last {s} {z : e.FanWheel s} (r : e.FanReceipt z)
    {d : Deck e.u.U} (h : Last d z.atlas.whole) (l) :
    Last d (r.calibrated.pencil.f.obj l).val.box.use :=
  h.mono (r.within l)

variable (e)

/-- Eligibility certificate owed at Funds. -/
structure FanReady (s : ℕ → ℕ) : Prop where
  live (i) : (e.fanFee i).Live e.u.F e.a
  receipt (z : e.FanWheel s) : e.Proper z → e.FanReceipt z

end Fixture
end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ex
