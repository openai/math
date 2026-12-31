module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Monocle.FeePass
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Xray
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Pulse
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Groove
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service

/-! # Following packet grooves -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

-- Station composites.
set_option backward.isDefEq.lazyProjDelta false


variable {c : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
    (v : Monocle t U F a m)
    (S : (bare x U F m).studio.Sightline F.cone c Y)

variable {w : (x.scene U F m).seed.Obj} {y : ℚ} {B : (x.venue U c F m).C.Obj}
  {f : B ⟶ ((x.scene U F m).gen c).obj w}


variable {p q : (bare x U F m).test.Packet}
variable [CastLaw] [OpenWater] {r : ℝ} (good : Y.Good r)
  {b s} (hb : t.Backed U F a m b s)

section
variable {n : ℕ} (pr : (t.bill U F a m).Stocked n)
  {z : Seal.Mode} (S' : (t.bill U F a m).studio.Sightline
    (wedge F a).cone z (v.mint Y))

include pr S' good hb

lemma xray_moves (l : BareLive p a w y) (k : BareLive q a w y)
    (d : (bare x U F m).test.Groove p q) :
    PulseAt v S f l.white (xray_bino pr l).paid ↔
    PulseAt v S f k.white (xray_bino pr k).paid := by
  obtain ⟨lab,rn,g,ig⟩ := d
  have h := xray_bino pr l
  have j := xray_bino pr k
  let B := bare x U F m
  let φ := (B.edict.program.rep g).wl (B.context w).sheet.box
  have sq := v.natural_equal h.paid j.paid hb
    (port_width lab w) (h.yaw.trans j.yaw.symm) φ
  refine pulse_move S good f l.white k.white g ig (v.fee_monic _) ?_ sq
  have ev := pulse_same_rank (w := atYaw t U F a m w y) S' h.paid.live j.paid.live
    pr.rich.toRanked (xray_label t a lab) rn
  exact ev

lemma watches_moves (d : (bare x U F m).test.Groove p q) :
    Watches v S p f y ↔ Watches v S q f y := by
  have hk : BareLive p a w y ↔ BareLive q a w y := by
    unfold BareLive
    rw [port_width d.1 w]
  rw [watches_iff pr,watches_iff pr]
  exact ⟨fun h l => (xray_moves v S good hb pr S' (hk.mpr l) l d).mp (h (hk.mpr l)),
    fun h l => (xray_moves v S good hb pr S' l (hk.mp l) d).mpr (h (hk.mp l))⟩

end

include good hb

lemma watches_track [Service] [CanvasLaw]
    (d : Relation.EqvGen (bare x U F m).test.Groove p q) :
    Watches v S p f y ↔ Watches v S q f y := by
  induction d with
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h k => exact h.trans k
  | rel _ _ d =>
    have r := hb.life.polished.toProduction
    exact watches_moves v S good hb r.toStocked (r.valid.sightline .direct (v.good good)).some d

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
