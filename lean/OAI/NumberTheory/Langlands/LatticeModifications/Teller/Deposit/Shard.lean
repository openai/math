module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth.Glint
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FusingOffice
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
# Glint at a paid deposit

Fees evaluated at *every* live pass in glint formulas.
The glint starts at exposed seed readings; no dependence on seed choice
or paid/bare login.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open PIT _root_.CategoryTheory DG Wall Supply Emission
open scoped Ac

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {y : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {W : y.Wide}
    {Q : Counter S F}
    (D : Deposit (m.station U F) (y.wide W m) Q)
    {b : y.Buttons} {j : ℕ → ℕ}

/-- Actual sheet. -/
abbrev gate (x) (p : D.berth.B.edict.Packet) := D.berth.B.plate x p.val

namespace gate

variable {D} {x : D.berth.B.seeds.Obj} {p q : D.berth.B.edict.Packet}

lemma width (d) : (D.gate x (D.berth.behind d p)).tag.width = (D.gate x p).tag.width := by
  rw [gate,gate,Playbill.plate_width,Playbill.plate_width]
  exact congrArg (_ + ·) (add_zero _)

lemma yaw (d) :
    (D.gate x (D.berth.behind d p)).tag.yaw = (D.gate x p).tag.yaw - Q.bill d := by
  rw [gate,gate,Playbill.plate_yaw,Playbill.plate_yaw,sub_eq_add_neg]
  exact (add_assoc _ _ _).symm

end gate

namespace Served

variable [CastLaw]
    {D} {n : ℕ} (h : D.Served n)
    {x : D.berth.B.seeds.Obj} {p q : D.berth.B.edict.Packet}

include h

lemma valuable (l : D.berth.B.roll.live x p) :
    Valuable D.layer.st D.layer.head (D.gate x p) :=
  (h.on_.stocked.lit l).valuable le_rfl h.keystone.basic.heading

lemma rules (l : D.berth.B.roll.live x p) :
    D.office.Rules D.layer.st (D.gate x p) :=
  h.sent.laws.rules (h.valuable l)

omit [CastLaw] in
lemma lease
    (l : D.berth.B.roll.live x p) (r : D.berth.B.roll.live x q)
    {f} (g : D.berth.B.edict.program.Go false p.val q.val f) :
    (D.office.lease D.layer.st).pass false (D.gate x p) (D.gate x q) (D.berth.B.packetMX x p q f) :=
  h.on_.stocked.toSetup.pass_packet h.sent.laws.valid.toAdmits l r g

omit [CastLaw] in
lemma lease_glint {d} (g : D.berth.Glint d)
    (l : D.berth.B.roll.live x p) (r : D.berth.B.roll.live x (D.berth.behind d p)) :
    (D.office.lease D.layer.st).pass false (D.gate x p) (D.gate x (D.berth.behind d p)) (MX.id _ _) := by
  have := h.lease l r (g.leans.slide g.eff)
  rw [Playbill.packetMX, MX.wl_id] at this
  exact this

lemma glint_square {d} (g : D.berth.Glint d)
    (l : D.berth.B.roll.live x p) (r : D.berth.B.roll.live x (D.berth.behind d p)) :
    (h.rules l).good.sq.Square (h.rules r).good.sq (aid _)
      ((light U D.office.ink).map (D.berth.B.reader.map (D.gate x p)
        (D.gate x (D.berth.behind d p)) (MX.id _ _))) := by
  have := (h.rules l).square (h.rules r) (h.lease_glint g l r)
  erw [Viewer.airMap_id] at this
  exact this

end Served
end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
