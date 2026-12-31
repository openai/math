module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye.Strike
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus
import OAI.NumberTheory.Langlands.LatticeModifications.TillLink
import OAI.NumberTheory.Langlands.LatticeModifications.Cover
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye.Hit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Retina
import OAI.NumberTheory.Langlands.LatticeModifications.Certify

/-!
# Proof of width strike criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye

open Probe Lab DG

lemma strike [SwitchgearAPI] [CanvasLaw] [CastLaw] [Test.RFLaw]
    [OpenWater] [HarborCore] : StrikeAPI where
  widen p q hr h g k := by
    obtain ⟨σ, inst, d, s, a, _, cover, enters, w, y⟩ := g
    obtain ⟨z⟩ := Office.Telescopes.closeup h
      (HarborCore.reckon q.sent.fluent.aboard.sail.anchor)
    have m := SwitchgearAPI.sent p.sent p.exterior p.toProduction
    have n := SwitchgearAPI.sent q.sent q.exterior q.toProduction
    have casing := casing z p q w y (y.high q.toStocked enters)
    have vm := p.toProduction.valid
    have vn := q.toProduction.valid
    rename_i x bm bn L _ _ r u
    have master := bn.bill.reader.heart.master.toGood
    have wide := (n.feeds k y).beam (vn.bench k) master
    have thin := ((m.feeds k w).post (J := bn.bill.reader.heart) z.scale hr).beam
      (vm.bench k) master
    rw [mul_comm u r] at thin
    have complete : ((bn.bill.scene L).bedplate k).Complete k :=
      fun _ hj => vn.ready.complete k hj
    exact (vm.ready.widen complete cover casing master wide thin).1

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye
