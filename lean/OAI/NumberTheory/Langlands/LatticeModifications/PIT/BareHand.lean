module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.BareFluent
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SwarmBound

/-!
# Bare receipts and readiness

Assembly from OpenSea and HarborCore.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I}
variable {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M} {fee : Entry I Idle}

namespace Bare.Dock

variable {v : Viewer M} (h : Dock s v.lamp)
include h

theorem pay (x : Qty) (a b : Idle) {Z : I → Tokens} (f : StepOp Z E) (c : Bool) :
    OrdPay s x ((bareOffice s.F v).duo.cut a c) ((bareOffice s.F v).duo.cut b c) f := by
  intro A m _ _
  apply Ble.cheap
  intro i
  have k := (h.aboard.full i).bright
  cases c
  · change _ ≤ (v.lamp i).wr ⊤ _
    rw [k.wr_top]
    exact le_top
  · dsimp only [StepOp.push,Plate.wr]
    erw [h.true_cut,k.wr_bot,Mor.push_bot]
    exact bot_le

open Cube

theorem walk (f : ∀ j, StepOp (Y j) E)
    (t : Schedule.SetUp s fee Y E) (q : Quiet s Y)
    (ks : ∀ x, s.F.White x →
      OrdKS s x (fun _ => (⊤ : Plate v.lamp)) (fun _ => ⊥) f) :
    WalksFee s (bareOffice s.F v).duo (bareHead s.F) fee.width fee.yaw f where
  plain := q
  raises _ _ ax := white_more ax t.approaches.supports t.nonneg
  pay _ j c := h.pay _ _ _ (f j) c
  cube x _ l := by
    have a := l ⊥
    have z : level (⊥ : Vtx n) = 0 := by
      change level (fun _ : Fin n => false) = _
      simp [level]
    rw [z, zero_smul,add_zero] at a
    simp only [h.lo]
    exact ks x a

theorem ready [OpenWater] [HarborCore] : Ready s v where
  fluent := h.fluent
  room q a := by
    have r := HarborCore.reckon h.aboard.sail.anchor a.swarm
      (a.swarm.forms h.aboard.wealth)
    refine ⟨r.top,?_⟩
    change Both s (((bareOffice s.F v).duo.lo _).claim _) _
    rw [h.lo]
    exact r.bot
  motion f t q ks := by
    have k := h.fluent
    have w := h.aboard.sail.ward (bareOffice s.F v).duo _ k.heading
      k.regular.toRates k.regular.stretch
    exact (HarborCore.harbor w k.heading).runs f t (h.walk f t q ks)

end Bare.Dock

theorem bareHand_follows [OpenWater] [HarborCore] : Bare.Hand where
  bounded h _ _ ha := h.glow_bound ha
  ready h := h.ready

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
