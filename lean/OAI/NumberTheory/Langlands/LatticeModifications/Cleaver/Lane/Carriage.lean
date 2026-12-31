module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Relay
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.DockRights
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Threads
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plant
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI
import OAI.NumberTheory.Langlands.Stored.Active

/-! # Coupling both legal moves -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}


private theorem relay_legal {H : Hedge M} (ho : H.Open)
    (a b : Bay w x y c j d) {f k} (hf : H.Legal f) (hk : MX.Uses H.st.U H.region k) :
    H.Legal (relay a b f k) := by
  cases j
  · have coh : H.Coherent := by
      unfold Hedge.Coherent
      rw [ho]
      exact .of_forall fun _ => Guard.coherent_any
    exact Hedge.Legal.seq coh (ho.spectate ⟨f,hf⟩ _).legal
      (legal_toll ho (Tape.uses_cut (hk.wl _) _) _)
  · have hx : f.mx.Uses H.st.U H.region := hf.supports.mono fun _ h _ _ _ => h
    exact legal_toll ho (Tape.uses_cut (((hx.wl _).wr _).seq (hk.wl _)) _) _

variable {H : Hedge M} {g : Gear d} (h : Charge w x y c j H g)

theorem Charge.sound : h.kick.Sound where
  hinge := h.hinge
  legal a b f u hf := by
    apply relay_legal h.openG
    · refine ⟨?_,?_,.of_forall fun _ => by rw [h.openG]; trivial⟩
      · rw [← h.clock]
        exact hf.width
      · have t := hf.supports
        rw [show w.hedge.st.U.f = H.st.U.f by rw [h.clock]] at t
        exact (t.and h.region).mono fun _ e => e.1.mono e.2
    · exact (h.ok.uses u).mono (.of_forall fun _ => bot_le)
  glint a b f k u s := by
    unfold Glint at s
    rw [show w.hedge.st.U.f = H.st.U.f by rw [h.clock]] at s
    exact relay_glint a b _ s
  zero a b u := by
    have e := relay_add_1 a b 0 0 (g.move u)
    rw [zero_add] at e
    have z := add_left_cancel (e.symm.trans (add_zero _).symm)
    exact .of_forall fun _ => congrFun z _
  id a := (relay_same a a _ (h.ok.id _)).trans
    (.of_forall fun _ => congrFun (relay_id a) _)
  seq a b c f k u t _ _ := (relay_same a c _ (h.ok.seq u t)).trans
    (relay_seq a b c _ _ _ _ (h.ok.uses u))
  addS a b f k u := .of_forall fun _ => congrFun (relay_add_1 a b f k (g.move u)) _
  addX a b f u t := by
    have e := relay_add_2 a b f (g.move u) (g.move t)
    rw [←h.ok.add] at e
    exact .of_forall fun _ => congrFun e _

end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
