module
public import OAI.NumberTheory.ShaFiniteness.Fee.WebPrice
public import OAI.NumberTheory.ShaFiniteness.FS.Full

/-!
# Probe cuts have finite degree
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Cabinet
open Filter OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

variable {D : Script} (C : Cabinet D) (s : C.menu) (p : Fee.Probe D)

theorem good_probe : (C.slot s).Good (C.probe s p) :=
  (C.good_web s _ _).map (C.full s) p.okA.rat

theorem good_shrunk {w X} :
    (C.shrunk s p w).Good X ↔ (C.slot s).Good X :=
  ((C.slot s).can w).good_modify.trans ((C.slot s).good_can w)

theorem good_shrunk_probe (w) :
    (C.shrunk s p w).Good (C.probe s p) :=
  (C.good_shrunk s p).mpr (C.good_probe s p)

theorem probe_sep_lb (w) {x} (hx : 0 ≤ x) (h : Script.Bop.Costs (D := D) p.A x) :
    ((C.slot s).sep w).price (C.web s p.block p.thinner) ≤
      ((C.slot s).sep w).price (C.probe s p) + x * (C.slot s).capacity := by
  have a := ((C.full s).fee_sep p.okA.good h w w).map (C.web s p.block p.thinner)
  rw [Hom.ker_eq_bot.mpr (p.bijective_A _).1, inf_bot_eq, WC.Bundle.deg_bot, zero_add,
    add_sub_cancel_left, max_eq_left hx, ((C.good_web s _ _).sep w).price] at a
  rw [← WithBot.coe_le_coe, WithBot.coe_add, ← ((C.good_probe s p).sep w).price]
  exact a

end OAI.NumberTheory.ShaFiniteness.Cabinet
