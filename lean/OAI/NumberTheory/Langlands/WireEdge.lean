module

public import OAI.NumberTheory.Langlands.WireSys.WireBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import Mathlib.Tactic.Linarith

/-!
# Mixed edges and even cuts

Even cuts have zero discrepancy against every other cut (rectangles of the
expected rank). We use mixed edges involving an even cut in the second factor
against arbitrary nested cuts in the first factor.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {X Y : C}

namespace TensorPP

variable {P : RawPP C} (T : TensorPP P)

/-- First cylinder joined with rectangle. Typically `p ≤ p'`. -/
def edge (p p' : P.pred X) (q : P.pred Y) :=
  T.rect p' q ⊔ T.cyl Y p

theorem edge_self (p : P.pred X) (q : P.pred Y) : T.edge p p q = T.cyl Y p :=
  sup_eq_right.mpr inf_le_left

theorem edge_bot_left (p : P.pred X) (q : P.pred Y) : T.edge ⊥ p q = T.rect p q := by
  rw [edge, cyl_bot, sup_bot_eq]

theorem rect_inf_cyl {p p' : P.pred X} (h : p ≤ p') (q : P.pred Y) :
    T.rect p' q ⊓ T.cyl Y p = T.rect p q := by
  rw [inf_comm, rect, ← inf_assoc, inf_eq_left.mpr (T.cyl_mono Y h)]
  rfl

end TensorPP

namespace WireSys

variable (W : WireSys C)

/-- All rectangle discrepancies against q are zero. -/
def EvenCut (q : W.pred Y) : Prop :=
  ∀ {X} (p : W.pred X), rk (W.ten.rect p q) = rk p * rk q

theorem evenCut [W.Independent] (q : W.pred Y) : W.EvenCut q :=
  fun p => W.rk_rect p q

theorem EvenCut.rk_edge {W : WireSys C} {q : W.pred Y} (hq : W.EvenCut q)
    {p p' : W.pred X} (h : p ≤ p') :
    rk (W.ten.edge p p' q) = rk p * W.mass Y + (rk p' - rk p) * rk q := by
  have e := rk_sup_add_rk_inf (W.ten.rect p' q) (W.ten.cyl Y p)
  rw [← TensorPP.edge, TensorPP.rect_inf_cyl _ h, hq _, hq _, rk_cyl] at e
  linarith

end WireSys
end OAI.NumberTheory.Langlands
