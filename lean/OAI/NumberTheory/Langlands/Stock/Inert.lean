module

public import OAI.NumberTheory.Langlands.Stock.Basic
public import OAI.NumberTheory.Langlands.LengthRanked

import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub

/-! # Inert descent in stock -/

public section

namespace OAI.NumberTheory.Langlands.Stock

open scoped Ac

variable {H : Ac} [Tensor H] [Abel H] {S : Store} (w : Stock H S)

/-- Quantitative criterion for passive descent. -/
structure Inert : Prop where
  faithful : w.F.Faithful
  replica {X} (p : Sb (w.F X)) {m n} (h : Disjoint (S.act m ⊤) (S.act n ⊤)) :
    ∃ u, dist p (w.F.sub u) ≤ dist ((w.ctrl.run m).wireSb p) ((w.ctrl.run n).wireSb p)

variable {w} {X Y : H}

theorem Inert.sub (h : w.Inert) {p : Sb (w.F X)} (hp : w.ctrl.Supports ⊥ p) :
    ∃ u, w.F.sub u = p := by
  obtain ⟨m, n, hd⟩ := S.split
  obtain ⟨u, hu⟩ := h.replica p hd
  have e : (w.ctrl.run m).wireSb p = (w.ctrl.run n).wireSb p :=
    hp (fun _ hr => by rw [le_bot_iff.mp hr, S.act_bot, S.act_bot])
  rw [e, dist_self, dist_le_zero] at hu
  exact ⟨u, hu.symm⟩

theorem Inert.arrow (h : w.Inert) {a : Mor (w.F X) (w.F Y)} (ha : w.stored.Supports ⊥ a) :
    ∃ f, w.F.map f = a := by
  have hs : w.ctrl.Supports ⊥ (w.F.graphSb a) := by
    rw [w.ctrl.supports_graph_iff]
    exact ha
  obtain ⟨u, hu⟩ := h.sub hs
  exact h.faithful.exists_of_sub_graph a u hu

end OAI.NumberTheory.Langlands.Stock
