module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scan
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Iris.Lens

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Complete

/-! Terminal equality in lens. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Filter Pane
open scoped ENNReal Topology
variable [Serre.Available.{0}] {I : Type} {g : PIT.Fog I} {d : Dial g}
variable {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}

namespace Iris
variable {s : Scope μ Ω} (w : Iris s)

variable (p : Prism A d)
abbrev tail (x : ℝ) (t : s.R.T) :=
  p.barLat (s.mask w.k t) (w.q t.1) (w.q t.1).n x

variable {p}

lemma strip_shape (x) :
    ∀ᶠ t : s.R.T in s.R.U.f, (w.q t.1).strip (p.L (s.mask w.k t)) x = w.shape p x t := by
  filter_upwards [s.season.eventually w.grid.ask,s.season.eventually w.grid.pins]
    with t e b
  rw [shape,Prism.edge,Grid.strip,e,b.2]

variable [g.U.CI]

lemma tail_faint (h : p.Ready μ w.j) {x} (hx : 0 ≤ x) :
    s.Faint w.k (w.shape p x) (w.tail p x) := by
  have m := h.endGap w.grid.zoom s w.k hx
  unfold Prism.EndGap at m
  refine m.congr' ?_
  exact (strip_shape w x).mono fun t eq => by dsimp; rw [eq]; rfl

lemma tail_le (h : p.Ready μ w.j) {x} (hx : 0 ≤ x) :
    ∀ᶠ t in s.R.U.f, w.tail p x t ≤ w.shape p x t := by
  obtain ⟨_,_,v⟩ := h.view
  filter_upwards [w.strip_shape x, s.season.eventually (w.grid.zoom.ap x)]
    with t e h
  rw [← e]
  exact (w.q t.1).terminal (v.reach _) hx h

omit [g.U.CI] in
lemma sounds (h : p.Ready μ w.j) : w.Sounds p :=
  ⟨h.toBuilt,h.pickPlays w.grid s w.k⟩

abbrev tailCut (p : Prism A d) (x : ℝ) := w.cut (fun t => d.get (w.tail p x t))

lemma terminal (h : p.Ready μ w.j) {x} (hx : 0 ≤ x) :
    w.tailCut p x = w.leaf p x := by
  apply le_antisymm
  · exact w.mono ((w.tail_le h hx).mono fun _ e => d.get_mono e)
  · exact (w.tail_faint h hx).le h.flat ((w.sounds h).bounded x)

variable {a : Chamber s d}

lemma tail_top (l : a.Lit w.c w.j) (h : a.prism.Ready μ w.j)
    (le : w.lo a ≤ w.hi a) :
    (w.icon a).push (w.tailCut a.prism 0) ⊔ w.lo a = w.hi a := by
  rw [w.terminal h le_rfl]
  have c : w.Clear a := ⟨w.sounds h, l⟩
  exact le_antisymm (sup_le (Mor.push_le_iff.mpr c.high) le) c.split

lemma tail_low (l : a.Lit w.c w.j) (h : a.prism.Ready μ w.j) :
    (w.icon a).pull (w.lo a) ⊓ w.tailCut a.prism 0 = w.tailCut a.prism d.W := by
  rw [w.terminal h le_rfl,w.terminal h h.flat.valid.pos.le]
  have c : w.Clear a := ⟨w.sounds h,l⟩
  apply le_antisymm
  · exact (inf_le_inf_left _ (c.sounds.leaf_main 0)).trans c.low
  · refine le_inf ?_ (c.sounds.anti h.flat.valid.pos.le)
    obtain ⟨_,_,e⟩ := l.horn
    rw [w.pull_cut]
    exact w.mono (e.mono fun t b => (b (w.k t)).low.ge.trans inf_le_left)

end Iris
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
