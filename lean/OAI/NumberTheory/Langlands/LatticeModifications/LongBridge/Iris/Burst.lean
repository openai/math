module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Iris.Lens
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Cabin.Echo

/-! Ignition by incoming rays. -/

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

structure Ray (a z : Chamber s d) (f : Mor a.Y z.Y) (u : Mor a.prism.X z.prism.X)
    : Prop where
  clear : w.Clear a
  echo : a.cabin.Echo z.cabin f u
  low : (w.map f).push (w.lo a) ≤ w.lo z
  main : (w.map u).push (w.main a.prism) ≤ w.main z.prism
  bar : (w.map u).push (w.bar a.prism) ≤ w.bar z.prism

namespace Ray
variable {w} {a z : Chamber s d} {f : Mor a.Y z.Y} {u : Mor a.prism.X z.prism.X}
  (h : w.Ray a z f u)
include h

lemma hit {T} (t : (w.map u).push (w.leaf a.prism 0) ≤ T) :
    (w.map f).push (w.hi a) ≤ w.lo z ⊔ (w.icon z).push T := by
  apply ((w.map f).push_mono h.clear.split).trans
  rw [Mor.push_sup, ← Mor.seq_push, ← w.map_seq, ← h.echo.sq, w.map_seq, Mor.seq_push]
  exact sup_le (le_sup_of_le_right ((w.icon z).push_mono t)) (le_sup_of_le_left h.low)

lemma start :
    (w.map u).push (w.leaf a.prism 0) ≤ w.main z.prism :=
  ((w.map u).push_mono (h.clear.sounds.leaf_main 0)).trans h.main

lemma shifts {x t} (source : a.prism.PickGap s w.q w.k x)
    (ht : 0 ≤ t) (late : x ≤ t) :
    (w.map u).push (w.leaf a.prism 0) ≤
      (w.τ d t _).pull (w.bar z.prism) := by
  have k := h.clear.sounds.advance 0 ht
  rw [zero_add] at k
  rw [← Mor.push_le_iff, ← Mor.seq_push, ← w.map_seq,
    ← d.natural, w.map_seq, Mor.seq_push]
  apply le_trans _ h.bar
  exact (w.map u).push_mono (k.trans (h.clear.sounds.of_gap
    (h.clear.sounds.gap_later source late)))

end Ray

variable {w}
variable {ι : Type} [Fintype ι]
  {a : ι → Chamber s d} {z : Chamber s d}
  {f : ∀ i, Mor (a i).Y z.Y} {u : ∀ i, Mor (a i).prism.X z.prism.X}
  (r : ∀ i, w.Ray (a i) z (f i) (u i))
  (fill : Chamber.Fills a z w.j w.k f)
include r fill

lemma absorb {T} (t : ∀ i, (w.map (u i)).push (w.leaf (a i).prism 0) ≤ T) :
    w.hi z ≤ w.lo z ⊔ (w.icon z).push T := by
  have h := (s.covers_iff ..).mp fill
  apply h.trans
  rw [PIT.Fuse.cut_sup, PIT.Fuse.cut_finset_sup]
  refine sup_le le_sup_left (Finset.sup_le fun i _ => ?_)
  rw [PIT.Fuse.cut_push]
  exact (r i).hit (t i)

variable (cz : w.Clear z)
include cz

lemma pierce {T} (t : ∀ i, (w.map (u i)).push (w.leaf (a i).prism 0) ≤ T) :
    w.leaf z.prism 0 ≤ T ⊔ w.leaf z.prism d.W := by
  have h := absorb r fill (fun i => le_inf (t i) (r i).start)
  rw [sup_comm] at h
  apply (le_inf (cz.high.trans ((w.icon z).pull_mono h)) (cz.sounds.leaf_main 0)).trans
  rw [Mor.pull_sup_push, sup_inf_assoc_of_le _ inf_le_right]
  exact sup_le_sup inf_le_left cz.low

lemma burst {x} (hx : 0 ≤ x) (src : ∀ i, (a i).prism.PickGap s w.q w.k x)
    (wit : ∃ H, z.prism.PickGap s w.q w.k H) :
    z.prism.PickGap s w.q w.k x := by
  apply cz.sounds.bootstrap wit
  intro t ht
  have t0 := hx.trans ht
  have h := pierce r fill cz (fun i => (r i).shifts (src i) t0 ht)
  have c := cz.sounds.cover 0 t0 cz.sounds.flat.valid.pos.le
  rw [zero_add] at c
  refine c.trans (sup_le (((w.τ d t _).push_mono h).trans ?_) le_sup_left)
  rw [Mor.push_sup]
  refine sup_le (le_sup_of_le_right (Mor.push_le_iff.mpr le_rfl)) (le_sup_of_le_left ?_)
  rw [add_comm]
  exact cz.sounds.advance _ t0

end Iris
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
