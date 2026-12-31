module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Invoice
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Chamber.Whistle

/-!
# Prohibitive expense
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] {Q : Quest t R}
  (a : Tune Q)

open Classical

def demand (s : Finset a.Main) (p) :=
  (1 - 2*a.e) - if p ∈ s then a.H+1 else 0

lemma demand_sum {s : Finset a.Main} (h : s.card ≤ Q.b) (i) :
    a.temp a.M i - a.eps*a.temp a.M i ≤ ∑ᶠ p, a.temp (a.demand s p) i := by
  let := Fintype.ofFinite a.Main
  unfold temp
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← mul_assoc, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ (a.c.pos i).le
  unfold demand
  rw [Finset.sum_sub_distrib, ← finsum_eq_sum_of_fintype, finsum_const, a.card_Main,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  have m := mul_le_mul_of_nonneg_right
    (show (s.card:ℝ) ≤ Q.b by exact_mod_cast h)
    (show 0 ≤ a.H+1 by linarith [a.hp])
  linarith [a.miss]

variable {a} [Nontrivial R]

lemma demand_bin (s : Finset a.Main) (p h) {x}
    (g : p ∉ s → x ≤ (a.clean p h).yes) :
    x ≤ a.bin (a.D (some p) 0 h) (a.temp (a.demand s p)) := by
  unfold demand
  split
  next =>
    have e : a.bin (a.D (some p) 0 h) (a.temp (-a.H)) = ⊤ :=
      a.floor_unit fun i => Chamber.Whistle.row (d:=(a.d i).toDesk)
        ⟨a.c.pos i,(a.sharp i _).sound,(a.sharp i _).play⟩ ..
    refine le_top.trans (e.ge.trans (a.zoom.monotone fun i => Score.ge_antitone _ ?_))
    exact mul_le_mul_of_nonneg_right (by linarith [a.ep]) (a.c.pos i).le
  next ne => rw [sub_zero]; exact g ne

variable {b : a.Bill} {y : a.Blades} (tune : ∀ i, b.Settles i (y i))
  {x : a.scene.F} (c : a.Clear x)

include tune c

/-- Majority total. -/
lemma Clear.row (h : Bool) :
    x ≤ a.see fun i =>
      ((y i).C.D 0 0 h).pos.ge (a.temp a.M i - a.eps*a.temp a.M i) := by
  apply (a.clean_net h).majority (c.dense h)
  intro s l u k
  let m (i) (p) := (a.D (some p) 0 h i).pos.ge (a.temp (a.demand s p) i)
  have le : u ≤ a.zoom.see (fun i => ⨅ p, m i p) := by
    rw [a.zoom.see_meet]
    exact le_knot.mpr fun p => demand_bin s p h (k p)
  exact le.trans (a.zoom.monotone fun i =>
    ((tune i).row h _).trans (Score.ge_antitone _ (a.demand_sum l.le i)))

lemma Clear.goal (h : b.Paid x) :
    x ≤ a.zoom.see fun i => (y i).goal (a.temp a.M i) a.eps
      (a.temp (a.N*a.c.u+b.U) i) := by
  have g := c.kept
  rw [guard,le_inf_iff,le_knot,le_knot] at g
  simp only [Blade.goal,Chamber.test,Zoom.see_inf]
  refine le_inf ?_ (le_inf ?_ ?_)
  · refine le_trans ?_ (a.zoom.monotone fun i => (tune i).offset)
    rw [a.zoom.see_meet]
    exact le_knot.mpr fun p => le_inf (g.1 p) (h p)
  · refine le_trans ?_ (a.zoom.monotone fun i => (tune i).pivots)
    rw [a.zoom.see_meet]
    exact le_knot.mpr g.2
  · rw [a.zoom.see_meet]
    exact le_knot.mpr (c.row tune)

omit tune in
lemma Clear.endgame (h : b.Paid x) (g : a.Gain b.U b.W) : x = ⊥ := by
  choose y t using b.settle
  exact a.stuck_goal g (fun i => (t i).sharp) c.flat (c.goal t h)

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
