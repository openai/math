module

public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Pile
import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.TollRank
import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Compress
import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Make
import OAI.NumberTheory.Langlands.MeterBasic
import Mathlib.Algebra.BigOperators.Field

/-!
# First differences with packing

Apply `Soot.derivative` and stack prices to bound one step's
drop in packed nullity. See `Kiln.TollRank` for the original
binary estimate.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

noncomputable section

open scoped Ac
open Dust Supply

open Kiln Vacuum Filter Needle Strings Stove

variable {I : Type} {U : UFrame I} {S : Shelf} {r : I → RateCard} {p : I → Stove}
  {d : Dial} {v : Volume} {s : ℕ} {X Y : Badges} {ar : Badges → ℕ+}
  {f : ∀ i, Repair (p i).g}
  {L : Face} {c : Cell Badge} {J : Finset Badges} {a : ℝ} {t : Tuning}

lemma cap_div {u f : I → ℝ} {x k : ℝ} (h : Cap U u f x) (p : 0 < k) :
    Cap U u (fun i => f i / k) (x / k) := by
  intro ε e
  filter_upwards [h _ (mul_pos e p)] with i a
  rw [div_right_comm]
  simpa [add_div, p.ne'] using div_le_div_of_nonneg_right a p.le

lemma level_sum {α : Type} [Fintype α] {u : I → ℝ} {f : I → α → ℝ} {x : α → ℝ}
    (h : ∀ j, Level U u (fun i => f i j) (x j)) :
    Level U u (fun i => ∑ j, f i j) (∑ j, x j) := by
  simp only [Level, Finset.sum_div]
  exact tendsto_finsetSum _ fun j _ => h j

/-- Packed nullity. -/
public abbrev packed {x : Stove} (r : Repair x.g) (c) :=
  (r.mill.cell c).null x.G.counter

lemma Live.delta (g : Test S ar s L ⟨X, insert Y J⟩ a t) (y : Y ∉ J)
    {x : Stove} {r : Repair x.g} (h : Live r S ar) :
    packed r ⟨X, J⟩ - packed r ⟨X, insert Y J⟩ ≤
      (x.G.counter.loss (r.mill.stack X (insert Y J) J Y)
        - x.G.rank (r.mill.problem X (insert Y J) J).col) / t.arity Y := by
  have m : Y ∈ insert Y J := Finset.mem_insert_self ..
  have u := h.ready (g.fits.grains m)
  rw [← g.ok Y m] at u
  obtain ⟨p, -, -, c, b⟩ := u
  change Channels _ p.core (r.mill.car {Y}) at c
  change c.Code (r.mill.turn {Y} Y false) (r.mill.turn {Y} Y true) p.line at b
  have e : (t.arity Y : ℕ) * x.G.rank p.core = 1 :=
    (c.rank x.G.isRank).symm.trans <|
      h.actor _ (Finset.singleton_subset_iff.mpr (g.fits.grains m))
  have k : (t.arity Y : ℝ)⁻¹ = x.G.rank p.core := inv_eq_of_mul_eq_one_right e
  rw [div_eq_mul_inv, k]
  refine derivative h.burns.market.meter h.valid.toValid h.actor y g.fits (g.apart y)
    (i := c.inl 0) ⟨c.proj 0, by rw [c.inl_proj, ite_eq_left rfl]⟩ ⟨_, b.base 0⟩ ?_
  exact ⟨_ ≫ₐ _ ◁ₐ c.proj 0, by
    rw [Mor.seq_assoc, ← wl_seq]; exact b.sharp₁.symm⟩

namespace Batch

variable (b : Batch U S d r v ar f)
include b

lemma term (x : S.Unary s X) (q : Load S X Y) (j : J ⊆ S.inventory.powerset) :
    Level U (scale r X) (fun i => (p i).G.rank ((f i).mill.term Y J)) (v s (width Y)) :=
  ((b.baked.rank (q.unary x)).unit (q.scale_eq b.baked.rise)).congr <|
    b.live.mono fun i h => by
      dsimp only [Mill.term]
      rw [(p i).G.isRank.tensor, h.actor _ j, mul_one]
      rfl

lemma cols (x : S.Unary s X) (q : Load S X Y) (j : J ⊆ S.inventory.powerset) (K) :
    Level U (scale r X) (fun i => (p i).G.rank ((f i).mill.problem Y J K).col)
      (bits K * v s (width Y)) := by
  simp only [Problem.col, rank_pile]
  exact Level.sum_const fun _ => b.term x q j

public theorem column (g : Test S ar s L c a t) :
    Level U (scale r c.A) (fun i => (p i).G.rank ((f i).mill.cell c).col)
      (Fintype.card (Bits c.G) * curve v s L a) := by
  rw [curve, ← g.width_base]
  exact b.cols g.base (.refl g.base.sub) g.fits.grains c.G

public theorem fee (g : Test S ar s L c a t) :
    Cap U (scale r c.A) (fun i => packed (f i) c) (curve v s L (a - t.debt c.G)) :=
  ((b.column g).cap.sub (b.cell g)).mono (by simp [cold])

lemma rows (g : Test S ar s L c a t) (j : J ⊆ c.G) :
    Level U (scale r c.A) (fun i => (p i).G.rank ((f i).mill.problem c.A c.G J).row)
      (∑ i : Pair J, curve v s L (a + t.width i.j)) := by
  simp only [Problem.row, rank_pile]
  refine level_sum fun e => ?_
  rw [curve, ← g.price (j e.mates.mem)]
  exact b.term g.base (g.more (j e.mates.mem)) g.fits.grains

public theorem drop (g : Test S ar s L ⟨X, insert Y J⟩ a t) (y : Y ∉ J) :
    Cap U (scale r X) (fun i => packed (f i) ⟨X, J⟩ - packed (f i) ⟨X, insert Y J⟩)
      ((curve v s L (a + t.width Y - t.debt J) - curve v s L (a - t.debt J)) / t.arity Y) := by
  have old := b.cols g.base (.refl g.base.sub) g.fits.grains J
  have new := (b.cols g.base g.step g.fits.grains J).add (b.rows g (Finset.subset_insert ..))
  rw [g.width_base] at old
  have w : width (X ∪ Y) = _ := g.price (Finset.mem_insert_self ..)
  rw [w] at new
  have k : 0 < (t.arity Y : ℝ) := by positivity
  refine (((cap_div ((new.cap.sub (b.stack g y)).sub old.floor) k).of_le scale_pos ?_)).mono ?_
  · filter_upwards [b.live] with i h
    rw [← (p i).G.isRank.bip]
    exact h.delta g y
  · apply le_of_eq
    simp only [hot, bits, curve]
    ring

public theorem fresh (x : S.Unary s X) :
    Level U (scale r X) (fun i => packed (f i) ⟨X, ∅⟩) (v s (width X)) := by
  have z := b.cols x (.refl x.sub) (Finset.empty_subset _) ∅
  rw [show bits (∅ : Finset Badges) = 1 by simp [bits, Bits], one_mul] at z
  refine z.congr (b.live.mono fun i h => ?_)
  have w : ((f i).mill.cell ⟨X, ∅⟩).d = 0 :=
    bipro.ext_in fun e => (Finset.notMem_empty _ e.mates.mem).elim
  dsimp only [packed, Problem.null, Cost.loss]
  rw [w, ← Palet.cost_counter, h.burns.market.meter.cost_zero, sub_zero]

public theorem slack (g : Test S ar s L c a t) :
    Cap U (scale r c.A)
      (fun i => packed (f i) c - (p i).G.rank ((f i).weave.v c)) 0 := by
  have add (e : Pair c.G) := b.emit g e.mates.mem
  refine (Cap.sum_zero add).of_le scale_pos ?_
  exact b.live.mono fun _ h => sub_le_iff_le_add'.mpr (h.slack g.fits)

end Batch
end
end OAI.NumberTheory.Langlands.LatticeModifications.Soot
