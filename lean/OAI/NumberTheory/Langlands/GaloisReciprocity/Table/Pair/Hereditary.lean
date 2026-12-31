module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Pair.Split
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Couple.Area
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Tactic.Linarith

/-!
# Support lemma core

Suppose an event commutes between the positions. Restrict to an interval
with horizontal event-split endpoints. Two profit curves on this interval:

* `f(s)`: profit against the low event.
* `g(s)`: same, but taking the yes part of each candidate (high event).

A horizontal optimizer of the first also optimizes the second, by swapping
pieces. Further, on such a cut y, the rank of the yes part of y equals the
rank of intersection against the low event. This says the two curves are
coupled (`Couple`).

When we cut an interval into two, the profits for `f` can only improve by
supermodularity. But they can't strictly improve by area rigidity. Thus
every global optimizer also optimizes on the pieces.

We deduce that hulls are *hereditary* for these events.
This simplifies P3 of P8.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Pair

variable {L W : Type} [CompleteLattice L] [Ranked L] [CompleteLattice W] [Ranked W]

/-- The event commutes across the pair. -/
def Good (p : Pair L W) (e : Event L) : Prop := (e.map p.hi).Comm (e.map p.lo)

lemma Good.compl {p : Pair L W} {e : Event L} (h : p.Good e) : p.Good eᶜ :=
  h.compl_left.compl_right

end Pair
end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
end

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Pair

noncomputable section

variable {L W : Type} [CompleteLattice L] [Ranked L] [CompleteLattice W] [Ranked W]

/-- Coupled profits on an interval. -/
private structure Profits (p : Pair L W) (e : Event L) (a b : L) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  couple : Couple f g
  one : f 1 = p.gain e.yes 1 a
  start : g 0 = p.gain e.yes 0 (b ⊓ e.yes)
  finish : g 1 = p.gain e.yes 1 (a ⊓ e.yes)
  bound : ∀ s {y}, y ∈ Set.Icc a b → p.gain e.yes s y ≤ f s
  achieve : ∀ s, ∃ y ∈ Set.Icc a b, p.gain e.yes s y = f s

variable {p : Pair L W} {e : Event L}

private lemma exists_profits (k : p.Optimal) (h : p.Good e)
    {a b : L} (ha : p.Flat a) (hb : p.Flat b)
    (sa : e.Splits a) (sb : e.Splits b) (hab : a ≤ b) :
    Nonempty (Profits p e a b) := by
  choose y hm hf hwin using k.interval ha hb hab e.yes
  have hyes (s) {z} (hz : z ∈ Set.Icc a b) :=
    inf_optim (x := e.yes) h.1 sa sb (hm s) (hwin s) hz
  have ma := Set.left_mem_Icc.mpr hab
  have mb := Set.right_mem_Icc.mpr hab
  refine ⟨{
    f s := p.gain e.yes s (y s)
    g s := p.gain e.yes s (y s ⊓ e.yes)
    couple := ?_
    one := le_antisymm (p.gain_anti _ le_rfl (hm _).1) (hwin _ _ ma)
    start := le_antisymm (p.gain_mono _ le_rfl (inf_le_inf (hm _).2 le_rfl)) (hyes _ mb)
    finish := le_antisymm (p.gain_anti _ le_rfl (inf_le_inf (hm _).1 le_rfl)) (hyes _ ma)
    bound := fun s _ hz => hwin s _ hz
    achieve := fun s => ⟨y s, hm s, rfl⟩
  }⟩
  intro s
  refine ⟨rk (y s), rk (y s ⊓ e.yes), _, ?_, rfl, ?_, fun t => hyes t (hm s)⟩
  · dsimp only [gain]
    rw [(hf s).inter, inf_comm]
  · intro t
    rw [inf_comm, ← (hf s).inter]
    exact hwin t _ (hm s)

private lemma Profits.point {x : L} (A : Profits p e x x) (s) :
    A.f s = p.gain e.yes s x := by
  obtain ⟨y, hy, he⟩ := A.achieve s
  rw [← he, le_antisymm hy.2 hy.1]

/-- Additivity forced by area rigidity. -/
private lemma Profits.split {x : L} (all : Profits p e ⊥ ⊤)
    (lower : Profits p e ⊥ x) (upper : Profits p e x ⊤) (point : Profits p e x x)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    all.f s + point.f s = lower.f s + upper.f s := by
  refine (all.couple.add point.couple).rigidity (lower.couple.add upper.couple)
    ?_ ?_ ?_ ?_ hs.1.le hs.2.le
  · intro t

    obtain ⟨y, _, hy⟩ := all.achieve t
    rw [← hy, point.point]
    apply (p.gain_sup_inf e.yes t y x).trans
    rw [add_comm]
    exact add_le_add (lower.bound t ⟨bot_le, inf_le_right⟩)
      (upper.bound t ⟨le_sup_right, le_top⟩)
  · simp only [Profits.one]
  · simpa only [Profits.start] using add_comm _ _
  · simp only [Profits.finish]

/-- A global optimizer also optimizes after cutting. -/
private lemma Wins.cut (k : p.Optimal) (h : p.Good e) {x : L}
    (hx : p.Flat x) (sx : e.Splits x) {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    {y : L} (hy : p.Wins e.yes s y) :
    (∀ z ≤ x, p.gain e.yes s z ≤ p.gain e.yes s (y ⊓ x)) ∧
    (∀ z ≥ x, p.gain e.yes s z ≤ p.gain e.yes s (y ⊔ x)) := by
  obtain ⟨all⟩ := exists_profits k h p.flat_bot p.flat_top e.splits_bot e.splits_top bot_le

  obtain ⟨lower⟩ := exists_profits k h p.flat_bot hx e.splits_bot sx bot_le
  obtain ⟨upper⟩ := exists_profits k h hx p.flat_top sx e.splits_top le_top
  obtain ⟨point⟩ := exists_profits k h hx hx sx sx le_rfl
  have he : lower.f s + upper.f s ≤ p.gain e.yes s (y ⊔ x) + p.gain e.yes s (y ⊓ x) := by
    obtain ⟨w, _, hw⟩ := all.achieve s
    rw [← all.split lower upper point hs, point.point, ← hw]
    exact (add_le_add (hy w) le_rfl).trans (p.gain_sup_inf e.yes s y x)
  constructor
  · intro z hz
    apply (lower.bound s ⟨bot_le, hz⟩).trans
    linarith only [upper.bound s (y := y ⊔ x) ⟨le_sup_right, le_top⟩, he]
  · intro z hz
    apply (upper.bound s ⟨hz, le_top⟩).trans
    linarith only [lower.bound s (y := y ⊓ x) ⟨bot_le, inf_le_right⟩, he]

namespace Optimal

variable [RankCC L] {x : L}
open scoped RankMetric

/-- Heredity of least hulls for event-commuting horizontal cuts. -/
public lemma hull_inf (k : p.Optimal) (h : p.Good e) (hx : p.Flat x) (sx : e.Splits x) :
    p.hull (e.yes ⊓ x) = p.hull e.yes ⊓ x := by
  let := Ranked.metricSpace L
  let c := p.hull (e.yes ⊓ x)
  have hc : p.lo e.yes ⊓ p.hi x ≤ p.hi c := by
    rw [← hx, ← map_inf]
    exact k.hull_contains _
  apply le_antisymm
  · exact le_inf (k.hull_mono inf_le_left) ((k.hull_le_flat hx).mpr inf_le_right)
  refine (k.small_induct zero_lt_one (fun y => y ⊓ x ≤ c)
    (isClosed_le (continuous_id.inf continuous_const) continuous_const) ?_).2
  intro s hs y hy
  let z := y ⊓ x
  change z ≤ c
  have hz : z ≤ x := inf_le_right
  have hw := (hy.cut k h hx sx hs).1 (z ⊓ c) (inf_le_left.trans hz)
  change _ ≤ p.gain e.yes s z at hw
  -- Intersecting with c doesn't change the bonus part.
  have hzc : p.lo e.yes ⊓ p.hi z ≤ p.hi c :=
    (inf_le_inf le_rfl (p.hi_mono hz)).trans hc
  rw [gain, gain, map_inf, ← inf_assoc, inf_eq_left.mpr hzc] at hw
  have hw' : rk z ≤ rk (z ⊓ c) :=
    (mul_le_mul_iff_right₀ hs.1).mp (by linarith only [hw])
  exact gap_nonpos.mp (sub_nonpos.mpr hw')

public lemma core_sup (k : p.Optimal) (h : p.Good e) (hx : p.Flat x) (sx : e.Splits x) :
    p.core (e.yes ⊔ x) = p.core e.yes ⊔ x := by
  let := Ranked.metricSpace L
  let c := p.core (e.yes ⊔ x)
  have hc : p.hi c ≤ p.hi x ⊔ p.lo e.yes := by
    rw [sup_comm, ← hx, ← map_sup]
    exact k.core_inside _
  refine le_antisymm ?_ (sup_le
    (k.le_core.mpr ((k.core_inside _).trans (p.lo_mono le_sup_left)))
    ((k.flat_le_core hx).mpr le_sup_right))
  refine (k.big_induct zero_lt_one (fun y => c ≤ y ⊔ x)
    (isClosed_le continuous_const (continuous_id.sup continuous_const)) ?_).2
  intro s hs y hy
  let z := y ⊔ x
  change c ≤ z
  have hz : x ≤ z := le_sup_right
  have hw := (hy.cut k h hx sx hs).2 (c ⊔ z) (hz.trans le_sup_right)
  change _ ≤ p.gain e.yes s z at hw
  have hcz : p.hi c ≤ p.hi z ⊔ p.lo e.yes :=
    hc.trans (sup_le_sup (p.hi_mono hz) le_rfl)
  rw [gain_sub _ _ _ 1, gain_sub _ _ z 1, gain_one, gain_one,
    gap_eq, map_sup, sup_assoc, sup_eq_right.mpr hcz, ← gap_eq] at hw
  have hw' : rk (c ⊔ z) ≤ rk z :=
    (mul_le_mul_iff_right₀ (sub_pos.mpr hs.2)).mp (by linarith only [hw])
  exact sup_eq_right.mp (eq_of_le_of_rk_ge le_sup_right hw').symm

/-- Least hull of an event's yes part is complementary to
greatest high subcut of its no part. -/
public lemma hull_isCompl (k : p.Optimal) (h : p.Good e) :
    IsCompl (p.hull e.yes) (p.core e.no) := by
  constructor
  · have hd : e.Splits (p.core e.no) := k.splits_core h.2
    rw [disjoint_iff, ← k.hull_inf h (k.core_flat _) hd]
    exact le_bot_iff.mp ((k.hull_le_flat p.flat_bot).mpr
      ((inf_le_inf le_rfl (k.core_le _)).trans e.both.inf_eq_bot.le))
  · have hd : eᶜ.Splits (p.hull e.yes) := (k.splits_hull h.1).compl
    change Codisjoint _ (p.core eᶜ.yes)
    rw [codisjoint_iff, sup_comm, ← k.core_sup h.compl (k.hull_flat _) hd]
    exact top_le_iff.mp ((k.flat_le_core p.flat_top).mpr
      (e.both.symm.sup_eq_top.ge.trans (sup_le_sup le_rfl (k.le_hull _))))

end Optimal

end

end Pair

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
