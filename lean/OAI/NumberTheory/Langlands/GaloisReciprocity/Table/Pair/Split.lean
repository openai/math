module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Pair.Threshold
import Mathlib.Tactic.Linarith

/-!
# Splitting optimizers at an event

Against a low cut which itself splits at a high event, the optimization
problem over high cuts can be split into two. In particular optimizers
must optimize also for the 'yes' part. Both extremal optimizers split.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Pair

variable {L W : Type} [CompleteLattice L] [Ranked L] [CompleteLattice W] [Ranked W]

variable {p : Pair L W} {e : Event L} {x : L}

lemma inf_gain_add (h : (e.map p.hi).Splits (p.lo x)) (s : ℝ) :
    p.gain x s ⊤ + p.gain x s ⊥ = p.gain x s e.yes + p.gain x s e.no := by
  have ha := rk_sup_add_rk_inf e.yes e.no
  rw [e.both.sup_eq_top, e.both.inf_eq_bot] at ha
  have hb := rk_sup_add_rk_inf (p.lo x ⊓ p.hi e.yes) (p.lo x ⊓ p.hi e.no)
  change p.lo x ⊓ p.hi e.yes ⊔ p.lo x ⊓ p.hi e.no = _ at h
  rw [h, inf_inf_inf_comm, ← map_inf p.hi, e.both.inf_eq_bot, map_bot, inf_bot_eq] at hb
  unfold gain
  rw [map_top, map_bot, inf_top_eq, inf_bot_eq]
  linarith only [hb, congrArg (s * ·) ha]

/-- Swap in the yes part from another cut, grading the rest. -/
lemma swap_gain (h : (e.map p.hi).Splits (p.lo x)) (s : ℝ) (y z : L) :
    p.gain x s y + p.gain x s (z ⊓ e.yes) ≤
    p.gain x s ((z ⊓ e.yes) ⊔ eᶜ.proj y) + p.gain x s (y ⊓ e.yes) := by
  have ha := p.gain_sup_inf x s (z ⊓ e.yes) (eᶜ.proj y)
  have hd : Disjoint (z ⊓ e.yes) (eᶜ.proj y) :=
    e.both.disjoint.mono inf_le_right inf_le_right
  rw [hd.eq_bot] at ha
  have hb := p.gain_sup_inf x s (y ⊔ e.yes) e.no
  rw [sup_assoc, e.both.sup_eq_top, sup_top_eq] at hb
  change _ ≤ _ + p.gain x s (eᶜ.proj y) at hb
  linarith only [ha, hb, p.gain_sup_inf x s y e.yes, inf_gain_add h s]

lemma inf_optim (h : (e.map p.hi).Splits (p.lo x)) {s : ℝ} {a b y z : L}
    (ha : e.Splits a) (hb : e.Splits b) (hy : y ∈ Set.Icc a b)
    (hw : ∀ t ∈ Set.Icc a b, p.gain x s t ≤ p.gain x s y)
    (hz : z ∈ Set.Icc a b) :
    p.gain x s (z ⊓ e.yes) ≤ p.gain x s (y ⊓ e.yes) := by
  have hm : (z ⊓ e.yes) ⊔ eᶜ.proj y ∈ Set.Icc a b := by
    constructor
    · calc
        _ = (a ⊓ e.yes) ⊔ eᶜ.proj a := by rw [ha.compl.proj_eq]; exact ha.symm
        _ ≤ _ := sup_le_sup (inf_le_inf hz.1 le_rfl) (eᶜ.proj_mono hy.1)
    · exact sup_le (inf_le_left.trans hz.2) ((eᶜ.proj_mono hy.2).trans hb.compl.proj_le)
  exact le_of_add_le_add_left ((swap_gain h s y z).trans
    (add_le_add (hw _ hm) le_rfl))

lemma Wins.grade (h : (e.map p.hi).Splits (p.lo x)) {s : ℝ} {y : L}
    (hy : p.Wins x s y) : p.Wins x s ((y ⊓ e.yes) ⊔ eᶜ.proj y) :=
  fun z => (hy z).trans (le_of_add_le_add_right (swap_gain h s y y))

namespace Optimal

variable [RankCC L] (k : p.Optimal)
include k

lemma splits_small (h : (e.map p.hi).Splits (p.lo x)) (s) :
    e.Splits (p.small x s) := by
  rw [Event.splits_iff, Event.proj_le]
  exact (((k.small x s).2.grade h).small_le).trans (sup_le_sup le_rfl inf_le_right)

lemma splits_big (h : (e.map p.hi).Splits (p.lo x)) (s) :
    e.Splits (p.big x s) := by
  rw [Event.splits_iff]
  exact le_trans le_sup_right (((k.big x s).2.grade (e := eᶜ) h.compl).le_big)

lemma splits_hull (h : (e.map p.hi).Splits (p.lo x)) :
    e.Splits (p.hull x) := k.splits_small h 0

lemma splits_core (h : (e.map p.hi).Splits (p.lo x)) :
    e.Splits (p.core x) := k.splits_big h 1

/-- Extension from a low cut to its hull also on each split piece. -/
lemma extend (h : (e.map p.hi).Splits (p.lo x)) {y : L}
    (hxy : p.lo x ⊓ p.hi e.yes ≤ p.hi y) :
    p.hull x ⊓ e.yes ≤ y := by
  rw [← (k.splits_hull h).proj_eq, Event.proj_le, k.hull_le, map_sup, map_inf]
  exact Event.proj_le.mp (h.proj_eq.trans_le hxy)

end Optimal
end Pair

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
