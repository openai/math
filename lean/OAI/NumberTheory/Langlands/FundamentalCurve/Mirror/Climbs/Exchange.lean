module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs
public import OAI.NumberTheory.Langlands.Degree.HNDefs
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.Degree.DegreeProfit
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# HN comparison from exchange

Under degree exchange along a map in a length category, using also rank
conservation, the optimizer cut on the domain lands in the optimizer cut
on the target (take greatest optimizer cuts). For cut-preserving maps on
scored objects the score degrees themselves satisfy exchange.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {X Y : C}

def Climbs (f : Mor X Y) (D : Degree (Sb X)) (E : Degree (Sb Y)) : Prop :=
  ∀ u v, D u + E v ≤ D (u ⊓ f.pull v) + E (f.push u ⊔ v)

namespace Climbs

variable {f : Mor X Y} {D : Degree (Sb X)} {E : Degree (Sb Y)}

theorem add {D' : Degree (Sb X)} {E' : Degree (Sb Y)}
    (h : Climbs f D E) (h' : Climbs f D' E') : Climbs f (D+D') (E+E') := by
  intro u v
  simp only [Degree.add_apply]
  rw [add_add_add_comm, add_add_add_comm (D (_ ⊓ _))]
  exact add_le_add (h u v) (h' u v)

theorem rank (f : Mor X Y) (u v) :
    rk u + rk v = rk (u ⊓ f.pull v) + rk (f.push u ⊔ v) := by
  have h := f.gap_gc u v
  unfold gap at h
  linarith only [h, rk_sup_add_rk_inf (f.push u) v]

/-- Intersection rank exchange when the reference cuts are preserved. -/
theorem meet {x y} (h : f.push x ≤ y) (u v) :
    rk (u ⊓ x) + rk (v ⊓ y) ≤
      rk ((u ⊓ f.pull v) ⊓ x) + rk ((f.push u ⊔ v) ⊓ y) := by
  rw [rank f]
  refine add_le_add (rk_mono (le_inf (le_inf ?_ ?_) ?_))
    (rk_mono (sup_le (le_inf ?_ ?_) ?_))
  · exact inf_le_left.trans inf_le_left
  · exact inf_le_right.trans (f.pull_mono inf_le_left)
  · exact inf_le_left.trans inf_le_right
  · exact (f.push_mono inf_le_left).trans le_sup_left
  · exact (f.push_mono inf_le_right).trans h
  · exact inf_le_inf_right _ le_sup_right

theorem net (h : Climbs f D E) (t : ℝ) (u v) :
    D.net t u + E.net t v ≤ D.net t (u ⊓ f.pull v) + E.net t (f.push u ⊔ v) := by
  simp only [Degree.net, sub_eq_add_neg, ← EReal.coe_neg]
  rw [add_add_add_comm, add_add_add_comm (D (_ ⊓ _))]
  apply add_le_add (h u v)
  simp only [← EReal.coe_add, ← neg_add, ← mul_add, rank f u v]
  exact le_rfl

variable [LengthComplete C]

theorem hn (h : Climbs f D E) (t : ℝ) :
    f.push (D.hn.ge t) ≤ E.hn.ge t := by
  have opt : E.IsOpt t (f.push (D.hn.ge t) ⊔ E.hn.ge t) := by
    refine le_antisymm (E.net_le_profit ..) ?_
    have a := h.net t (D.hn.ge t) (E.hn.ge t)
    rw [show D.net .. = _ from D.opt_hn_ge t, show E.net .. = _ from E.opt_hn_ge t] at a
    exact (EReal.addLECancellable_coe _).add_le_add_iff_left.mp
      (a.trans (add_le_add (D.net_le_profit ..) le_rfl))
  exact le_sup_left.trans opt.le_hn_ge

open MeasureTheory

theorem score {F : Score (Sb X)} {G : Score (Sb Y)}
    (hF : F.L1) (hG : G.L1) (h : ∀ t, f.push (F.ge t) ≤ G.ge t) :
    Climbs f F.degree G.degree := by
  intro u v
  rw [Score.degree_apply hF, Score.degree_apply hF,
    Score.degree_apply hG, Score.degree_apply hG,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  obtain ⟨i,e⟩ := Score.pair_ind_by_layer hF u
  obtain ⟨j,k⟩ := Score.pair_ind_by_layer hG v
  obtain ⟨i',e'⟩ := Score.pair_ind_by_layer hF (u ⊓ f.pull v)
  obtain ⟨j',k'⟩ := Score.pair_ind_by_layer hG (f.push u ⊔ v)
  rw [e,k,e',k', ← integral_add i j, ← integral_add i' j']
  apply integral_mono (i.add j) (i'.add j')
  intro t
  simp only [Pi.add_apply]
  split
  · linarith only [meet (h t) u v, rank f u v]
  · simp only [sub_zero]; exact meet (h t) u v
