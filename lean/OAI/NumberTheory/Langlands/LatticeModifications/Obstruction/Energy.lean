module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Gross
public import OAI.NumberTheory.Langlands.ScoreDegree
public import OAI.NumberTheory.Langlands.PairD1
public import OAI.NumberTheory.Langlands.Majorant
public import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Energy of regular degrees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {d : L → ℝ} {F X Y : Score L} {c k : ℝ}

lemma regular_bonus (hk : 0 ≤ k) (h : F.InRange (-k) k) :
    Regular (bonus F) k where
  nonneg := hk
  bot := F.pair_ind_bot
  supermod := Score.supermodular_pair_ind h.l2.l1
  lip x y := (le_abs_self _).trans (Score.abs_pair_ind_sub_le_range hk h x y)

namespace Regular

open Probability.Langlands

lemma mean (h : Regular d c) : (slope d).mean = d ⊤ := by
  rw [slope,Degree.mean_hn,Degree.total,h.asDegree_apply,EReal.toReal_coe]

lemma le_pair (h : Regular d c) (hx : X.L2) :
    gross d X ≤ (slope d).npair X := by
  refine div_le_div_of_nonneg_right ?_ (rk_nonneg _)
  refine (h.ticket hx.l1).le (ticket_pair h.bounded.l2 hx) h.mean.symm (fun t => ?_)
  have w := (asDegree d).le_pair_hn (X.ge t)
  rw [h.asDegree_apply, EReal.coe_le_coe_iff] at w
  exact w

lemma gross_slope (h : Regular d c) :
    gross d (slope d) = (slope d).npair (slope d) := by
  apply congrArg (· / _)
  refine (h.ticket h.bounded.l2.l1).eq (ticket_pair h.bounded.l2 h.bounded.l2) h.mean.symm
    (fun t => ?_)

  rw [Score.pair_ind_ge h.bounded.l2.l1]
  have e : callPayoff (slope d).law t = _ :=
    ((asDegree d).profit_eq_callPayoff t).symm.trans (h.profit_eq t)
  rw [e]
  ring

lemma earn_slope (h : Regular d c) :
    earn d 0 (slope d) = (slope d).nd2 0 ^ 2 / 2 := by
  rw [earn,h.gross_slope,Score.nd2_zero_sq]
  ring

lemma gap_zero (h : Regular d c) (hx : X.L2) :
    earn d 0 X + (slope d).nd2 X ^ 2 / 2 ≤ (slope d).nd2 0 ^ 2 / 2 := by
  rw [earn,Score.nd2_zero_sq,Score.nd2_zero_sq,Score.nd2_sq h.bounded.l2 hx]
  linarith only [h.le_pair hx]

lemma tilted (h : Regular d c) (hk : 0 ≤ k) (hf : F.InRange (-k) k) :
    Regular (tilt d F) (c+k) :=
  h.add (regular_bonus hk hf)

lemma tilt_reg (h : Regular d c) (hf : F.Bounded) :
    ∃ k, Regular (tilt d F) k := by
  obtain ⟨k,p,w⟩ := hf.exists_inRange
  exact ⟨_,h.tilted p w⟩

lemma bounded_plan (h : Regular d c) (hf : F.Bounded) :
    (plan d F).Bounded :=
  (h.tilt_reg hf).choose_spec.bounded

lemma earn_tilt (h : Regular d c) (hf : F.Bounded) (hx : X.L2) :
    earn (tilt d F) 0 X = earn d F X + F.nd2 0 ^ 2 / 2 := by
  obtain ⟨k,p,w⟩ := hf.exists_inRange

  unfold earn tilt
  rw [h.gross_add (regular_bonus p w) hx.l1, gross_bonus hf.l2 hx,
    Score.nd2_zero_sq,Score.nd2_zero_sq,Score.nd2_comm X F, Score.nd2_sq hf.l2 hx]
  ring

lemma best_eq (h : Regular d c) (hf : F.Bounded) :
    best d F = (plan d F).nd2 0 ^ 2 / 2 - F.nd2 0 ^ 2 / 2 := by
  rw [best,eq_sub_iff_add_eq,← h.earn_tilt hf (h.bounded_plan hf).l2]
  exact (h.tilt_reg hf).choose_spec.earn_slope

lemma gap (h : Regular d c) (hf : F.Bounded) (hx : X.L2) :
    earn d F X + (plan d F).nd2 X ^ 2 / 2 ≤ best d F := by
  rw [h.best_eq hf,le_sub_iff_add_le, add_right_comm, ← h.earn_tilt hf hx]
  exact (h.tilt_reg hf).choose_spec.gap_zero hx

lemma earn_le (h : Regular d c) (hf : F.Bounded) (hx : X.L2) :
    earn d F X ≤ best d F :=
  (le_add_of_nonneg_right (by positivity)).trans (h.gap hf hx)

lemma gap₂ (h : Regular d c) (hf : F.Bounded) (hx : X.L2) (hy : Y.L2) :
    earn d F X + earn d F Y + X.nd2 Y ^ 2 / 4 ≤ 2 * best d F := by
  have e := Score.nd2_triangle hx (h.bounded_plan hf).l2 hy
  rw [X.nd2_comm (plan d F)] at e
  linarith only [pow_le_pow_left₀ (X.nd2_nonneg _) e 2,
    sq_nonneg ((plan d F).nd2 X - (plan d F).nd2 Y),h.gap hf hx,h.gap hf hy]

end Regular
end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
