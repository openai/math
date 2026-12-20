module

public import OAI.NumberTheory.ShaAV.Metric.API
public import OAI.NumberTheory.ShaAV.MX.Eval.Pole

/-!
# Local budgets for the proximity term

Degree-contributing constants split into:

* a slack contribution depending only on the fixed variety and the prime;
* a proximity term from using the pole hyperplane, depending also on the
  evaluation center and the level.

We call an admissible multiplicative cost for the second part a budget.
It is a number `D ≥ 1`. At level `l`, evaluation on the fiber above `y`,
we aim for local bounds with log cost per degree

  (l+1) * log s + log D

where `s` is a sufficiently large slack, and `D` is any budget for `y`.
The budget inequality is normalized to allow `D = 1` above the origin.

To apply globally we will use an explicit budget (`proximity`) measuring
the reciprocal canonical norm of the denominator: this makes its average
log over all places directly computable.
-/

@[expose] public section
noncomputable section

namespace SAV.MX

open OAI.NumberTheory.RankCircuits EC

/-- Basic multiplicative slack. Among other things absorbs the archimedean
loss from summing over coordinates. -/
def baseSlack (X : AV) : Slack :=
  Slack.arch (2 * Fintype.card X.ι + 2) * X.slack

/-- A budget for the pole contribution at a point (downstairs). -/
structure Budget (X : AV) (b : X.ι → ℂ) (y : X) (w : World) (D : ℝ) : Prop where
  one : 1 ≤ D
  cover : X.size w y ≤ X.slack w * D * w.v (b ⬝ᵥ X.coord y)

/-- The local growth rate per degree. -/
def evalRate (s : Slack) (l : ℕ) (w : World) (D : ℝ) : ℝ :=
  s w ^ (l + 1) * D

lemma le_evalRate (s : Slack) (l : ℕ) (w : World) {D : ℝ} (hD : 1 ≤ D) :
    s w ≤ evalRate s l w D :=
  le_trans (le_self_pow₀ (s.one_le w) (Nat.succ_ne_zero l))
    (le_mul_of_one_le_right (pow_nonneg (s.nonneg w) _) hD)

lemma one_le_evalRate (s : Slack) (l : ℕ) (w : World) {D : ℝ} (hD : 1 ≤ D) :
    1 ≤ evalRate s l w D :=
  (s.one_le w).trans (le_evalRate s l w hD)

variable (X : AV)

def proximity (b : X.ι → ℂ) (y : X) (w : World) : ℝ :=
  baseSlack X w ^ 3 / (X.weight w y * w.v (b ⬝ᵥ X.coord y))

lemma slack_le_base (w : World) : X.slack w ≤ baseSlack X w := by
  rw [baseSlack, Slack.mul_apply, Slack.arch_apply]
  mist only

lemma loss_le_base (w : World) {r : ℝ} (hr : r ≤ 2 * Fintype.card X.ι + 2) :
    w.loss r * X.slack w ≤ baseSlack X w := by
  rw [baseSlack, Slack.mul_apply, Slack.arch_apply]
  apply mul_le_mul_of_nonneg_right _ (X.slack.nonneg w)
  mist only [hr]

lemma loss_le_base' (w : World) {r : ℝ} (hr : r ≤ 2 * Fintype.card X.ι + 2) :
    w.loss r ≤ baseSlack X w := by
  mist only [loss_le_base X w hr]

lemma two_le_base (w : World) : w.loss 2 ≤ baseSlack X w := by
  apply loss_le_base'
  mist only

lemma card_le_base (w : World) :
    w.loss (Fintype.card X.ι) ≤ baseSlack X w := by
  apply loss_le_base'
  mist only

variable {X} {K : OAI.NumberTheory.ShaFiniteness.Amb} {b : X.ι → ℂ} {y : X} {w : World} {D : ℝ}

lemma budget_one (h : X.size w y ≤ w.v (b ⬝ᵥ X.coord y)) :
    Budget X b y w 1 :=
  ⟨le_rfl, by mist only [h]⟩

lemma Budget.ne (h : Budget X b y w D) :
    b ⬝ᵥ X.coord y ≠ 0 := by
  mist +canonProp only [h.cover]

lemma Budget.pos (h : Budget X b y w D) : 0 < D :=
  zero_lt_one.trans_le h.one

variable [MetricKit] [X.Standard] [X.Algebraic]

lemma size_zero_le (X : AV) [X.Standard] [X.Algebraic] (w : World) :
    X.size w 0 ≤ X.slack w := by
  simpa only [X.weight_zero, one_mul] using X.weight_upper w 0

lemma Pole.bound_base (h : Pole X K b) (w : World) (i) :
    w.v (b i) ≤ baseSlack X w := by
  refine (h.bound w i).trans ((mul_le_mul_of_nonneg_left (size_zero_le X w)
    (by mist only)).trans (loss_le_base X w (by mist only)))

lemma Pole.bound_dot (h : Pole X K b) (w : World) (y : X) :
    w.v (b ⬝ᵥ X.coord y) ≤ baseSlack X w ^ 2 * X.size w y := by
  refine (w.v_sum _ _ (r := baseSlack X w * X.size w y) (by mist only) ?_).trans ?_
  · intro i _
    mist only [h.bound_base w i]
  · rw [Finset.card_univ]
    mist only [card_le_base X w]

lemma Pole.budget_zero (h : Pole X K b) (w : World) :
    Budget X b 0 w 1 := by
  refine ⟨le_rfl, ?_⟩
  simpa only [h.zero, map_one, mul_one] using size_zero_le X w

lemma Pole.budget_proximity (h : Pole X K b) (hy : b ⬝ᵥ X.coord y ≠ 0) (w : World) :
    Budget X b y w (proximity X b y w) := by
  constructor
  · mist +canonProp only [hy, h.bound_dot w y, X.weight_upper w y, slack_le_base X w]
      unfold [proximity]
  · mist +canonProp only [hy, X.weight_upper w y] unfold [proximity]

end SAV.MX
