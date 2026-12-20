module

public import OAI.NumberTheory.ShaAV.MX.Eval.Kit
public import OAI.NumberTheory.ShaAV.MX.Eval.PacketBasic
public import OAI.NumberTheory.ShaAV.MX.Eval.LocalSum
public import OAI.NumberTheory.ShaAV.MX.Eval.RateSum
public import OAI.NumberTheory.ShaAV.Metric.Height
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Slope bounds for path matrices

Costs in this file are local and logarithmic, prior to summing over places.
For a coefficient of probe degree `k` they consist of:

* The cost from the matrix of coefficients in the atom expansion of our
  columns.
* A slope contribution charged `m + n + k` times.

The slope depends on the pole, center and level, but not on the columns or
even their degree. It also depends on the choice of slack, which for axis
tests is independent of the path.
-/

@[expose] public section
noncomputable section

namespace SAV.MX

open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.ShaFiniteness Real Classical

variable [NNData]

def evalConst (X : AV) : ℝ :=
  rateConst X (evalSlack X) X.e

lemma evalConst_nonneg (X : AV) : 0 ≤ evalConst X :=
  rateConst_nonneg ..

def evalSlope (X : AV) (b : X.ι → ℂ) (l : ℕ) (s : Slack)
    (x : X) (w : World) : ℝ :=
  ((X.e : ℝ) + 4) * log (evalRate s l w (proximity X b ((2 ^ l : ℕ) • x) w))

def axisSlope (X : AV) (b : X.ι → ℂ) (l : ℕ) : World → ℝ :=
  evalSlope X b l (evalSlack X) 0

variable [MetricKit] {X : AV} [X.Standard] [X.Algebraic]
variable {K : Amb} {b : X.ι → ℂ} {l : ℕ} {x : X}

lemma Pole.slope_nonneg (h : Pole X K b)
    (hb : b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x) ≠ 0)
    (s : Slack) (w : World) :
    0 ≤ evalSlope X b l s x w :=
  mul_nonneg (by positivity) (log_nonneg (one_le_evalRate s l w (h.budget_proximity hb w).one))

lemma Pole.slope_asum [NumberField K] (h : Pole X K b)
    (hx : X.Rat alg x)
    (hb : b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x) ≠ 0)
    (s : Slack) :
    WFinite (evalSlope X b l s x) ∧
    asum (evalSlope X b l s x) ≤ rateConst X s X.e * (l + 1 + 4 ^ l * X.height x) := by
  have hy := X.defined_alg.rat_nsmul (2 ^ l) hx
  have he : X.height ((2 ^ l : ℕ) • x) = 4 ^ l * X.height x := by
    rw [X.height_nsmul _ hx, Nat.cast_pow, Nat.cast_ofNat, pow_right_comm]
    norm_num
  rw [← he]
  refine evalRate_asum hb ?_ (X.wFinite_log_weight hy) (X.height_nonneg hy) s l X.e
  exact alg.sum_mem fun i _ => alg.mul_mem ((le_alg K) (h.mem i)) (hy i)

variable {ι κ : Type} {g : ι → X} {m n N : ℕ} {s : Slack} {t : X.Arc Unit}

lemma Pole.slope_bound (h : Pole X K b)
    (hs : baseSlack X ≤ s) (ht : AtomBound X s t)
    (hg : ∀ i, (2 ^ l : ℕ) • g i = 0)
    (hb : b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x) ≠ 0)
    (hm : 4 ^ l * m ≤ m+n) (hN : N ≤ X.e * (m+n))
    (w : World) {r : ℝ} {A : Matrix (Atom X l m n) κ ℂ}
    (hA : ∀ a c, w.v (A a c) ≤ exp r) (i c k) :
    w.v (PowerSeries.coeff k (pathEval X b l (m+n) N g x t (columns X A) i c)) ≤
      exp (r + ((m : ℝ) + n + k) * evalSlope X b l s x w) := by
  change w.v (MvPowerSeries.coeff (Finsupp.single () k) _) ≤ _
  rw [pathEval_apply, coeff_pathPacket_columns]
  have hp := h.budget_proximity hb w
  refine atom_sum_le ((hs w).trans (le_evalRate s l w hp.one)) hm
    ((Taylor.degree_le_weight X.wt_pos _).trans (i.2.property.trans hN)) ?_
  intro a
  rw [map_mul]
  apply mul_le_mul (hA a c) _ (w.v.nonneg _) (exp_pos _).le
  have he := ht h (x := g i.1 + x)
    (show Budget _ _ _ _ _ from by rw [smul_add, hg, zero_add]; exact hp)
    a i.2.val (Finsupp.single () k)
  simpa using he

end SAV.MX
