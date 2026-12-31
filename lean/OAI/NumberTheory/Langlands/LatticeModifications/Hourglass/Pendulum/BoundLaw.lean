module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Bound
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Hourglass: comparison via the common average

This is the last (numerical) step of the finite-year comparison. We start at the resulting estimates
`Tracks`. We compare each paid cost with a common benchmark: the
average of costs for the intermediate positions, each normalized by
its own unit.

Let `U` be total weight of the source packet and `V` the total for
the target packet. Use `C = U * (cap+1)`, bounding normalized source
sizes. Besides the error terms visible directly in `Tracks`, we must
allow for:

* a diameter bound `U * (2*ε)` for such sizes, from the common volume
  profile;
* rounding multiplicities down (costing `C*ε` in the normalized
  comparisons, by speed separation);
* payment normalization (also costing `C*ε`).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum

variable {cap ε r s : ℝ} {ι : Type} [Fintype ι] {P : Loads cap ι} {n : ℕ}

private lemma total_nonneg (P : Loads cap ι) : 0 ≤ P.total :=
  Finset.sum_nonneg (fun i _ => P.okay i)

private lemma size_le {a : ℝ} (ha : Loaded P ε r a) (he : ε ≤ 1) (hr : 0 < r) :
    a ≤ (P.total * (cap + 1)) * r := by
  obtain ⟨v, hv, rfl⟩ := ha
  apply (div_le_iff₀ hr).mp
  rw [Finset.sum_div, Loads.total, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (P.okay i)
  linear_combination (abs_sub_le_iff.mp (hv i)).1 + P.bound i + he

private lemma diameter {a b : ℝ} (ha : Loaded P ε r a) (hb : Loaded P ε s b) :
    a / r - b / s ≤ P.total * (2 * ε) := by
  obtain ⟨v, hv, rfl⟩ := ha
  obtain ⟨w, hw, rfl⟩ := hb
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, Loads.total, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_div_assoc, mul_div_assoc (P.wt i), ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (P.okay i)
  linear_combination (abs_sub_le_iff.mp (hv i)).1 + (abs_sub_le_iff.mp (hw i)).2

private def benchmark (t f : Fin n → ℝ) : ℝ :=
  ∑ j, f j / (n * t j)

private def rounded (r : ℝ) (t f : Fin n → ℝ) : ℝ :=
  ∑ j, (⌊r / (n * t j)⌋₊ : ℝ) * f j

private lemma lower (hn : 0 < n) {t f : Fin n → ℝ} {b : ℝ} (h : ∀ j, b ≤ f j / t j) :
    b ≤ benchmark t f := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    b = ∑ _j : Fin n, b / n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hn'.ne']
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [div_mul_eq_div_div_swap]
      exact div_le_div_of_nonneg_right (h j) hn'.le

private lemma floor_bound {q x : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) :
    0 ≤ q * x - (⌊q⌋₊ : ℝ) * x ∧ q * x - (⌊q⌋₊ : ℝ) * x ≤ x := by
  rw [← sub_mul]
  refine ⟨mul_nonneg (sub_nonneg.mpr (Nat.floor_le hq)) hx, ?_⟩
  exact mul_le_of_le_one_left hx (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one q).le)

private lemma rounding {t : Fin n → ℝ} (ht : ∀ j, 0 < t j) (hr : 0 < r)
    (small : (∑ j, t j) ≤ ε * r) {C : ℝ} (hC : 0 ≤ C)
    (f : Fin n → ℝ) (h : ∀ j, 0 ≤ f j) (hf : ∀ j, f j ≤ C * t j) :
    0 ≤ r * benchmark t f - rounded r t f ∧
    r * benchmark t f - rounded r t f ≤ C * (ε * r) := by
  have pos j := div_nonneg hr.le (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (ht j).le)
  rw [benchmark, rounded, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [← mul_div_assoc, mul_div_right_comm r]
  refine ⟨Finset.sum_nonneg (fun j _ => (floor_bound (pos j) (h j)).1), ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left small hC)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (floor_bound (pos j) (h j)).2.trans (hf j)

-- Combine at one end, with the following notation:
-- (x,a) = endpoint cost and size, (w,b) = wide version;
-- (z,c) = cost and size at actual integer multiplicities;
-- K and A are the benchmark normalized cost and size.
private lemma estimate {x a w b z c K A U V C p : ℝ}
    (he : 0 < ε) (hr : 0 < r)
    (x₀ : 0 ≤ x) (hx : x ≤ C * r)
    (tx : Tracks x w a b (U * (ε * r)) (V * (ε * r)))
    (tz : Tracks z w c b (U * (ε * r)) (V * (ε * r)))
    (d : b / r - a / r ≤ U * (2 * ε)) (d' : b / r - A ≤ U * (2 * ε))
    (rc : r * A - c ≤ C * (ε * r))
    (rz : 0 ≤ r * K - z ∧ r * K - z ≤ C * (ε * r))
    (hp : |p * r - 1| ≤ ε) :
    |p * x - K| ≤ (3 * U + V + 2 * C) * ε := by
  rw [← sub_div, div_le_iff₀ hr] at d
  rw [sub_le_iff_le_add, div_le_iff₀ hr] at d'
  rw [abs_sub_le_iff] at hp ⊢
  constructor
  · apply le_of_mul_le_mul_right _ hr
    -- x-w estimate; w-z estimate incurs b-c, so pay for size rounding
    linear_combination x * hp.1 + ε * hx + tx.1 + tz.2 + d' + rc + rz.1
  · apply le_of_mul_le_mul_right _ hr
    -- opposite direction incurs b-a; pay for cost rounding
    linear_combination x * hp.2 + ε * hx + tx.2 + tz.1 + d + rz.2

private lemma one_end (hc : 1 ≤ cap) (he : 0 < ε) (he' : ε ≤ 1) {V p : ℝ}
    (hn : 0 < n) {t : Fin n → ℝ} (ht : ∀ j, 0 < t j) {L : ∀ j, Fare P ε (t j)}
    {x : Fare P ε r} (hx : PathCase V t L x)
    (pin : |p * r - 1| ≤ ε) :
    |p * x.cost - benchmark t (fun j => (L j).cost)| ≤
      (3 * P.total + V + 2 * (P.total * (cap + 1))) * ε := by
  obtain ⟨hr, small, w, tx, tz⟩ := hx
  have hcap := zero_le_one.trans hc
  have hC := mul_nonneg (total_nonneg P) (add_nonneg hcap zero_le_one)
  have ub j := size_le (L j).size_loaded he' (ht j)
  refine estimate (A := benchmark t (fun j => (L j).size)) he hr x.pos
    (x.le.trans (size_le x.size_loaded he' hr)) tx tz
    (diameter w.size_loaded x.size_loaded) ?_ ?_ ?_ pin
  · apply sub_le_comm.mpr
    exact lower hn fun j => sub_le_comm.mp (diameter w.size_loaded (L j).size_loaded)
  · exact (rounding ht hr small hC _ (fun j => (L j).pos.trans (L j).le) ub).2
  · exact rounding ht hr small hC _ (fun j => (L j).pos) (fun j => (L j).le.trans (ub j))

private lemma both_ends {x y K U V : ℝ} (hc : 0 ≤ cap) (he : 0 < ε)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hx : |x - K| ≤ (3 * U + V + 2 * (U * (cap + 1))) * ε)
    (hy : |y - K| ≤ (3 * U + V + 2 * (U * (cap + 1))) * ε) :
    |x - y| ≤ 100 * ε * (cap + 1) * (U + V) := by
  refine (abs_sub_le x K y).trans ?_
  rw [abs_sub_comm K]
  apply (add_le_add hx hy).trans
  -- collect the remaining nonnegative terms
  linear_combination (ε * (90 + 96 * cap)) * hu + (ε * (98 + 100 * cap)) * hv

public theorem boundLaw : BoundLaw where
  bill := by
    intro cap hc ε _he he' ι _ P a r p ra hr hp pin
    have hcap := zero_le_one.trans hc
    have hwt := total_nonneg P
    have pr := (abs_sub_le_iff.mp pin).1.trans he'
    linear_combination
      p * (size_le ra he' hr) + (P.total * (cap + 1)) * pr
  bound := by
    intro cap hc ε he he' ι _ P V hend n hn t ht L r s p q x y hx hy _hp _hq pr qs
    exact both_ends (zero_le_one.trans hc) he (total_nonneg _) hend
      (one_end hc he he' hn ht hx pr) (one_end hc he he' hn ht hy qs)

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum
