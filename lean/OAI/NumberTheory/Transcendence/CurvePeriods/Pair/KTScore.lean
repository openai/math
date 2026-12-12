module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.KTArithmetic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# A moment-ratio score for the divisor clustering problem

We need only a subpower of log as error; the power in the score can stay
fixed (as large as needed for a given target bound).

For a squarefree product, consider its cloud of log-divisors. At each point
let c be the number of points within distance 1. Score the cloud by
the mean c under weights c^r, i.e. the ratio of moments of orders r+1 and r.
This score controls peak concentration, up to a low power of cloud size.

Appending a new prime adds a translated copy of the cloud. This:
* at least doubles the denominator;
* doubles the numerator, plus a gain from overlaps.

The gain is estimated here. In particular we bound the **sum of possible
positive increments** of score with reciprocal-prime weights. We'll later
use this as we process primes successively in an independent model.

This gives a variant approach to the divisor bound needed from
Koukoulopoulos–Tao; it does not attempt their finer estimates.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.KT

open Finset Real

/-! ## Score and its role -/

def location (u : Finset ℕ) : ℝ := ∑ p ∈ u, log p

def neighbors (s : Finset ℕ) (x : ℝ) :=
  {u ∈ s.powerset | |location u - x| ≤ 1}

abbrev count (s : Finset ℕ) (x : ℝ) : ℝ := #(neighbors s x)

def moment (s : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ u ∈ s.powerset, count s (location u) ^ r

/-- Ratio of (r+1)th to r-th moments of the local count. -/
public def score (r : ℕ) (s : Finset ℕ) : ℝ :=
  moment s (r+1) / moment s r

variable {s t u : Finset ℕ} {x y : ℝ}

lemma count_self (hu : u ∈ s.powerset) : 0 < count s (location u) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, by simp⟩⟩)

lemma count_le (s : Finset ℕ) (x : ℝ) : count s x ≤ 2 ^ #s := by
  exact_mod_cast show #(neighbors s x) ≤ 2 ^ #s from
    (card_filter_le ..).trans_eq (card_powerset ..)

lemma moment_pos (s : Finset ℕ) (r : ℕ) : 0 < moment s r :=
  sum_pos (fun _ hu => pow_pos (count_self hu) r) (powerset_nonempty _)

public theorem score_pos (r : ℕ) (s : Finset ℕ) : 0 < score r s :=
  div_pos (moment_pos ..) (moment_pos ..)

public theorem score_le (r : ℕ) (s : Finset ℕ) : score r s ≤ 2 ^ #s := by
  apply (div_le_iff₀ (moment_pos ..)).mpr
  unfold moment
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (count_le ..) (by positivity)

lemma score_mul (r : ℕ) (s : Finset ℕ) :
    score r s * moment s r = moment s (r+1) :=
  div_mul_cancel₀ _ (moment_pos ..).ne'

lemma tangent (hx : 0 < x) (hy : 0 ≤ y) (r : ℕ) :
    x ^ (r+1) + ↑(r+1) * (y * x ^ r - x ^ (r+1)) ≤ y ^ (r+1) := by
  have h := one_add_mul_sub_le_pow (show -1 ≤ y/x by
    exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (by positivity)) (r+1)
  rw [div_pow, le_div_iff₀ (pow_pos hx _)] at h
  rw [add_mul, one_mul, mul_assoc, sub_mul, one_mul, pow_succ' x, ← mul_assoc (y/x),
    div_mul_cancel₀ _ hx.ne'] at h
  simpa only [pow_succ' x] using h

lemma moment_bound (r : ℕ) (s : Finset ℕ) :
    moment s (r+1) ≤ 2 ^ #s * score r s ^ (r+1) := by
  have h := sum_le_sum (s := s.powerset)
    (fun u hu => tangent (count_self hu) (score_pos r s).le r)
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum,
    sum_const, nsmul_eq_mul, card_powerset] at h
  rw [← moment, ← moment, score_mul] at h
  simpa using h

lemma PrimeSet.loc (hs : PrimeSet s) (hu : u ∈ s.powerset) :
    location u = log (num u) :=
  (hs.sub (mem_powerset.mp hu)).log_num.symm

public theorem PrimeSet.delta_score (hs : PrimeSet s) (r : ℕ) :
    delta (num s) ^ (r+1) ≤ 2 ^ #s * score r s ^ (r+1) := by
  obtain ⟨x,hx⟩ := exists_delta (num s)
  rw [← hx]
  apply le_trans _ (moment_bound ..)
  by_cases h : (window (num s) x).Nonempty
  swap
  · simpa [not_nonempty_iff_eq_empty.mp h] using (moment_pos s (r+1)).le
  obtain ⟨d,hd⟩ := h
  obtain ⟨hd,dx⟩ := mem_filter.mp hd
  rw [hs.divisors_num] at hd
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
  apply le_trans _ (single_le_sum (by intros; positivity) hu)
  apply pow_le_pow_left₀ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card_of_surjOn num
  intro e he
  obtain ⟨he,ex⟩ := mem_filter.mp he
  rw [hs.divisors_num] at he
  obtain ⟨t,ht,rfl⟩ := mem_image.mp he
  refine ⟨t, mem_filter.mpr ⟨ht,?_⟩, rfl⟩
  rw [hs.loc hu, hs.loc ht, abs_le]
  constructor <;> linarith

/-! ## Overlap estimates -/

/-- Weighted overlaps with a translate of the cloud. We count cross pairs
with weight c^r at the first point. -/
def overlap (s : Finset ℕ) (r : ℕ) (y : ℝ) : ℝ :=
  ∑ u ∈ s.powerset, count s (location u)^r * count s (location u+y)

lemma overlap_nonneg (s : Finset ℕ) (r : ℕ) (y : ℝ) : 0 ≤ overlap s r y :=
  sum_nonneg fun _ _ => by positivity

/-- Charge the (r+1)-power of the number of points within 1 of x
to their own local weights. They can be split into two clusters. -/
lemma charge (s : Finset ℕ) (x : ℝ) (r : ℕ) :
    count s x ^ (r+1) ≤ 2^r * ∑ u ∈ neighbors s x, count s (location u)^r := by
  have cluster (C : Finset (Finset ℕ))
      (h : ∀ u ∈ C, C ⊆ neighbors s (location u)) :
      (#C:ℝ) ^ (r+1) ≤ ∑ u ∈ C, count s (location u)^r := by
    rw [pow_succ', ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun u hu => pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (card_le_card (h u hu))) _
  let p (u : Finset ℕ) := x ≤ location u
  rw [count, ← card_filter_add_card_filter_not p, Nat.cast_add,
    ← sum_filter_add_sum_filter_not (neighbors s x) p]
  refine (add_pow_le (by positivity) (by positivity) _).trans ?_
  rw [Nat.add_sub_cancel]
  refine mul_le_mul_of_nonneg_left (add_le_add (cluster _ ?_) (cluster _ ?_)) (by positivity)
  all_goals
    intro u hu t ht
    simp only [neighbors, mem_filter, abs_le, p] at hu ht ⊢
    exact ⟨ht.1.1, by linarith, by linarith⟩

lemma shifted (s : Finset ℕ) (r : ℕ) (y : ℝ) :
    ∑ u ∈ s.powerset, count s (location u+y)^(r+1) ≤ 2^r * overlap s r (-y) := by
  calc
    _ ≤ ∑ u ∈ s.powerset, 2^r *
        ∑ t ∈ neighbors s (location u+y), count s (location t)^r :=
      sum_le_sum fun _ _ => charge ..
    _ = 2^r * ∑ t ∈ s.powerset, ∑ _u ∈ neighbors s (location t + -y),
        count s (location t)^r := by
      rw [← mul_sum]
      refine congrArg _ (sum_comm' ?_)
      intro u t
      simp only [neighbors, mem_filter, abs_le]
      constructor
      · intro h; exact ⟨⟨h.1, by linarith, by linarith⟩, h.2.1⟩
      · intro h; exact ⟨h.1.1, h.2, by linarith, by linarith⟩
    _ = _ := by simp [overlap, count, mul_comm]

/-- Contribution of the first cloud to a moment of the union. -/
def rowMoment (s : Finset ℕ) (r : ℕ) (y : ℝ) : ℝ :=
  ∑ u ∈ s.powerset, (count s (location u) + count s (location u+y)) ^ r

lemma rowMoment_ge (s : Finset ℕ) (r : ℕ) (y : ℝ) :
    moment s r ≤ rowMoment s r y :=
  sum_le_sum fun _ _ => pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_right (by positivity)) _

abbrev loss (r : ℕ) : ℝ := (r+1) * 2^(r-1)

lemma increment (hx : 0 < x) (hy : 0 ≤ y) (r : ℕ) :
    (x+y)^(r+1) - x^(r+1) ≤ loss r * (x^r * y + y^(r+1)) := by
  have h := tangent (add_pos_of_pos_of_nonneg hx hy) hx.le r
  rw [Nat.cast_add, Nat.cast_one] at h
  calc
    _ ≤ ((r:ℝ)+1) * (x+y)^r * y := by
      linear_combination h
    _ ≤ ((r:ℝ)+1) * (2^(r-1) * (x^r + y^r)) * y := by
      gcongr
      exact add_pow_le hx.le hy r
    _ = _ := by unfold loss; ring

lemma rowMoment_gain (s : Finset ℕ) (r : ℕ) (y : ℝ) :
    rowMoment s (r+1) y - moment s (r+1) ≤
      loss r * (overlap s r y + 2^r * overlap s r (-y)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_right (shifted s r y) _)
    (by unfold loss; positivity))
  rw [overlap, ← sum_add_distrib, mul_sum, rowMoment, moment, ← sum_sub_distrib]
  exact sum_le_sum fun u hu => increment (count_self hu) (by positivity) _

variable {p : ℕ}

lemma loc_insert (hp : p ∉ s) (hu : u ∈ s.powerset) :
    location (insert p u) = log p + location u :=
  sum_insert fun h => hp ((mem_powerset.mp hu) h)

lemma count_insert (hp : p ∉ s) (x : ℝ) :
    count (insert p s) x = count s x + count s (x - log p) := by
  simp only [count, neighbors, ← sum_boole]
  rw [sum_powerset_insert hp]
  congr 1
  apply sum_congr rfl
  intro u hu
  rw [loc_insert hp hu, show log p + location u - x = location u - (x-log p) by ring]

lemma moment_insert (hp : p ∉ s) (r : ℕ) :
    moment (insert p s) r =
      rowMoment s r (-log p) + rowMoment s r (log p) := by
  rw [moment, sum_powerset_insert hp]
  simp_rw [count_insert hp, sub_eq_add_neg]
  congr 1
  apply sum_congr rfl
  intro u hu
  rw [loc_insert hp hu, add_comm (log p), add_neg_cancel_right, add_comm (count _ _)]

/-- The positive part of a score increment. -/
@[expose] public def gain (r : ℕ) (s : Finset ℕ) (p : ℕ) : ℝ :=
  max (score r (insert p s) - score r s) 0

abbrev factor (r : ℕ) : ℝ := loss r * (1 + 2^r)

lemma gain_bound (hp : p ∉ s) (r : ℕ) :
    gain r s p * (2 * moment s r) ≤
      factor r * (overlap s r (log p) + overlap s r (-log p)) := by
  have low : 2 * moment s r ≤ moment (insert p s) r := by
    rw [moment_insert hp, two_mul]
    exact add_le_add (rowMoment_ge ..) (rowMoment_ge ..)
  rw [gain, max_mul_of_nonneg _ _ (mul_nonneg (by norm_num) (moment_pos ..).le), zero_mul]
  apply max_le _ (mul_nonneg (by unfold factor loss; positivity)
    (add_nonneg (overlap_nonneg ..) (overlap_nonneg ..)))
  rw [sub_mul]
  apply le_trans (sub_le_sub
    (mul_le_mul_of_nonneg_left low (score_pos ..).le) le_rfl)
  rw [mul_left_comm (score r s), score_mul, score_mul, moment_insert hp]
  have h := rowMoment_gain s r (-log p)
  rw [neg_neg] at h
  unfold factor
  linear_combination h + rowMoment_gain s r (log p)

/-! ## Sum over primes of possible gains -/

abbrev shortCost : ℝ := log 4 * exp 2

lemma sum_counts (s : Finset ℕ) (ht : PrimeSet t) (hx : ∀ p ∈ t, x ≤ log p) (z : ℝ)
    {f : ℕ → ℝ} (hf : f = (fun p : ℕ => log p) ∨ f = fun p : ℕ => -log p) :
    ∑ p ∈ t, count s (z + f p) * (x * (p:ℝ)⁻¹) ≤ 2^#s * shortCost := by
  simp only [count, neighbors, ← sum_boole, sum_mul, ite_mul, zero_mul, one_mul]
  rw [sum_comm, show (2:ℝ)^#s = #s.powerset by simp, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro u _
  rw [← sum_filter]
  rcases hf with rfl|rfl
  · apply (ht.sub (filter_subset ..)).sum_inv_short
      (fun p hp => hx p (mem_filter.mp hp).1) (location u - z)
    intro p hp
    have h := (mem_filter.mp hp).2
    rw [show log p - (location u - z) = -(location u - (z + log p)) from by ring, abs_neg]
    exact h
  · apply (ht.sub (filter_subset ..)).sum_inv_short
      (fun p hp => hx p (mem_filter.mp hp).1) (z - location u)
    intro p hp
    rw [show log p - (z - location u) = location u - (z + -log p) from by ring]
    exact (mem_filter.mp hp).2

lemma sum_overlap (s : Finset ℕ) (r : ℕ) (ht : PrimeSet t) (hx : ∀ p ∈ t, x ≤ log p)
    {f : ℕ → ℝ} (hf : f = (fun p : ℕ => log p) ∨ f = fun p : ℕ => -log p) :
    ∑ p ∈ t, overlap s r (f p) * (x * (p:ℝ)⁻¹) ≤
      moment s r * (2^#s * shortCost) := by
  simp_rw [overlap, sum_mul, mul_assoc (count _ _ ^ _)]
  rw [sum_comm, moment, sum_mul]
  apply sum_le_sum
  intro u _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_counts _ ht hx _ hf) (by positivity)

/-- Control possible gains, each weighted by the probability of adding p.
The saving of a log of the lower prime threshold comes from short
reciprocal-prime sums, and will compensate for the expected size of the cloud. -/
public theorem sum_gain (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s t : Finset ℕ}, PrimeSet t → Disjoint s t →
      ∀ {x : ℝ}, 0 ≤ x → (∀ p ∈ t, x ≤ log p) →
      x * (∑ p ∈ t, gain r s p * (p:ℝ)⁻¹) ≤ C * 2^#s := by
  have hc : 0 ≤ factor r := by unfold factor loss; positivity
  refine ⟨factor r * shortCost, mul_nonneg hc
    (mul_nonneg (log_nonneg (by norm_num)) (by positivity)), ?_⟩
  intro s t ht disj x hx hl
  apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num : (0:ℝ)<2) (moment_pos s r))).mp
  calc
    _ ≤ factor r *
        ((∑ p ∈ t, overlap s r (log p) * (x * (p:ℝ)⁻¹)) +
          ∑ p ∈ t, overlap s r (-log p) * (x * (p:ℝ)⁻¹)) := by
      rw [mul_sum, sum_mul, ← sum_add_distrib, mul_sum]
      apply sum_le_sum
      intro p hp
      have h := mul_le_mul_of_nonneg_right (gain_bound (disjoint_right.mp disj hp) r)
        (show 0 ≤ x * (p:ℝ)⁻¹ by positivity)
      linear_combination h
    _ ≤ _ :=
      (mul_le_mul_of_nonneg_left (add_le_add
        (sum_overlap s r ht hl (.inl rfl))
        (sum_overlap s r ht hl (.inr rfl))) hc).trans_eq (by ring)

/-! ## Independent prime choices, via multilinear expansion

We also use this expansion later to compare to a finite arithmetic model.
-/

@[expose] public def coeff (f : Finset ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  (-1) ^ #s * ∑ t ∈ s.powerset, (-1) ^ #t * f t

variable (f g : Finset ℕ → ℝ)

lemma coeff_empty : coeff f ∅ = f ∅ := by simp [coeff]

lemma coeff_insert (hp : p ∉ s) :
    coeff f (insert p s) = coeff (fun t => f (insert p t)) s - coeff f s := by
  have h : ∀ t ∈ s.powerset, (-1:ℝ) ^ #(insert p t) * f (insert p t) =
      -((-1)^#t * f (insert p t)) := by
    intro t ht
    rw [card_insert_of_notMem (fun he => hp (mem_powerset.mp ht he)), pow_succ']
    ring
  simp only [coeff]
  rw [card_insert_of_notMem hp, pow_succ', sum_powerset_insert hp,
    sum_congr rfl h, sum_neg_distrib]
  ring

public theorem sum_coeff (s : Finset ℕ) :
    ∑ t ∈ s.powerset, coeff f t = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [coeff_empty]
  | @insert p s hp ih =>
    rw [sum_powerset_insert hp, sum_congr (s₂ := s.powerset) rfl
      (fun t ht => coeff_insert f (fun he => hp (mem_powerset.mp ht he)))]
    rw [sum_sub_distrib, ih, ih]
    ring

public theorem powerset_pow (s : Finset ℕ) (b : ℝ) :
    ∑ t ∈ s.powerset, b ^ #t = (1 + b)^#s := by
  simpa only [prod_const] using (prod_one_add (f := fun _ => b) s).symm

public theorem coeff_bound (s : Finset ℕ) (h : ∀ t ⊆ s, |f t| ≤ 2 ^ #t) :
    |coeff f s| ≤ 3 ^ #s := by
  rw [coeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    show (3:ℝ) = 1+2 by norm_num, ← powerset_pow]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun t ht =>
    by simpa [abs_pow] using h t (mem_powerset.mp ht))

lemma coeff_affine (s : Finset ℕ) (x y : ℝ) :
    coeff (fun u => x * f u + y * g u) s = x * coeff f s + y * coeff g s := by
  simp only [coeff, mul_add, sum_add_distrib]
  simp only [mul_left_comm _ x, mul_left_comm _ y, ← mul_sum]

/-- Mean of f for the random subset obtained by choosing each p of s
independently with probability 1/p. The formula uses multilinear
coefficients; `mean_insert` verifies conditioning. -/
@[expose] public def mean (s : Finset ℕ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, coeff f t * (num t:ℝ)⁻¹

lemma mean_empty : mean ∅ f = f ∅ := by simp [mean, coeff_empty]

lemma mean_affine (s : Finset ℕ) (x y : ℝ) :
    mean s (fun u => x * f u + y * g u) = x * mean s f + y * mean s g := by
  simp only [mean, coeff_affine, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]

public theorem mean_insert (hp : p ∉ s) :
    mean (insert p s) f =
      mean s (fun t => (1 - (p:ℝ)⁻¹) * f t + (p:ℝ)⁻¹ * f (insert p t)) := by
  rw [mean, sum_powerset_insert hp, ← sum_add_distrib, mean]
  apply sum_congr rfl
  intro t ht
  have hp' : p ∉ t := fun he => hp (mem_powerset.mp ht he)
  rw [coeff_insert _ hp', num_insert hp', Nat.cast_mul, mul_inv, coeff_affine]
  ring

lemma mean_mono (s : Finset ℕ) (h : ∀ t ⊆ s, f t ≤ g t) : mean s f ≤ mean s g := by
  induction s using Finset.induction_on generalizing f g with
  | empty => rw [mean_empty, mean_empty]; exact h _ Subset.rfl
  | @insert p s hp ih =>
    have hq : (p:ℝ)⁻¹ ≤ 1 := by
      cases p with
      | zero => simp
      | succ p => exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.succ_pos _))
    rw [mean_insert _ hp, mean_insert _ hp]
    apply ih
    intro t ht
    exact add_le_add (mul_le_mul_of_nonneg_left (h t (ht.trans (subset_insert ..)))
      (sub_nonneg.mpr hq))
      (mul_le_mul_of_nonneg_left (h _ (insert_subset_insert _ ht)) (by positivity))

lemma mean_pow (s : Finset ℕ) (b : ℝ) :
    mean s (fun t => b ^ #t) = ∏ p ∈ s, (1 + (b-1) * (p:ℝ)⁻¹) := by
  rw [prod_one_add, mean]
  apply sum_congr rfl
  intro t _
  rw [coeff, prod_mul_distrib, prod_const, prod_inv_distrib, num, Nat.cast_prod]
  simp_rw [← mul_pow, powerset_pow]
  rw [← mul_pow, show -1*(1 + -1*b) = b - 1 by ring]

lemma mean_size (s : Finset ℕ) : mean s (fun t => 2 ^ #t) = euler s := by
  rw [mean_pow]
  norm_num [euler]

public theorem PrimeSet.mean_zero (hs : PrimeSet s) :
    mean s (fun t => if t = ∅ then 1 else 0) * euler s ≤ 1 := by
  rw [show (fun t : Finset ℕ => if t = ∅ then (1:ℝ) else 0) = (fun t => 0 ^ #t) by
    funext t; split
    · rename_i h; simp [h]
    · rename_i h; exact (zero_pow (mt card_eq_zero.mp h)).symm]
  rw [mean_pow, euler, ← prod_mul_distrib]
  simp only [zero_sub, neg_mul, one_mul]
  apply prod_le_one₀
  · intro p hp
    have hl : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (hs p hp).one_lt.le)
    exact mul_nonneg (by linarith) (by positivity)
  · intro p _
    linarith [sq_nonneg (p:ℝ)⁻¹]

/-! ## Successive-primes potential -/

/-- Reserve to pay for possible score increases on adding single primes
from a future set t, evaluated at a current state u. -/
def reserve (r : ℕ) (t u : Finset ℕ) : ℝ :=
  ∑ p ∈ t, gain r u p * (p:ℝ)⁻¹

def potential (r : ℕ) (t u : Finset ℕ) : ℝ :=
  score r u + reserve r t u

lemma reserve_nonneg (r : ℕ) (t u : Finset ℕ) : 0 ≤ reserve r t u :=
  sum_nonneg fun _ _ => mul_nonneg (le_max_right ..) (by positivity)

/-- Expose one prime. By definition of reserve the cost in the potential
is at most the new reserve on the branch where p gets added (weighted
by the probability of that branch). -/
lemma expose_prime (r : ℕ) (hp : p ∉ t) (u : Finset ℕ) :
    (1 - (p:ℝ)⁻¹) * potential r t u + (p:ℝ)⁻¹ * potential r t (insert p u) ≤
      potential r (insert p t) u + (p:ℝ)⁻¹ * reserve r t (insert p u) := by
  have h : score r (insert p u) - score r u ≤ gain r u p := le_max_left ..
  rw [potential, potential, potential,
    show reserve r (insert p t) u = gain r u p * (p:ℝ)⁻¹ + reserve r t u from sum_insert hp]
  linear_combination (p:ℝ)⁻¹ * h + (p:ℝ)⁻¹ * (reserve_nonneg r t u)

lemma mean_potential (r : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {s t : Finset ℕ}, PrimeSet s → PrimeSet t →
      (∀ p ∈ s, ∀ q ∈ t, p < q) →
      mean s (potential r t) ≤ K * (1 + ∑ p ∈ s, (p:ℝ)⁻¹) := by
  obtain ⟨C,hC,h⟩ := sum_gain r
  let K := 24 * C + 1
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro s t hs ht lt
  induction s using Finset.induction_on_max generalizing t with
  | empty =>
    rw [mean_empty, sum_empty, add_zero, mul_one, potential]
    have hg : (1/2) * reserve r t ∅ ≤ C * 2^#(∅ : Finset ℕ) :=
      h ht (by simp) (by norm_num) fun p hp =>
        half_le_log_two.trans (log_le_log (by norm_num) (by exact_mod_cast (ht p hp).two_le))
    have hb := score_le r ∅
    simp only [card_empty, pow_zero] at hg hb
    unfold K
    linarith
  | insert p s small ih =>
    have ps : p ∉ s := fun hp => lt_irrefl p (small p hp)
    have hp := hs p (mem_insert_self ..)
    have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
    have hp0 : 0 < (p:ℝ) := by positivity
    have hlog : 0 < log p := log_pos (by linarith)
    have disj : Disjoint (insert p s) t := disjoint_left.mpr fun q h₁ h₂ =>
      lt_irrefl q (lt q h₁ q h₂)
    have pt : p ∉ t := (disjoint_insert_left.mp disj).1
    have hs' := hs.sub (subset_insert ..)
    specialize ih hs' (ht.ins hp) (fun q hq a ha =>
      (mem_insert.mp ha).elim (fun e => e ▸ small q hq) (lt q (mem_insert_of_mem hq) a))

    -- The mean cost is proportional to the expected current cloud
    -- size; a Mertens estimate compensates the factor log p.
    let cost := (p:ℝ)⁻¹ * (2 * C / log p)
    calc
      _ ≤ mean s (fun u => 1 * potential r (insert p t) u + cost * 2 ^ #u) := by
        rw [mean_insert _ ps]
        apply mean_mono
        intro u hu
        apply (expose_prime r pt u).trans
        rw [one_mul]
        unfold cost
        rw [mul_assoc]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀' hlog).mpr
        have cut : Disjoint (insert p u) t := disj.mono_left (insert_subset_insert _ hu)
        refine le_trans (h ht cut hlog.le fun q hq =>
          log_le_log hp0 (Nat.cast_le.mpr (lt p (mem_insert_self ..) q hq).le)) ?_
        rw [card_insert_of_notMem (fun h => ps (hu h)), pow_succ]
        exact le_of_eq (by ring)
      _ ≤ K * (1 + ∑ q ∈ s, (q:ℝ)⁻¹) + cost * (12 * log p) := by
        rw [mean_affine, mean_size, one_mul]
        refine add_le_add ih (mul_le_mul_of_nonneg_left ?_ (by unfold cost; positivity))
        exact le_trans (euler_mono fun q hq =>
          mem_primes.mpr ⟨hs' q hq, Nat.cast_le.mpr (small q hq).le⟩) (mertens_upper hp2)
      _ ≤ _ := by
        have eq : cost * (12 * log p) = 24*C * (p:ℝ)⁻¹ := by unfold cost; field_simp; ring
        rw [eq, sum_insert ps]
        unfold K
        have hn : 0 ≤ (p:ℝ)⁻¹ := by positivity
        linear_combination hn

public theorem mean_nonneg (s : Finset ℕ) (hf : ∀ u ⊆ s, 0 ≤ f u) :
    0 ≤ mean s f := by
  have h : mean s (fun _ => 0) ≤ mean s f := mean_mono _ _ _ hf
  have hz : mean s (fun _ => 0) = 0 := by simp [mean, coeff]
  exact le_trans hz.ge h

/-- The key score bound in the independent model. -/
public theorem mean_score (r : ℕ) :
    ∃ K : ℝ, ∀ {s : Finset ℕ}, PrimeSet s →
      mean s (score r) ≤ K * (1 + 2 * log (euler s)) := by
  obtain ⟨K,hK,h⟩ := mean_potential r
  refine ⟨K, fun {s} hs => ?_⟩
  rw [show score r = potential r ∅ by funext; simp [potential, reserve]]
  exact (h hs (by simp [PrimeSet]) (by simp)).trans
    (mul_le_mul_of_nonneg_left (by gcongr; exact hs.sum_inv) hK)

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.KT
