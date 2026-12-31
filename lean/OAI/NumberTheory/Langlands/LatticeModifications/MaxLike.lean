module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Exponential

/-!
# A lower bound on total maximum-likelihood detection probability

Used in Paper 4 `rates:lower` instead of asymptotics for first passage
times (or Sparre Andersen's formula).
-/

@[expose] public section

open MeasureTheory Real Finset

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MaxLike

/-- Peak at k among the times 0,..., n (ties go to the earliest). -/
def Peak (v : ℕ → ℝ) (n k : ℕ) : Prop :=
  k ≤ n ∧ (∀ j < k, v j < v k) ∧ ∀ j ≤ n, v j ≤ v k

variable {v : ℕ → ℝ} {n k l : ℕ}

lemma Peak.unique (h : Peak v n k) (g : Peak v n l) : k = l := by
  rcases lt_trichotomy k l with hk|hk|hk
  · exact absurd (h.2.2 _ g.1) (not_le_of_gt (g.2.1 k hk))
  · exact hk
  · exact absurd (g.2.2 _ h.1) (not_le_of_gt (h.2.1 l hk))

lemma exists_peak (v : ℕ → ℝ) (n : ℕ) : ∃ k, Peak v n k := by
  induction n with
  | zero => exact ⟨0, by simp [Peak]⟩
  | succ n ih =>
    obtain ⟨k, h⟩ := ih
    rcases le_or_gt (v (n+1)) (v k) with h'|h'
    · refine ⟨k, h.1.trans (Nat.le_succ _), h.2.1, fun j hj => ?_⟩
      rcases hj.eq_or_lt with rfl|hj
      · exact h'
      · exact h.2.2 j (by omega)
    · have hl j (hj : j < n+1) := (h.2.2 j (by omega)).trans_lt h'
      refine ⟨_, le_rfl, hl, fun j hj => ?_⟩
      rcases hj.eq_or_lt with rfl|hj
      · exact le_rfl
      · exact (hl j hj).le

lemma peak_meas : MeasurableSet {v : ℕ → ℝ | Peak v n k} := by
  simp only [Peak, Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.const _).inter (.inter (.iInter fun _ => .iInter fun _ => ?_)
    (.iInter fun _ => .iInter fun _ => ?_))
  · apply measurableSet_lt <;> exact measurable_pi_apply _
  · apply measurableSet_le <;> exact measurable_pi_apply _

def high (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => v 0
  | n+1 => max (high v n) (v (n+1))

lemma high_meas : Measurable fun v => high v n := by
  induction n with
  | zero => exact measurable_pi_apply _
  | succ n ih => exact ih.max (measurable_pi_apply _)

lemma high_ge (v : ℕ → ℝ) (n : ℕ) : v n ≤ high v n := by
  cases n
  · exact le_rfl
  · exact le_max_right ..

lemma high_le {c : ℝ} (h : ∀ k ≤ n, v k ≤ c) : high v n ≤ c := by
  induction n with
  | zero => exact h _ le_rfl
  | succ n ih => exact max_le (ih fun k hk => h k (by omega)) (h _ le_rfl)

def charge (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => 1 - exp (high v k - high v (k+1))

lemma charge_meas : Measurable fun v => charge v k := by
  cases k
  · exact measurable_const
  · exact measurable_const.sub (high_meas.sub high_meas).exp

lemma charge_unit (v : ℕ → ℝ) (k) : charge v k ∈ Set.Icc 0 1 := by
  cases k
  · exact ⟨zero_le_one, le_rfl⟩
  · simp [charge, high, exp_nonneg]

lemma charge_score (v : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), charge v k * exp (v k) = exp (high v n) := by
  induction n with
  | zero => simp [charge, high]
  | succ n ih =>
    rw [sum_range_succ, ih, charge, show high v (n+1) = max (high v n) (v (n+1)) from rfl]
    rcases le_total (v (n+1)) (high v n) with h|h
    · simp [max_eq_left h]
    · rw [max_eq_right h, sub_mul, ← exp_add, sub_add_cancel]
      ring

variable {ε : ℝ}

lemma charge_step (hε : 0 < ε) (v : ℕ → ℝ) (k) :
    (1-ε)*(high v (k+1)-high v k) - ε⁻¹*|v (k+1)-v k|^3 ≤ charge v (k+1) := by
  let d := high v (k+1)-high v k
  have hd : 0 ≤ d := sub_nonneg.mpr (le_max_left ..)
  have h1 : d ≤ |v (k+1)-v k| := by
    unfold d
    rw [high]
    apply sub_le_iff_le_add.mpr
    exact max_le (le_add_of_nonneg_left (abs_nonneg _)) (by
      linarith [le_abs_self (v (k+1)-v k), high_ge v k])
  have h2 : exp (-d) * (1+d) ≤ 1 := by
    simpa [← exp_add, add_comm d] using mul_le_mul_of_nonneg_left (add_one_le_exp d) (exp_nonneg (-d))
  have h3 : d^2 ≤ ε*d + ε⁻¹*d^3 := by
    rcases le_total d ε with h|h
    · exact le_add_of_le_of_nonneg (by nlinarith) (by positivity)
    · rw [pow_succ d 2, mul_left_comm]
      have hd' : 1 ≤ ε⁻¹*d := (le_inv_mul_iff₀ hε).mpr (by simpa)
      exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right (sq_nonneg _) hd')
  rw [charge, ← neg_sub (high v (k+1))]
  change (1-ε)*d - _ ≤ 1 - exp (-d)
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd h1 3) (inv_pos.mpr hε).le
  linarith [mul_le_mul_of_nonneg_right (add_one_le_exp (-d)) hd]

lemma charge_sum (hε : 0 < ε) (hε' : ε ≤ 1) (v : ℕ → ℝ) (n) :
    1 + ((1-ε)*(v n-v 0) - ε⁻¹*∑ k ∈ range n, |v (k+1)-v k|^3)
      ≤ ∑ k ∈ range (n+1), charge v k := by
  have h := sum_le_sum (s := range n) (fun k _ => charge_step hε v k)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_range_sub, show high v 0 = v 0 from rfl] at h
  rw [sum_range_succ', charge]
  linarith [mul_le_mul_of_nonneg_left (high_ge v n) (sub_nonneg.mpr hε')]


lemma charge_prefix {w : ℕ → ℝ} (h : ∀ j ≤ k, v j = w j) : charge v k = charge w k := by
  have e j (hj : j ≤ k) : high v j = high w j := by
    induction j with
    | zero => exact h 0 hj
    | succ j ih =>
      rw [high, ih (by omega), h _ hj]
      rfl
  cases k with
  | zero => rfl
  | succ k => rw [charge, e k (by omega), e _ le_rfl]; rfl

/-- Under hypothesis `k`, observations up through time k are
distributed as under the last hypothesis `n`. Suppose the full
log likelihood ratios against hypothesis 0 are given by the scores. Then the sum of the correct detection probabilities
is at least one plus approximately the expected final score increment
under hypothesis n.

We package just `hcharge` as the needed marginal compatibility, since
`charge` is a function only of that prefix.
-/
lemma detection {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    [∀ k, IsProbabilityMeasure (μ k)]
    (n : ℕ) (V : Ω → ℕ → ℝ) (hV : Measurable V)
    (hdens : ∀ k ≤ n, ∀ (f : Ω → ℝ), Measurable f → (∀ x, f x ∈ Set.Icc 0 1) →
      Integrable (fun x => f x * exp (V x k)) (μ 0) ∧
      ∫ x, f x * exp (V x k) ∂μ 0 = ∫ x, f x ∂μ k)
    (hcharge : ∀ k ≤ n, ∫ x, charge (V x) k ∂μ k = ∫ x, charge (V x) k ∂μ n)
    (hL : Integrable (fun x => V x n - V x 0) (μ n))
    (hM : ∀ k < n, Integrable (fun x => |V x (k+1)-V x k|^3) (μ n))
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    1 + ((1-ε)*(∫ x, V x n - V x 0 ∂μ n) -
        ε⁻¹*∑ k ∈ range n, ∫ x, |V x (k+1)-V x k|^3 ∂μ n)
      ≤ ∑ k ∈ range (n+1), (μ k).real {x | Peak (V x) n k} := by
  have hi k : Integrable (fun x => charge (V x) k) (μ n) := by
    refine (integrable_const (1 : ℝ)).mono' ((charge_meas (k := k)).comp hV).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    simpa [abs_of_nonneg (charge_unit (V x) k).1] using (charge_unit (V x) k).2
  apply le_trans (b := ∑ k ∈ range (n+1), ∫ x, charge (V x) k ∂μ n)
  · have hM' k hk := hM k (mem_range.mp hk)
    have h := integral_mono
      ((integrable_const _).add ((hL.const_mul _).sub
        ((integrable_finsetSum _ hM').const_mul _)))
      (integrable_finsetSum _ fun k _ => hi k)
      (fun x => charge_sum hε hε' (V x) n)
    rw [integral_add' (integrable_const _) ((hL.const_mul _).sub
          ((integrable_finsetSum _ hM').const_mul _)),
        integral_sub' (hL.const_mul _) ((integrable_finsetSum _ hM').const_mul _),
        integral_const_mul, integral_const_mul, integral_finsetSum _ hM',
        integral_finsetSum _ (fun k _ => hi k)] at h
    simpa using h
  let E k := {x | Peak (V x) n k}
  let J k := (E k).indicator (1 : Ω → ℝ)
  have hm k : MeasurableSet (E k) := hV peak_meas
  have hj k x : J k x ∈ Set.Icc 0 1 := by
    by_cases h : x ∈ E k <;> simp [J, h]
  have rangeLE k (hk : k ∈ range (n+1)) : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have dj k hk := hdens k (rangeLE k hk) (J k) (measurable_const.indicator (hm k)) (hj k)
  have dc k hk := hdens k (rangeLE k hk) (fun x => charge (V x) k)
    (charge_meas.comp hV) (fun x => charge_unit ..)
  calc
    _ = ∫ x, ∑ k ∈ range (n+1), charge (V x) k * exp (V x k) ∂μ 0 := by
      rw [integral_finsetSum _ fun k hk => (dc k hk).1]
      exact sum_congr rfl fun k hk => ((dc k hk).2.trans (hcharge k (rangeLE k hk))).symm
    _ ≤ ∫ x, ∑ k ∈ range (n+1), J k x * exp (V x k) ∂μ 0 := by
      refine integral_mono (integrable_finsetSum _ fun k hk => (dc k hk).1)
        (integrable_finsetSum _ fun k hk => (dj k hk).1) fun x => ?_
      dsimp
      rw [charge_score]
      obtain ⟨k, hk⟩ := exists_peak (V x) n
      refine le_trans ?_ (single_le_sum (fun l _ => mul_nonneg (hj l x).1 (exp_nonneg _))
        (mem_range.mpr (Nat.lt_succ_iff.mpr hk.1)))
      rw [show J k x = 1 from Set.indicator_of_mem (show x ∈ E k from hk) _, one_mul]
      exact exp_le_exp.mpr (high_le hk.2.2)
    _ = _ := by
      rw [integral_finsetSum _ fun k hk => (dj k hk).1]
      exact sum_congr rfl fun k hk => (dj k hk).2.trans (integral_indicator_one (hm k))

end OAI.NumberTheory.Langlands.LatticeModifications.MaxLike
