module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Recovering an unstable recurrence

If a sequence tracks a nondegenerate recurrence to exponentially
increasing nonarchimedean precision, and has the local Hankel relations
of some recurrence of the same order, the two recurrences agree (provided
the precision improvement per step beats the instability of the recurrence
read backwards).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Hankel

open Filter Topology

variable {m : ℕ}

section
variable {A B : Type} [CommRing A] [CommRing B]

def run (d : Fin (m+1) → A) (x : ℕ → A) (j : ℕ) :=
  ∑ t, d t * x (j+t)

lemma run_map (f : A →+* B) (d : Fin (m+1) → A) (x) (j) :
    run (fun i => f (d i)) (fun k => f (x k)) j = f (run d x j) := by
  simp [run]

lemma run_comm (d b : Fin (m+1) → A) (x) (j) :
    run d (run b x) j = run b (run d x) j := by
  simp only [run, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm, add_right_comm]

lemma run_sub (d : Fin (m+1) → A) (x y) (j) :
    run d (x-y) j = run d x j - run d y j := by
  simp [run, mul_sub, Finset.sum_sub_distrib]

lemma sub_run (d b : Fin (m+1) → A) (x) (j) :
    run (d-b) x j = run d x j - run b x j := by
  simp [run, sub_mul, Finset.sum_sub_distrib]

end

variable {K : Type} [NormedField K] [IsUltrametricDist K]
  {d : Fin (m+1) → K}

open IsUltrametricDist

private lemma isolate {x : ℕ → K} {j} {B : ℝ} (h : ‖run d x j‖ ≤ B)
    (i : Fin (m+1)) (other : ∀ t, t ≠ i → ‖d t‖ * ‖x (j+t)‖ ≤ B) :
    ‖d i‖ * ‖x (j+i)‖ ≤ B := by
  have h' : 0 ≤ B := (norm_nonneg _).trans h
  rw [run, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  rw [← norm_mul, ← add_neg_cancel_right (d i * x (j+i))
    (∑ t ∈ Finset.univ.erase i, d t * x (j+t))]
  refine (norm_add_le_max ..).trans (max_le h ?_)
  rw [norm_neg]
  refine norm_sum_le_of_forall_le_of_nonneg h' fun t ht => ?_
  rw [norm_mul]
  exact other t (Finset.mem_erase.mp ht).1

private lemma back (small : ∀ i, ‖d i‖ ≤ 1) {x : ℕ → K} {a C : ℝ}
    (ha : 0 < a) (ha' : a < ‖d 0‖) (hc : 0 ≤ C)
    {k j : ℕ} (rel : ∀ i, k ≤ i → run d x i = 0)
    (endpt : ∀ r, r < m → ‖x (j+r)‖ ≤ C * a ^ j)
    (le : k ≤ j) :
    ∀ r, r < m → ‖x (k+r)‖ ≤ C * (a / ‖d 0‖)^j := by
  have h := ha.trans ha'
  let B := C * (a / ‖d 0‖)^j
  have B0 : 0 ≤ B := by unfold B; positivity
  have g (i) (l : k ≤ i) (u : i ≤ j) : ∀ r, r < m → ‖x (i+r)‖ ≤ ‖d 0‖^i * B := by
    induction u using Nat.decreasingInduction with
    | self =>
      intro r hr
      refine (endpt r hr).trans (le_of_eq ?_)
      unfold B
      rw [div_pow]
      field_simp
    | of_succ i _ ih =>
      have step (t) (ht : 0 < t) (ht' : t ≤ m) : ‖x (i+t)‖ ≤ ‖d 0‖^(i+1) * B := by
        rw [show i+t = i+1+(t-1) by omega]
        exact ih (by omega) _ (by omega)
      intro r hr
      rw [← mul_le_mul_iff_right₀ h, ← mul_assoc, ← pow_succ']
      rcases r.eq_zero_or_pos with rfl | pos
      · refine isolate (j := i) (by rw [rel i l, norm_zero]; positivity) 0 fun t ne => ?_
        have : t.val ≠ 0 := fun e => ne (Fin.ext e)
        exact (mul_le_of_le_one_left (norm_nonneg _) (small _)).trans (step _ (by omega) (by omega))
      · exact (mul_le_of_le_one_left (norm_nonneg _) (small _)).trans (step r pos hr.le)
  exact fun r hr => (g k le_rfl le r hr).trans
    (mul_le_of_le_one_left B0 (pow_le_one₀ h.le (small _)))

structure Tracks (d : Fin (m+1) → K) (x y : ℕ → K) (a : ℝ) : Prop where
  pos : 0 < m
  small (i) : ‖d i‖ ≤ 1
  last : d (Fin.last m) = 1
  recurs (j) : run d x j = 0
  bounded (j) : ‖x j‖ ≤ 1
  early (j) : j < m → x j = if j = m-1 then 1 else 0
  rate : 0 < a
  beats : a < ‖d 0‖
  close : ∀ᶠ j in atTop, ‖x j - y j‖ ≤ a ^ j

namespace Tracks

variable {x y : ℕ → K} {a : ℝ} (h : Tracks d x y a)

include h

private lemma triangular {b : Fin (m+1) → K} (last : b (Fin.last m) = 0)
    {B : ℝ} (pos : 0 ≤ B) (g : ∀ j, j < m → ‖run b x j‖ ≤ B) :
    ‖b‖ ≤ B := by
  rw [pi_norm_le_iff_of_nonneg pos]
  intro i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    rcases lt_or_eq_of_le (show i.val ≤ m by omega) with l|e
    swap
    · rw [show i = Fin.last m from Fin.ext e, last, norm_zero]
      exact pos
    let j := m - 1 - i.val
    have e : j + i.val = m - 1 := by unfold j; omega
    suffices ‖b i‖ * ‖x (j+i)‖ ≤ B by simpa [e, h.early _ (show m-1 < m by omega)]
    refine isolate (g j (by omega)) i fun t ne => ?_
    rcases lt_or_gt_of_ne ne with l|l
    · rw [h.early _ (by omega), ite_eq_right (by omega), norm_zero, mul_zero]
      exact pos
    · exact (mul_le_of_le_one_right (norm_nonneg _) (h.bounded _)).trans (ih t l)

omit [IsUltrametricDist K] in
private lemma small_error :
    ∀ᶠ j in atTop, ∀ k, j ≤ k → ‖(x-y) k‖ ≤ a^j := by
  filter_upwards [eventually_forall_ge_atTop.mpr h.close] with j hj k hk
  exact (hj k hk).trans (pow_le_pow_of_le_one h.rate.le (h.beats.le.trans (h.small _)) hk)

private lemma recover :
    ∀ᶠ j in atTop, ∀ b : Fin (m+1) → K, (∀ r, r < m → run b y (j+r) = 0) →
      ∀ r, r < m → ‖run b x r‖ ≤ ‖b‖ * (a / ‖d 0‖)^j := by
  filter_upwards [h.small_error] with j hj b hb
  suffices ∀ r, r < m → ‖run b x (0+r)‖ ≤ ‖b‖ * (a / ‖d 0‖)^j by simpa
  refine back h.small h.rate h.beats (norm_nonneg _) (fun i _ => ?_) ?_ (Nat.zero_le _)
  · rw [run_comm]
    rw [run]
    simp [h.recurs]
  · intro r hr
    rw [← sub_zero (run _ _ _), ← hb r hr, ← run_sub]
    refine norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg h.rate.le _))
      fun i _ => ?_
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm b i) (hj _ (by omega)) (norm_nonneg _) (norm_nonneg _)

omit [IsUltrametricDist K] in
private lemma lim (C : ℝ) : Tendsto (fun j : ℕ => C * (a / ‖d 0‖)^j) atTop (𝓝 0) := by
  have p := h.rate.trans h.beats
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg h.rate.le p.le) ((div_lt_one p).mpr h.beats)).const_mul C

/-- Any relation is determined by its last coefficient. -/
lemma no_kernel :
    ∀ᶠ j in atTop, ∀ b : Fin (m+1) → K, (∀ r, r < m → run b y (j+r) = 0) →
      b (Fin.last m) = 0 → b = 0 := by
  filter_upwards [h.recover, (h.lim 1).eventually (gt_mem_nhds one_pos)] with j hj h' b hb last
  have := h.rate
  have g := h.triangular last (by positivity) (hj b hb)
  change 1 * _ < (1 : ℝ) at h'
  rw [one_mul] at h'
  by_contra ne
  exact h'.not_ge ((le_mul_iff_one_le_right (norm_pos_iff.mpr ne)).mp g)

/-- If the tracked sequence itself satisfies our recurrence on a tail,
it agrees exactly there. -/
lemma exact_of_rel (rel : ∀ᶠ j in atTop, run d y j = 0) :
    ∀ᶠ j in atTop, x j = y j := by
  filter_upwards [eventually_forall_ge_atTop.mpr rel] with k hk
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (h.lim 1) ?_
  filter_upwards [h.small_error, eventually_ge_atTop k] with j hj ge
  exact back h.small h.rate h.beats zero_le_one (x := x-y)
    (fun i hi => by rw [run_sub, h.recurs, hk i hi, sub_self])
    (fun r _ => by rw [one_mul]; exact hj _ (Nat.le_add_right ..)) ge 0 h.pos

theorem rigid (P : (Fin (m+1) → K) → Prop)
    (rel : ∀ᶠ j in atTop, ∃ b, P b ∧ b (Fin.last m) = 1 ∧
      ∀ r, r ≤ m → run b y (j+r) = 0) :
    P d ∧ ∀ᶠ j in atTop, x j = y j := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp (rel.and h.no_kernel)
  obtain ⟨b, pb, last, start⟩ := (hk k le_rfl).1
  have keep : ∀ᶠ j in atTop, ∀ r, r ≤ m → run b y (j+r) = 0 := by
    filter_upwards [eventually_ge_atTop k] with j ge
    induction j, ge using Nat.le_induction with
    | base => exact start
    | succ j ge ih =>
      obtain ⟨⟨b', _, last', step⟩, ker⟩ := hk j.succ (by omega)
      have e : b = b' := by
        refine sub_eq_zero.mp (ker (b-b') (fun r hr => ?_) (by simp [last, last']))
        rw [sub_run, step _ hr.le, sub_zero, add_right_comm j 1 r, add_assoc]
        exact ih _ hr
      exact e.symm ▸ step
  have eq : b = d := by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine h.triangular (by simp [last, h.last]) le_rfl fun r hr => ?_
    rw [sub_run, h.recurs, sub_zero]
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (h.lim ‖b‖) ?_
    filter_upwards [h.recover, keep] with j hj g using hj b (fun i hi => g i hi.le) r hr
  subst b
  exact ⟨pb, h.exact_of_rel (keep.mono fun j g => g 0 (Nat.zero_le _))⟩

end Tracks

end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Hankel
