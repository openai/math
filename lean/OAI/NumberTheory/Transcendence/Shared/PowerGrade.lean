module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Power grades

Elementary bookkeeping with a single base n → ∞. Indexed by ℤ for use with omega.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open Filter Real
open scoped Topology

/-- Positive with size n to the power k+o(1). -/
structure PowerGrade (k : ℤ) (f : ℕ → ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < f n
  rate : Tendsto (fun n => Real.log (f n) / log n) atTop (𝓝 k)

namespace PowerGrade

variable {i j : ℤ} {f g : ℕ → ℝ}

lemma congr' (h : PowerGrade i f) (e : f =ᶠ[atTop] g) : PowerGrade i g where
  pos := by filter_upwards [h.pos, e] with n hp he; rwa [← he]
  rate := h.rate.congr' (e.mono fun n hn => by rw [hn])

lemma congr (h : PowerGrade i f) (e : ∀ n, f n = g n) : PowerGrade i g :=
  h.congr' (.of_forall e)

private lemma logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma lt (h : PowerGrade i f) (k : PowerGrade j g) (hij : i < j) :
    ∀ᶠ n in atTop, f n < g n := by
  filter_upwards [h.rate.eventually_lt k.rate (Int.cast_lt.mpr hij), h.pos, k.pos,
      logs.eventually (eventually_gt_atTop 0)] with n he hf hg hn
  exact (log_lt_log_iff hf hg).mp ((div_lt_div_iff_of_pos_right hn).mp he)

lemma le (h : PowerGrade i f) (k : PowerGrade j g) (hij : i < j) :
    ∀ᶠ n in atTop, f n ≤ g n :=
  (h.lt k hij).mono fun _ => le_of_lt

lemma const {c : ℝ} (hc : 0 < c) : PowerGrade 0 fun _ => c where
  pos := .of_forall fun _ => hc
  rate := by rw [Int.cast_zero]; exact tendsto_const_nhds.div_atTop logs

lemma tendsto (h : PowerGrade i f) (hi : 0 < i) : Tendsto f atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨c,hc⟩ := exists_gt (max b 0)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hc
  exact ((const h₂).le h hi).mono fun _ => h₁.le.trans

lemma base : PowerGrade 1 fun n => n where
  pos := tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop 0)
  rate := by
    rw [Int.cast_one]
    exact tendsto_const_nhds.congr' ((logs.eventually (eventually_gt_atTop 0)).mono
      fun n hn => (div_self hn.ne').symm)

lemma mul (h : PowerGrade i f) (k : PowerGrade j g) :
    PowerGrade (i+j) fun n => f n * g n where
  pos := by filter_upwards [h.pos, k.pos] with n hf hg; exact mul_pos hf hg
  rate := by
    rw [Int.cast_add]
    refine (h.rate.add k.rate).congr' ?_
    filter_upwards [h.pos, k.pos] with n hf hg
    rw [log_mul hf.ne' hg.ne', add_div]

lemma div (h : PowerGrade i f) (k : PowerGrade j g) :
    PowerGrade (i-j) fun n => f n / g n where
  pos := by filter_upwards [h.pos, k.pos] with n hf hg; exact div_pos hf hg
  rate := by
    rw [Int.cast_sub]
    refine (h.rate.sub k.rate).congr' ?_
    filter_upwards [h.pos, k.pos] with n hf hg
    rw [log_div hf.ne' hg.ne', sub_div]

lemma pow (h : PowerGrade i f) (k : ℕ) :
    PowerGrade (i*k) fun n => f n ^ k where
  pos := h.pos.mono fun _ hf => pow_pos hf _
  rate := by
    simp_rw [log_pow, mul_div_assoc, Int.cast_mul, Int.cast_natCast]
    rw [mul_comm (i : ℝ)]
    exact tendsto_const_nhds.mul h.rate

lemma power (k : ℕ) : PowerGrade k fun n => (n : ℝ) ^ k := by
  simpa using base.pow k

lemma squeeze (h : PowerGrade i f) (k : PowerGrade i g)
    {v : ℕ → ℝ} (e : ∀ᶠ n in atTop, f n ≤ v n ∧ v n ≤ g n) : PowerGrade i v where
  pos := by filter_upwards [h.pos, e] with n hf he; exact hf.trans_le he.1
  rate := by
    have aux (n) (hn : 0 ≤ log (n:ℕ)) {a b} (ha : 0 < a) (hab : a ≤ b) :=
      div_le_div_of_nonneg_right (log_le_log ha hab) hn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h.rate k.rate ?_ ?_
      <;> filter_upwards [h.pos, e, logs.eventually (eventually_ge_atTop 0)] with n hf he hn
    · exact aux n hn hf he.1
    · exact aux n hn (hf.trans_le he.1) he.2

lemma max (h : PowerGrade i f) (k : PowerGrade j g) :
    PowerGrade (max i j) fun n => max (f n) (g n) where
  pos := h.pos.mono fun _ hf => hf.trans_le (le_max_left _ _)
  rate := by
    rw [Int.cast_max]
    refine (h.rate.max k.rate).congr' ?_
    filter_upwards [h.pos, k.pos, logs.eventually (eventually_ge_atTop 0)] with n hf hg hn
    rcases le_total (f n) (g n) with hle|hle
    · rw [max_eq_right hle]
      exact max_eq_right (div_le_div_of_nonneg_right (log_le_log hf hle) hn)
    · rw [max_eq_left hle]
      exact max_eq_left (div_le_div_of_nonneg_right (log_le_log hg hle) hn)

lemma mul_const (h : PowerGrade i f) {c : ℝ} (hc : 0 < c) :
    PowerGrade i fun n => f n * c := by
  simpa using h.mul (const hc)

lemma add (h : PowerGrade i f) (k : PowerGrade j g) :
    PowerGrade (Max.max i j) fun n => f n + g n := by
  refine (h.max k).squeeze ((h.max k).mul_const (show (0:ℝ) < 2 by norm_num)) ?_
  filter_upwards [h.pos, k.pos] with n hf hg
  exact ⟨max_le (by linarith) (by linarith),
    by linarith [le_max_left (f n) (g n), le_max_right (f n) (g n)]⟩

lemma ceil (h : PowerGrade i f) (hi : 0 ≤ i) :
    PowerGrade i fun n => (⌈f n⌉₊ : ℝ) := by
  have h' := h.add (const zero_lt_one)
  rw [max_eq_left hi] at h'
  exact h.squeeze h' (h.pos.mono fun _ hf => ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one hf.le).le⟩)

lemma log (h : PowerGrade i f) (hi : 0 < i) :
    PowerGrade 0 fun n => Real.log (f n) := by
  have ht : Tendsto (fun n => Real.log (f n)) atTop atTop :=
    tendsto_log_atTop.comp (h.tendsto hi)
  refine ⟨ht.eventually (eventually_gt_atTop 0), ?_⟩
  have hu : Tendsto (fun n => Real.log (Real.log (f n)) / Real.log (f n)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  rw [Int.cast_zero, ← zero_mul (i : ℝ)]
  refine (hu.mul h.rate).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  rw [← mul_div_assoc, div_mul_cancel₀ _ hn.ne']


/-- Proves eventual strict/weak ℝ inequalities by computing PowerGrades bottom-up
and finding strict exponent separation with omega. Uses constants (`positivity`),
PowerGrade assumptions, and powers. Expects reduced arithmetic syntax (`push_cast`). -/
scoped macro "power_grade" : tactic =>
  `(tactic|
     ((first | apply PowerGrade.le | apply PowerGrade.lt)
      repeat' first
        | with_reducible assumption
        | with_reducible apply PowerGrade.base
        | with_reducible apply PowerGrade.const
        | with_reducible apply PowerGrade.power
        | with_reducible apply PowerGrade.mul
        | with_reducible apply PowerGrade.add
        | with_reducible apply PowerGrade.div
        | with_reducible apply PowerGrade.log
        | with_reducible apply PowerGrade.pow
        | with_reducible apply PowerGrade.ceil
        | with_reducible apply PowerGrade.max
      all_goals first | positivity | omega))

end PowerGrade

end OAI.NumberTheory.Transcendence
