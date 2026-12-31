module

public import OAI.NumberTheory.Langlands.PNT.Primes
public import OAI.NumberTheory.Langlands.PNT.Intervals
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows

/-!
# Relative errors
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.PNT

open Real Filter Set

/-- A uniform PNT on windows of length at least `δ`, past `A`.
`ε` is an absolute error on the density. -/
structure Fine (w : Nat.Primes → ℝ) (d A δ ε : ℝ) : Prop where
  mass {a b : ℝ} {s : Set ℝ} (h : Window a b s) (ha : A ≤ a) (hl : δ ≤ b - a) :
    |primes.mass w s - (b - a) * d| ≤ ε * (b - a)
  total {a b : ℝ} {s : Set ℝ} (h : Window a b s) (ha : A ≤ a) (hl : δ ≤ b - a) :
    |primes.total w s - (exp b - exp a) * d| ≤ ε * (exp b - exp a)

private theorem len {a b δ : ℝ} (h : a ≤ b) (hδ : δ ≤ 1) (hl : δ ≤ b-a) :
    (exp b + exp a) * (δ / 3) ≤ exp b - exp a := by
  have he : (δ + 1) * exp a ≤ exp b := by
    calc
      _ ≤ exp (b-a) * exp a := by
        exact mul_le_mul_of_nonneg_right
          ((add_le_add_left hl 1).trans (add_one_le_exp _)) (exp_pos _).le
      _ = _ := by rw [← exp_add, sub_add_cancel]
  nlinarith [exp_le_exp.mpr h]

private theorem small {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (r : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ t ≥ M^4,
      C * Rate.std.decay c t ≤ √(exp (r*M)) * (exp (r*M) / 3) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop ((1 - 3*r/2)/c),
    eventually_ge_atTop (log (3*C))] with M h1 h2 h3 t ht
  have sqrt_exp (x : ℝ) : √(exp x) = exp (x/2) := by
    rw [← sqrt_sq (exp_pos (x/2)).le, sq, ← exp_add, add_halves]
  rw [Rate.decay_std, sqrt_exp, ← mul_div_assoc, ← exp_add,
    le_div_iff₀ (by norm_num), mul_comm _ 3, ← mul_assoc, ← exp_log (by positivity : 0 < 3*C),
    ← exp_add, exp_le_exp]
  have hs : M^2 ≤ √t := le_sqrt_of_sq_le (by simpa [← pow_mul])
  nlinarith [(div_le_iff₀ hc).mp h2]

theorem HasPrimeLaw.fine {w : Nat.Primes → ℝ} {d : ℝ}
    (p : HasPNT primes w d) {r : ℝ} (hr : r ≤ 0) :
    ∀ᶠ M : ℝ in atTop, Fine w d (M^4) (exp (r*M)) √(exp (r*M)) := by
  obtain ⟨c,hc,C,hC,hm⟩ := p.mass_bound
  obtain ⟨c',hc',C',hC',ht⟩ := p.total_bound
  filter_upwards [eventually_ge_atTop (0:ℝ), small hc hC r, small hc' hC' r] with M hM f g
  set δ := exp (r*M)
  constructor <;> intro a b s h ha hl <;> have ha0 : 0 ≤ a := le_trans (by positivity) ha
  · exact ((hm h ha0).trans (f a ha)).trans
      (mul_le_mul_of_nonneg_left (by linarith [h.le]) (sqrt_nonneg _))
  · refine (ht h ha0).trans ?_
    have hδ : δ ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hr hM)
    calc
      _ ≤ √δ * ((exp b + exp a) * (δ/3)) := by
        linear_combination
          mul_le_mul_of_nonneg_right (g a ha) (exp_pos a).le +
          mul_le_mul_of_nonneg_right (g b (ha.trans h.le)) (exp_pos b).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (len h.le hδ hl) (sqrt_nonneg _)

/-- All sufficiently far primes meet a cofinite condition. -/
theorem far_of_cofinite {S : Set Nat.Primes} (h : S ∈ cofinite) :
    ∀ᶠ t : ℝ in atTop, ∀ p, t ≤ primes.L p → p ∈ S := by
  obtain ⟨C,hC⟩ := ((mem_cofinite.mp h).image primes.L).bddAbove
  filter_upwards [eventually_gt_atTop C] with t ht p hp
  by_contra hn
  exact ht.not_ge (hp.trans (hC (mem_image_of_mem primes.L hn)))

/-- Supply in dyadic intervals. -/
theorem supply [PrimeTheorem] {S : Set Nat.Primes} (h : S ∈ cofinite) :
    ∀ᶠ t : ℝ in atTop, ∃ T : Finset Nat.Primes,
      (∀ p ∈ T, p ∈ S ∧ exp t ≤ p.val ∧ (p.val : ℝ) ≤ 2 * exp t) ∧
      exp t ≤ T.card * (2 * (t+1)) := by
  let s (t : ℝ) := Icc t (t+log 2)
  have p := PrimeTheorem.asymptotic.total_window 0 (log 2) s (fun t => by
    rw [add_zero]; exact .Icc (by linarith [log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]))
  filter_upwards [p.eventually (lt_mem_nhds (a := 1/2) (by norm_num [exp_log])),
    far_of_cofinite h] with t ht hs
  let T := primes.window (s t)
  have mem : ∀ p ∈ T, t ≤ primes.L p ∧ primes.L p ≤ t + log 2 :=
    fun _ hp => (primes.mem_window bddAbove_Icc).mp hp
  refine ⟨T,fun p hp => ⟨hs p (mem p hp).1,?_,?_⟩,?_⟩
  · exact (exp_le_exp.mpr (mem p hp).1).trans_eq (primes.exp_L _)
  · refine (primes.exp_L p).symm.le.trans ((exp_le_exp.mpr (mem p hp).2).trans_eq ?_)
    rw [exp_add, exp_log (by norm_num), mul_comm]
  · change 1/2 < exp (-t) * primes.total (fun _ => (1:ℝ)) (s t) at ht
    rw [exp_neg, lt_inv_mul_iff₀ (exp_pos _)] at ht
    have hu : primes.total (fun _ => (1:ℝ)) (s t) ≤ T.card * (t+1) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [smul_eq_mul, mul_one]
      linarith [(mem p hp).2, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith


theorem sum_extend {P : Finset Nat.Primes} {s : Set ℝ} (hs : BddAbove s)
    (h : ∀ p, primes.L p ∈ s → p ∈ P)
    {f g : Nat.Primes → ℝ} (h' : ∀ p ∈ P,
      (primes.L p ∈ s → f p = g p) ∧ (primes.L p ∉ s → f p = 0)) :
    ∑ p ∈ P, f p = ∑ p ∈ primes.window s, g p := by
  have sub : primes.window s ⊆ P := fun p hp => h _ ((primes.mem_window hs).mp hp)
  rw [← Finset.sum_subset sub (f := f)
    (fun p hp hn => (h' p hp).2 (mt (primes.mem_window hs).mpr hn))]
  exact Finset.sum_congr rfl fun p hp => (h' p (sub hp)).1 ((primes.mem_window hs).mp hp)

end OAI.NumberTheory.Langlands.PNT
