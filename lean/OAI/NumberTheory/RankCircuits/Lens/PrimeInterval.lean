module
public import OAI.NumberTheory.RankCircuits.Square.HPrime
public import OAI.NumberTheory.RankCircuits.Analytic.PNT
public import OAI.NumberTheory.RankCircuits.Cash.NSA
public import OAI.NumberTheory.RankCircuits.NSA.Scale
public import OAI.NumberTheory.RankCircuits.NSA.HMeasure

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.PNT
open NSA Growth
set_option synthInstance.maxSize 4096


variable {N x y : ℝˢ}

@[internal] private def θ (x : ℝˢ) : ℝˢ := ★(W (Real.log x))

private theorem Effective.theta (pnt : Effective) (hx : 1 ≤ x) :
    θ x - x ≼ hsqrt x * (1+hlog x)^2 := by
  obtain ⟨C,_,h⟩ := pnt
  have est : |θ x - x| ≤ std C * hsqrt x * (1+hlog x)^2 := by
    standardize with hx
    have := h (Real.log x) (Real.log_nonneg hx)
    rw [Real.exp_half,Real.exp_log (by cash)] at this
    exact this
  trop

private theorem lg (hx : 1 ≤ x) : hlog x ^ 10 ≼ x := by
  have : hlog x ^ 10 ≤ x * std ((10 : ℕ).factorial : ℝ) := by
    standardize with hx
    apply (div_le_iff₀ (by positivity)).mp
    exact (Real.pow_div_factorial_le_exp _ (Real.log_nonneg hx) 10).trans
      (Real.exp_log (by cash)).le
  trop

private theorem Effective.discrep (pnt : Effective) (hN : 1 ≺ N)
    (hx : 1 ≤ x) (ux : x ≼ N) :
    θ x - x ≺ N / hsqrt (hsqrt |N|) := by
  trop [pnt.theta hx, lg hx]

/-- Hyperfinite set of primes. -/
abbrev PrimeSet := HFinset hPrimes

@[internal] def logTotal (s : PrimeSet) : ℝˢ := ★(∑ p ∈ s, logp p)

private theorem total_nonneg (s : PrimeSet) : 0 ≤ logTotal s := by
  standardize
  exact Finset.sum_nonneg fun _ _ => (logp_pos _).le

private theorem total_le (hx : 1 ≤ x) (hxy : x ≤ y) (s : PrimeSet)
    (h : ★(∀ p ∈ s, x < (p.val : ℝ) ∧ (p.val : ℝ) ≤ y)) :
    logTotal s ≤ θ y - θ x := by
  standardize with hx hxy h
  rw [← sum_primesOC (Real.log_le_log (by cash) hxy)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => (logp_pos _).le
  intro p hp
  rw [mem_primesOC]
  obtain ⟨l,u⟩ := h _ hp
  exact ⟨Real.log_lt_log (by cash) l,Real.log_le_log (by cash) u⟩

private theorem total_ge (hx : 1 ≤ x) (hxy : x ≤ y) (s bad : PrimeSet)
    (h : ★(∀ p : Nat.Primes, x < (p.val : ℝ) → (p.val : ℝ) ≤ y → p ∉ bad → p ∈ s)) :
    θ y - θ x ≤ logTotal s + (HFinset.card bad : ℝˢ) * hlog y := by
  standardize with hx hxy h
  rw [← sum_primesOC (Real.log_le_log (by cash) hxy)]
  set z := primesOC _ _
  rw [← Finset.sum_sdiff (show z ∩ bad ⊆ z from Finset.inter_subset_left),
    show z \ (z ∩ bad) = z \ bad by ext; simp]
  apply add_le_add
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => (logp_pos _).le
    intro p hp
    obtain ⟨hp,b⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨l,u⟩ := mem_primesOC.mp hp
    have pos : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
    exact h p ((Real.log_lt_log_iff (by cash) pos).mp l) ((Real.log_le_log_iff pos (by cash)).mp u) b
  · refine (Finset.sum_le_card_nsmul _ _ (Real.log y)
      fun p hp => (mem_primesOC.mp (Finset.mem_inter.mp hp).1).2).trans ?_
    rw [nsmul_eq_mul]
    have : (z ∩ bad).card ≤ bad.card := Finset.card_le_card Finset.inter_subset_right
    gcongr
    · exact Real.log_nonneg (hx.trans hxy)


theorem Effective.logTotal_le (pnt : Effective) (hN : 0 < N) (inf : 1 ≺ N)
    (hx : 1 ≤ x) (hxy : x ≤ y) (uy : y ≼ N)
    (s : PrimeSet) (h : ∀ p : HPrime, p ∈ s → x < p.num ∧ p.num ≤ y) :
    logTotal s ≤ y - x + N / hsqrt (hsqrt N) := by
  apply (total_le hx hxy s (by standardize with h; exact h)).trans
  have ex := pnt.discrep inf hx (by trop)
  have ey := pnt.discrep inf (hx.trans hxy) uy
  rw [abs_of_pos hN] at ex ey
  trop

theorem Effective.logTotal_ge (pnt : Effective) (hN : 0 < N) (inf : 1 ≺ N)
    (hx : 1 ≤ x) (uy : y ≼ N)
    (s bad : PrimeSet) (small : (HFinset.card bad : ℝˢ) ≼ hsqrt N)
    (h : ∀ p : HPrime, x < p.num → p.num ≤ y → p ∉ bad → p ∈ s) :
    y - x - N / hsqrt (hsqrt N) ≤ logTotal s := by
  rcases le_total y x with e|e
  · trop [total_nonneg s]
  have lo := total_ge hx e s bad (by standardize with h; exact h)
  have ex := pnt.discrep inf hx (by trop)
  have ey := pnt.discrep inf (hx.trans e) uy
  rw [abs_of_pos hN] at ex ey
  trop [lg (hx.trans e)]

end OAI.NumberTheory.RankCircuits.PNT
