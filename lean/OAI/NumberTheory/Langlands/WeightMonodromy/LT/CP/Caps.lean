module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.Prices
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Dyadic log-house bins

Count bins of a batch; sum bounds for the subbatches. Use this to
extend the four-comparison estimate to a tail.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP

open Real Finset Filter Incidence.Packets.Height

@[expose] public def bins (L d : ℝ) : ℝ := ⌊L/d⌋₊ + 1

public theorem bins_pos (L d : ℝ) : 0 < bins L d := by unfold bins; positivity

variable {u : Finset (FinPlace ℚ)} {w : FinPlace ℚ → ℝ}

public theorem sift (f : FinPlace ℚ → ℝ) (a b L : ℝ)
    (len : b-a ≤ L) {d R : ℝ} (dp : 0 < d) (nn : 0 ≤ R)
    (h : ∀ p ∈ u, f p ∈ Set.Icc a b)
    (cost : ∀ x ∈ Set.Icc a b, ∀ v ⊆ u, (∀ p ∈ v, f p ∈ Set.Icc x (x+d)) → mass v ≤ R) :
    mass u ≤ bins L d * R := by
  let ix p := ⌊(f p-a)/d⌋₊
  let choices := range (⌊L/d⌋₊+1)
  let batch i := u.filter fun p => ix p = i
  have maps p (hp : p ∈ u) : ix p ∈ choices :=
    mem_range.mpr <| Nat.lt_succ_of_le (Nat.floor_mono <|
      div_le_div_of_nonneg_right ((sub_le_sub_right (h p hp).2 a).trans len) dp.le)
  have eq : ∑ i ∈ choices, mass (batch i) = mass u := sum_fiberwise_of_maps_to maps _
  rw [← eq]
  refine le_trans (sum_le_card_nsmul _ _ R ?_) (by simp [bins, choices])
  intro i _
  rcases (batch i).eq_empty_or_nonempty with e | ⟨p, hp⟩
  · simpa [e, mass]
  let x := a+i*d
  have win q (hq : q ∈ batch i) : f q ∈ Set.Icc x (x+d) := by
    obtain ⟨mem,e⟩ := mem_filter.mp hq
    unfold x
    rw [← e]
    have pos : 0 ≤ (f q-a)/d := div_nonneg (sub_nonneg.mpr (h q mem).1) dp.le
    constructor
    · exact add_le_of_le_sub_left ((le_div_iff₀ dp).mp (Nat.floor_le pos))
    · unfold ix
      linear_combination ((div_lt_iff₀ dp).mp (Nat.lt_floor_add_one ((f q-a)/d))).le
  exact cost x ⟨le_add_of_nonneg_right (by positivity),
    (win _ hp).1.trans (h _ (mem_filter.mp hp).1).2⟩ _ (filter_subset ..) win

public theorem edge_half (T W : ℝ) : edge T W = 2 * half T W := by
  rw [edge, half]
  ring

public theorem half_eq (T W : ℝ) : half T W = W * half T 1 := by
  unfold half room
  ring

public theorem half_ok : ∀ᶠ T in atTop, 1/4 ≤ half T 1 := by
  have h : ∀ᶠ T in atTop, 1/(log T)^3 ≤ 1/4 := late fun t => by growth [huge t]
  filter_upwards [h] with T hi
  unfold half room
  linarith

public theorem NoSample.quiet (h : NoSample w) {α : ℝ} (a : 0 < α) (lt : α < 1) (N : ℝ)
    (hN : 0 < N) :
    ∀ᶠ T in atTop, ∀ W ≥ T,
      (∀ p, |log p.q - T^α| ≤ 5 → w p ≤ exp √T) →
      ∀ v : Finset (FinPlace ℚ), mass v ≤ (√T)⁻¹ →
      (∀ p, |log p.q - (T+T^α)/2| ≤ 5 → p ∉ v → w p ≤ exp (half T W)) →
      (∀ p, log p.q ∈ Set.Icc T (T+1) → w p ≤ exp (T^N)) →
      Quiet w T W := by
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have budget : ∀ᶠ T in atTop,
      bins (N*log T) (log 2) * margin T ≤ threshold T := by
    refine late fun top => ?_
    growth unfold [bins, margin, threshold] [huge top, hN, l2]
  filter_upwards [h α a lt N, half_ok, budget, eventually_gt_atTop 1]
    with T ban good bill tall W hW early v small cheap top u test high
  let M := log (T^N)
  have wp := zero_lt_one.trans_le (tall.le.trans hW)
  have len : M-log W ≤ N*log T :=
    (sub_le_self _ (log_nonneg (tall.le.trans hW))).trans (log_rpow (by positivity) _).le
  have wp' p (hp : p ∈ u) : 0 < w p := (exp_pos _).trans_le (high p hp)
  have base p hp := (le_log_iff_exp_le (wp' p hp)).mpr (high p hp)
  have lp p hp := wp.trans_le (base p hp)
  refine (sift (fun p => log (log (w p))) (log W) M (N*log T)
    len l2 (by unfold margin; positivity) ?_ ?_).trans bill
  · intro p hp
    exact ⟨log_le_log wp (base p hp), log_le_log (lp p hp) ((log_le_iff_le_exp (wp' p hp)).mpr
      (top p (test _ hp)))⟩
  intro x hx r sub win
  have lo := (log_le_iff_le_exp wp).mp hx.1
  have hi : exp x ≤ T^N := (le_log_iff_exp_le (by positivity)).mp hx.2
  have coef : 0 ≤ half T 1 := by linarith
  have mono : half T W ≤ half T (exp x) :=
    (half_eq ..).le.trans ((mul_le_mul_of_nonneg_right lo coef).trans (half_eq ..).ge)
  refine le_of_not_gt fun big => ban ⟨_,r,v,hW.trans lo,hi,big.le,small,
    early, fun p near hv => (cheap p near hv).trans (exp_le_exp.mpr mono),
    fun p hp => test p (sub hp), fun p hp => ?_⟩
  have i := sub hp
  rw [← le_log_iff_exp_le (wp' p i), ← log_le_iff_le_exp (wp' p i)]
  refine ⟨(le_log_iff_exp_le (lp p i)).mp (win p hp).1, ?_⟩
  have hp' := (log_le_iff_le_exp (lp p i)).mp (win p hp).2
  rwa [exp_add, exp_log (by norm_num : (0:ℝ)<2), mul_comm] at hp'

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP
