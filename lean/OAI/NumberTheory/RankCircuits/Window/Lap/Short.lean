module

public import OAI.NumberTheory.RankCircuits.Window.Lap.Cut
public import OAI.NumberTheory.RankCircuits.Window.Heat.Transfer

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


/-- A continuous kernel agreeing pointwise with (closed) convex combinations
of heat averages. -/
structure HeatAvg (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (X : ℝ) (J : ℝ → ℝ) : Prop where
  cont : Continuous J
  bound : ∀ (d c B : ℝ), (∀ a ≥ 2 * X^4, ∀ z ≥ 1,
    |(∫ x, mixed S θ d a (z * radius X x) ∂gauss) - c| ≤ B) →
    |J d - c| ≤ B

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

lemma HeatAvg.le {X d B : ℝ} {J} (hj : HeatAvg S θ X J) (h : MixedBound S θ d B) : |J d| ≤ B := by
  simpa using hj.bound d 0 B (fun _ _ _ _ => by
    rw [sub_zero]
    exact abs_int_le fun _ => h.2 ..)

namespace Lap

lemma short_score (hf : KernelFacts S) (hp : MixedPoly S θ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, ∀ {J U}, HeatAvg S θ X J → X^13 ≤ U →
      (X^12)⁻¹ * lap (K S θ) (X^12)⁻¹ ≤ score (X^12) U 0 J + 4*ε := by
  have tr := transfer hf hp he
  obtain ⟨C,n,hC,hb⟩ := hp
  filter_upwards [eventually_ge_atTop 1, tr,
    cut_approx 11 n (A := 0) (B := 2*C) le_rfl (by positivity) he] with X hX tr ha
  intro J U hj hU
  have hx := zero_lt_one.trans_le hX
  have ht : 0 < X^12 := by positivity
  rw [← int_expo ht]
  apply sub_le_iff_le_add'.mp
  apply (le_abs_self _).trans
  rw [abs_sub_comm]
  refine (ha hj.cont (continuous_K _ _) ?_ ?_).2
  · intro d hd
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hX))
    rw [zero_add, mul_assoc, two_mul]
    apply (abs_sub ..).trans (add_le_add _ (hb d hd).1)
    unfold cut; split
    · exact hj.le (hb d hd)
    · rw [neg_zero, abs_zero]; positivity
  · rintro d ⟨hd,hd'⟩
    rw [cut, ite_eq_left (And.intro hd (hd'.trans hU))]
    exact hj.bound _ _ _ (tr d ⟨by linarith only [hd],hd'⟩)

end Lap

end OAI.NumberTheory.RankCircuits.Window
