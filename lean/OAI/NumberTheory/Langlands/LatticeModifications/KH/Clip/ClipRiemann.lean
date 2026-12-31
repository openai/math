module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Numerical lemma for KH locker clip

Subdivision budget on rational intervals; costs in a limit filter,
uses a Riemann lower bound.
-/

open Set Filter Topology MeasureTheory

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip

variable {a b : ℚ}

private theorem chop (P : ℚ → ℚ → Prop)
    (cat : ∀ {x y z}, P x y → P y z → P x z)
    (ab : a < b)
    (h : ∃ d : ℝ, 0 < d ∧ ∀ x y, a ≤ x → x < y → y ≤ b → (y : ℝ) - x < d → P x y) :
    P a b := by
  obtain ⟨d, hd, h⟩ := h
  have key (n : ℕ) (x y : ℚ) (hx : a ≤ x) (xy : x < y) (hy : y ≤ b)
      (small : (y : ℝ) - x < 2 ^ n * d) : P x y := by
    induction n generalizing x y with
    | zero => exact h x y hx xy hy (by simpa using small)
    | succ n ih =>
      rw [pow_succ] at small
      have l : x < (x + y) / 2 := by linarith
      have r : (x + y) / 2 < y := by linarith
      apply cat (ih _ _ hx l (le_trans r.le hy) ?_) (ih _ _ (le_trans hx l.le) r hy ?_)
      all_goals push_cast; linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (((b : ℝ) - a) / d) one_lt_two
  exact key n a b le_rfl ab le_rfl ((div_lt_iff₀ hd).mp hn)

variable {I : Type} {u : Filter I} {f : ℝ → ℝ}

/-- Given a continuous price density and a measured progressive gain `g`,
with increments covering the price (at the right endpoint) times width in the limit,
the total gain in the limit covers integrated price. Thus any extra in the
total price vanishes in the limit. -/
theorem squeeze (ab : a < b) (cf : Continuous f)
    (g : ℚ → I → ℝ)
    (increments : ∀ x y, a ≤ x → x < y → y ≤ b → ∃ k, Tendsto k u (𝓝 ((y - (x : ℝ)) * f y)) ∧
      ∀ᶠ i in u, k i ≤ g y i - g x i)
    {extra total : I → ℝ}
    (bound : ∀ᶠ i in u, 0 ≤ extra i ∧ extra i ≤ total i - (g b i - g a i))
    (budget : Tendsto total u (𝓝 (∫ t in (a : ℝ)..b, f t))) :
    Tendsto extra u (𝓝 0) := by
  have estimate (e : ℝ) (he : 0 < e) :
      ∀ᶠ i in u, (∫ t in (a : ℝ)..b, f t) ≤ g b i - g a i + (b - (a : ℝ)) * e := by
    refine chop (fun x y => ∀ᶠ i in u, (∫ t in (x : ℝ)..y, f t) ≤
      g y i - g x i + (y - (x : ℝ)) * e) ?_ ab ?_
    · intros x y z xy yz
      filter_upwards [xy, yz] with i hx hz
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (cf.intervalIntegrable _ y) (cf.intervalIntegrable _ _)]
      linarith
    obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := (a : ℝ)) (b := b)).uniformContinuousOn_of_continuous
        cf.continuousOn) _ (half_pos he)
    refine ⟨d, hd, ?_⟩
    intro x y hx xy hy short
    obtain ⟨k, tk, low⟩ := increments x y hx xy hy
    replace hx : (a : ℝ) ≤ x := by exact_mod_cast hx
    replace xy : (x : ℝ) < y := by exact_mod_cast xy
    replace hy : (y : ℝ) ≤ b := by exact_mod_cast hy
    have step (t) (ht : t ∈ Icc (x : ℝ) y) : f t ≤ f y + e / 2 := by
      rcases ht with ⟨l, r⟩
      have dt : dist t (y : ℝ) < d := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have := hd' t ⟨hx.trans l, r.trans hy⟩ _ ⟨hx.trans xy.le, hy⟩ dt
      rw [Real.dist_eq, abs_lt] at this
      linarith
    have h := intervalIntegral.integral_mono_on (μ := volume) xy.le
      (cf.intervalIntegrable _ _) intervalIntegrable_const step
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    have lt := sub_lt_self (((y : ℝ) - x) * f y) (mul_pos (sub_pos.mpr xy) (half_pos he))
    filter_upwards [low, tk.eventually (lt_mem_nhds lt)] with i lo ki
    linarith
  apply tendsto_order.2
  constructor
  · exact fun _ h => bound.mono fun _ hi => lt_of_lt_of_le h hi.1
  · intro e he
    have ba : 0 < (b : ℝ) - a := sub_pos.mpr (by exact_mod_cast ab)
    filter_upwards [bound, estimate _ (div_pos (half_pos he) ba),
      budget.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos he)))]
      with i hi low up
    rw [mul_div_cancel₀ _ ba.ne'] at low
    linarith [hi.2]

end OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip
