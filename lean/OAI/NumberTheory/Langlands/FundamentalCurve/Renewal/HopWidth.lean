module

public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ED.Row
import OAI.NumberTheory.Langlands.ED.Width.WidthPolar
import Mathlib.Tactic.LinearCombination

/-!
# Hyperbolic hop

One-step comparison for the concentration of slopes, Paper 2.
A pair of opposite width increments is dominated by the square
of a row testing the internal–external defect. By choosing the
coefficients with an exact difference of squares, we need only
two pencil applications, both with rational rows.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ED

variable {d : Type}

theorem hyperbolic (W : Width d) (x : d → GaussRat)
    (a b k : ℚ) (h : a^2 - b^2 = k) :
    W.sum W + twice (a • leftRow x - b • rightRow x) =
      (W + k • twice x).sum (W - k • twice x) + twice (b • leftRow x - a • rightRow x) := by
  apply Width.ext
  have h' : (a : GaussRat)^2 - (b : GaussRat)^2 = k := by rw [← h, Rat.cast_sub, Rat.cast_pow, Rat.cast_pow]
  rintro (i|i) (j|j)
  all_goals simp [twice, leftRow, rightRow, Rat.smul_def]
  · linear_combination 2 * star (x i) * x j * h'
  · ring
  · ring
  · linear_combination -2 * star (x i) * x j * h'

@[elab_as_elim]
theorem hop_induction [Finite d] {P : Width d → Prop} (V : Width d) (zero : P 0)
    (step : ∀ (W : Width d) (x : d → GaussRat) (k : ℚ), P W → P (W + k • twice x)) :
    P V := by
  suffices ∀ (W : Width d) (k : ℚ), P W → P (W + k • V) from by simpa using this 0 1 zero
  induction V using Width.sq_induction with
  | square x =>
      intro W k h
      simpa only [twice, smul_smul, show k/2*2=k by ring] using step W x (k/2) h
  | add _ _ h k =>
      intro W q hp
      rw [smul_add, ← add_assoc]
      exact k _ q (h W q hp)
  | neg _ h =>
      intro W q hp
      rw [smul_neg, ← neg_smul]
      exact h W (-q) hp

theorem hyperbolic_coeff (k : ℚ) (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ a b : ℚ, a^2 - b^2 = k ∧ ((a:ℝ) - b)^2 * K < ε := by
  have hc : Continuous (fun t : ℚ => (t:ℝ)^2 * K) := by fun_prop
  obtain ⟨t, ht, hn⟩ := ((hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
    (gt_mem_nhds (a := ε) (by simpa using he))).and self_mem_nhdsWithin |>.exists
  refine ⟨(k/t + t)/2, (k/t - t)/2, ?_, ?_⟩
  · have h := div_mul_cancel₀ k (show 0 < t from hn).ne'
    linear_combination h
  · rw [← Rat.cast_sub, show (k/t + t)/2 - (k/t - t)/2 = t by ring]
    exact ht

open Filter Topology

theorem tendsto_hop {I : Type*} {l : Filter I} {x y q err : I → ℝ} (k : ℚ)
    (hx : Tendsto x l (𝓝 0)) (herr : Tendsto err l (𝓝 0))
    (hq : ∃ K : ℝ, ∀ᶠ i in l, q i ≤ K) (hy : ∀ᶠ i in l, 0 ≤ y i)
    (step : ∀ a b : ℚ, a^2 - b^2 = k → ∀ᶠ i in l,
      y i ≤ 8 * x i + 4 * (2 * (((a:ℝ) - b)^2 * q i + 2 * (a:ℝ) * b * err i))) :
    Tendsto y l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun z hz => hy.mono fun _ h => hz.trans_le h, fun z hz => ?_⟩
  obtain ⟨K,hK⟩ := hq
  obtain ⟨a,b,he,hsmall⟩ := hyperbolic_coeff k K (show 0 < z/8 by positivity)
  have tend := (hx.const_mul 8).add
    (((herr.const_mul (2 * (a:ℝ) * b)).const_add (((a:ℝ) - b)^2 * K)).const_mul 8)
  filter_upwards [step a b he, hK, tend.eventually (gt_mem_nhds (a := z) (by linarith))]
    with i hstep hb ht
  linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg ((a:ℝ)-b))]

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
