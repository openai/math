module

public import OAI.NumberTheory.Langlands.SquareChain
public import OAI.Probability.Langlands.CallSquare

/-!
# Call domination transfers dyadic tails

Use the integral formula for excess-second moments.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands

open Probability.Langlands

variable {μ ν ρ : Measure ℝ}

private noncomputable def calls (μ : Measure ℝ) (s : ℝ) :=
  callPayoff μ s + callPayoff (μ.map Neg.neg) s

private lemma calls_of_centered (hm : IsCenteredL2 μ) (t : ℝ) :
    calls μ t = callPayoff μ t + callPayoff μ (-t) - t := by
  have := hm.prob
  have he := callPayoff_sub_reflect hm.integrable (-t)
  rw [hm.mean, neg_neg, probReal_univ] at he
  unfold calls
  linarith

private lemma calls_spec (hm : IsCenteredL2 μ) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (calls μ) (Ioi s) ∧
      excTail μ s ^ 2 = 2 * ∫ t in Ioi s, calls μ t := by
  have := hm.prob
  have i := integrableOn_callPayoff hm.memLp s
  have j := integrableOn_callPayoff (memLp_id_map_neg hm.memLp) s
  refine ⟨i.add j, ?_⟩
  unfold calls
  rw [integral_add i j, excTail_sq, integral_sq_abs_tail hm.memLp hs]

lemma excTail_sq_le_of_call_le (hm : IsCenteredL2 μ) (hn : IsCenteredL2 ν)
    (hr : IsCenteredL2 ρ) (c : ℝ)
    (h : ∀ t, callPayoff μ t ≤ c * callPayoff ν t + (1 - c) * callPayoff ρ t)
    {s : ℝ} (hs : 0 ≤ s) :
    excTail μ s ^ 2 ≤ c * excTail ν s ^ 2 + (1 - c) * excTail ρ s ^ 2 := by
  obtain ⟨im, em⟩ := calls_spec hm hs
  obtain ⟨in', en⟩ := calls_spec hn hs
  obtain ⟨ir, er⟩ := calls_spec hr hs
  rw [em, en, er, mul_left_comm c, mul_left_comm (1 - c), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (in'.const_mul _)
    (ir.const_mul _)]
  refine integral_mono im ((in'.const_mul _).add (ir.const_mul _)) (fun t ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [calls_of_centered hm, calls_of_centered hn, calls_of_centered hr]
  linarith [h t, h (-t)]

lemma excTail_le_of_call_le (hm : IsCenteredL2 μ) (hn : IsCenteredL2 ν)
    (h : ∀ t, callPayoff μ t ≤ callPayoff ν t) {s : ℝ} (hs : 0 ≤ s) :
    excTail μ s ≤ excTail ν s := by
  have hh := excTail_sq_le_of_call_le hm hn hn 1 (fun t ↦ by simpa using h t) hs
  exact le_of_sq_le_sq (by simpa using hh) (excTail_nonneg _ _)

lemma excTail_sq_le_of_call_le_add (hm : IsCenteredL2 μ) (hn : IsCenteredL2 ν)
    (hr : IsCenteredL2 ρ)
    (h : ∀ t, callPayoff μ (2 * t) ≤ callPayoff ν t + callPayoff ρ t)
    {s : ℝ} (hs : 0 ≤ s) :
    excTail μ (2 * s) ^ 2 ≤ 2 * (excTail ν s ^ 2 + excTail ρ s ^ 2) := by
  have hh (t : ℝ) :
      callPayoff (μ.map (2⁻¹ * ·)) t ≤ 2⁻¹ * callPayoff ν t + (1 - 2⁻¹) * callPayoff ρ t := by
    conv_lhs => rw [show t = (2 : ℝ)⁻¹ * (2 * t) by ring]
    rw [callPayoff_map_mul _ (by norm_num)]
    linarith [h t]
  have he := excTail_sq_le_of_call_le (hm.scale _) hn hr _ hh hs
  have esc := excTail_scale μ (2⁻¹) (2 * s)
  rw [abs_of_pos (by norm_num), inv_mul_cancel_left₀ (by norm_num)] at esc
  rw [esc] at he
  linarith

namespace DyadicTail

variable {μ ν ρ : ℕ → Measure ℝ}

lemma of_call_le (hm : ∀ n, IsCenteredL2 (μ n)) (hn : ∀ n, IsCenteredL2 (ν n))
    (hν : DyadicTail ν)
    (h : ∀ n t, callPayoff (μ n) t ≤ callPayoff (ν n) t) :
    DyadicTail μ :=
  hν.of_le fun s hs ↦ ⟨s, hs, 1, fun n ↦ by
    rw [one_mul]
    exact excTail_le_of_call_le (hm n) (hn n) (h n) hs.le⟩

lemma of_call_le_add (hm : ∀ n, IsCenteredL2 (μ n)) (hn : ∀ n, IsCenteredL2 (ν n))
    (hr : ∀ n, IsCenteredL2 (ρ n))
    (hν : DyadicTail ν) (hρ : DyadicTail ρ)
    (h : ∀ n t, callPayoff (μ n) (2 * t) ≤ callPayoff (ν n) t + callPayoff (ρ n) t) :
    DyadicTail μ := by
  refine iff_sq.mpr fun s hs ↦ ?_
  have ht : 0 < s / 2 := by positivity
  have hd := ((iff_sq.mp hν _ ht).add (iff_sq.mp hρ _ ht)).const_mul 2
  rw [add_zero, mul_zero] at hd
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hd
  have he := excTail_sq_le_of_call_le_add (hm n) (hn n) (hr n) (h n) ht.le
  rw [mul_div_cancel₀ _ (by norm_num)] at he
  exact (mul_le_mul_of_nonneg_left he (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)).trans_eq
    (by ring)

end DyadicTail

end OAI.NumberTheory.Langlands
