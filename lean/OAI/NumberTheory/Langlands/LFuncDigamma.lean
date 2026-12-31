module

public import OAI.NumberTheory.Langlands.ExplicitArchDefs
import OAI.NumberTheory.Langlands.ExplicitDigamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Digamma growth

The log derivative of Γℝ on any smaller right half-plane differs from
`log (2 + ‖s‖) / 2` by a bounded quantity. More precisely, this holds on the
open right half-plane if one removes the pole term.

Proof by the digamma series: compare with a positive even integer of the
same order of magnitude, where the statement is the estimate of harmonic numbers.
-/

public section

namespace OAI.NumberTheory.Langlands

open Complex Finset

variable {s : ℂ}

lemma digammaℝ_add_two (hs : 0 < s.re) : digammaℝ (s+2) = digammaℝ s + s⁻¹ := by
  have h₂ : 0 < (s+2).re := by simpa using add_pos hs (by norm_num : (0:ℝ) < 2)
  have h : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m hm
    have := congrArg re hm
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [digammaℝ_eq h₂, digammaℝ_eq hs, ← digamma_def, show (s+2)/2 = s/2+1 by ring,
    digamma_apply_add_one _ h, digamma_def, inv_div]
  ring

private lemma eval_even (N : ℕ) :
    digammaℝ (2*N+2) = digammaℝ 2 + (harmonic N : ℂ) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ, mul_add, mul_one, digammaℝ_add_two (by simp; positivity), ih,
      harmonic_succ]
    push_cast
    rw [show (2:ℂ)*N+2 = 2*(N+1) by ring, mul_inv]
    ring

private lemma term_le (hs : 0 ≤ s.re) (R : ℝ) (h₁ : 0 < R) (h₂ : R ≤ 2 + ‖s‖)
    (h₃ : ‖s‖ ≤ R) (x : ℝ) (hx : 0 ≤ x) :
    ‖((2:ℂ)*R+2+2*x)⁻¹ - (s+2+2*x)⁻¹‖ ≤ 6 * R * ((R+x)⁻¹ - (R+x+1)⁻¹) := by
  have hn : ‖(2:ℂ)*R+2+2*x‖ = 2*(R+x+1) := by
    rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul, ← ofReal_add, ← ofReal_add,
      norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  have hd : (R+x)/3 ≤ ‖s+2+2*x‖ := by
    have h := re_le_norm (s+2+2*x)
    simp at h
    have h' : ‖s‖ ≤ ‖s+2+2*x‖ + (2+2*x) := by
      have := norm_sub_le (s+2+2*x) (↑(2+2*x) : ℂ)
      rwa [norm_real, Real.norm_of_nonneg (by positivity),
        show s+2+2*x-↑(2+2*x) = s by push_cast; ring] at this
    linarith
  have hb : ‖s+2+2*x-(2*R+2+2*x)‖ ≤ 4*R := by
    rw [show s+2+2*x-(2*R+2+2*x) = s-2*R by ring]
    apply (norm_sub_le ..).trans
    rw [norm_mul, norm_real, Real.norm_of_nonneg h₁.le]
    norm_num
    linarith
  rw [inv_sub_inv' (norm_pos_iff.mp (by rw [hn]; positivity))
      (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hd)),
    norm_mul, norm_mul, norm_inv, norm_inv, hn]
  calc
    _ ≤ (2*(R+x+1))⁻¹ * (4*R) * ((R+x)/3)⁻¹ := by gcongr
    _ = _ := by field_simp; ring

private lemma compare_even (hs : 0 ≤ s.re) (N : ℕ) (h₁ : 0 < (N:ℝ))
    (h₂ : (N:ℝ) ≤ 2 + ‖s‖) (h₃ : ‖s‖ ≤ (N:ℝ)) :
    ‖digammaℝ (s+2) - digammaℝ (2*N+2)‖ ≤ 6 := by
  have ha : 0 < (s+2).re := by simpa using add_pos_of_nonneg_of_pos hs (show (0:ℝ)<2 by norm_num)
  have hb : 0 < ((2:ℂ)*N+2).re := by simp; positivity
  apply le_of_tendsto' (hasSum_digammaℝ_sub ha hb).tendsto_sum_nat.norm
  intro n
  let g (i : ℕ) := ((N:ℝ)+i)⁻¹
  calc
    _ ≤ ∑ i ∈ range n, 6 * N * (g i - g (i+1)) := norm_sum_le_of_le _ fun i _ ↦ by
      simpa [g, add_assoc] using term_le hs N h₁ h₂ h₃ i (Nat.cast_nonneg i)
    _ = 6 * N * (g 0 - g n) := by rw [← mul_sum, sum_range_sub']
    _ ≤ 6 * N * g 0 := by gcongr; exact sub_le_self _ (by unfold g; positivity)
    _ = 6 := by rw [mul_assoc]; simp [g, h₁.ne']

lemma digammaℝ_bound_regularized :
    ∃ C > (0:ℝ), ∀ s : ℂ, 0 < s.re →
      ‖digammaℝ s + s⁻¹ - (Real.log (2 + ‖s‖) : ℂ) / 2‖ ≤ C := by
  refine ⟨7 + ‖digammaℝ 2‖, by positivity, fun s hs ↦ ?_⟩
  set y := 2 + ‖s‖
  set N := ⌊y⌋₊
  have hy : 2 ≤ y := by unfold y; linarith [norm_nonneg s]
  have hN : y < (N:ℝ) + 1 := Nat.lt_floor_add_one y
  have hc := compare_even hs.le N (by linarith) (Nat.floor_le (by positivity)) (by linarith)
  rw [← digammaℝ_add_two hs]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (digammaℝ (2*N+2)) _).trans ?_
  rw [show 7 + ‖digammaℝ 2‖ = 6 + (‖digammaℝ 2‖ + 1) by ring]
  apply add_le_add hc
  rw [eval_even, add_sub_assoc, ← sub_div]
  apply (norm_add_le ..).trans
  have hl : Real.log y ≤ harmonic N := log_le_harmonic_floor y (by linarith)
  have hu : (harmonic N:ℝ) ≤ 1 + Real.log y :=
    harmonic_floor_le_one_add_log y (by linarith)
  rw [norm_div, ← ofReal_ratCast, ← ofReal_sub, norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hl)]
  norm_num
  linarith

lemma digammaℝ_sub_log_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0:ℝ), ∀ s : ℂ, δ ≤ s.re →
      ‖digammaℝ s - (Real.log (2 + ‖s‖) : ℂ) / 2‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := digammaℝ_bound_regularized
  refine ⟨C + δ⁻¹, by positivity, fun s hs ↦ ?_⟩
  rw [← add_sub_cancel_right (digammaℝ s) s⁻¹, sub_right_comm]
  refine (norm_sub_le ..).trans (add_le_add (h s (hδ.trans_le hs)) ?_)
  rw [norm_inv]
  exact inv_anti₀ hδ (hs.trans (re_le_norm _))

lemma digammaℝ_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0:ℝ), ∀ s : ℂ, δ ≤ s.re → ‖digammaℝ s‖ ≤ C * Real.log (2 + ‖s‖) := by
  obtain ⟨C, hC, h⟩ := digammaℝ_sub_log_bound hδ
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C / Real.log 2 + 1/2, by positivity, fun s hs ↦ ?_⟩
  set y := Real.log (2 + ‖s‖)
  have hy : Real.log 2 ≤ y := Real.log_le_log (by norm_num) (by linarith [norm_nonneg s])
  rw [add_mul]
  refine (norm_le_norm_sub_add _ ((y:ℂ)/2)).trans (add_le_add ((h s hs).trans ?_) ?_)
  · exact (div_mul_cancel₀ C hl.ne').symm.le.trans (mul_le_mul_of_nonneg_left hy (by positivity))
  · rw [norm_div, norm_real, Real.norm_of_nonneg (hl.le.trans hy)]
    norm_num
    linarith

lemma abs_log_two_add_norm_sub_le (s t : ℂ) :
    |Real.log (2 + ‖s‖) - Real.log (2 + ‖t‖)| ≤ ‖s-t‖ := by
  have h (s t : ℂ) : Real.log (2 + ‖s‖) - Real.log (2 + ‖t‖) ≤ ‖s-t‖ := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith [norm_le_norm_sub_add s t, norm_nonneg (s-t), norm_nonneg t]
  exact abs_sub_le_iff.mpr ⟨h s t, by rw [norm_sub_rev]; exact h t s⟩

lemma digammaℝ_sub_log_vertical {s : ℂ} (hs : 0 < s.re) :
    ∃ C > (0:ℝ), ∀ t : ℝ,
      ‖digammaℝ (s + I * t) - (Real.log (2 + |t|) : ℂ) / 2‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := digammaℝ_sub_log_bound hs
  refine ⟨C + ‖s‖ / 2, by positivity, fun t ↦ ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans
    (add_le_add (h (s + I * t) (by simp)) ?_)
  rw [← sub_div, norm_div, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  norm_num
  have := abs_log_two_add_norm_sub_le (s + I * t) (I * t)
  simpa using div_le_div_of_nonneg_right this (by norm_num : (0:ℝ) ≤ 2)

end OAI.NumberTheory.Langlands
