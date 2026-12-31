module

public import OAI.NumberTheory.Langlands.PNT.Rate

/-! Closure of prime errors under elementary operations. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PNT
open Real

namespace Rate

/-- Upper bound on a function at the indicated relative scale times `X`. -/
def Controls (r : Rate) (f : ℝ → ℝ) : Prop :=
  ∃ c > 0, ∃ C > 0, ∀ X : ℝ, 1 ≤ X → f X ≤ C * X * r.decay c (log X)

lemma sharp_controls_iff (f : ℝ → ℝ) :
    sharp.Controls f ↔
      ∃ C > 0, ∀ X : ℝ, 1 ≤ X → f X ≤ C * √X * (1 + log X) ^ 2 := by
  constructor
  · rintro ⟨c, -, C, hC, h⟩
    refine ⟨C, hC, fun X hX => (h X hX).trans (le_of_eq ?_)⟩
    rw [mul_assoc, times_sharp c (zero_lt_one.trans_le hX), mul_assoc]
  · rintro ⟨C, hC, h⟩
    refine ⟨1, one_pos, C, hC, fun X hX => (h X hX).trans (le_of_eq ?_)⟩
    rw [mul_assoc C X, times_sharp 1 (zero_lt_one.trans_le hX), mul_assoc]

namespace Controls
variable {r : Rate} {f g : ℝ → ℝ}

lemma mono (hf : r.Controls f) (h : ∀ X : ℝ, 1 ≤ X → g X ≤ f X) : r.Controls g := by
  obtain ⟨c, hc, C, hC, H⟩ := hf
  exact ⟨c, hc, C, hC, fun X hX => (h X hX).trans (H X hX)⟩

lemma zero (r : Rate) : r.Controls (fun _ => 0) :=
  ⟨1, one_pos, 1, one_pos, fun _ hX => mul_nonneg
    (mul_nonneg zero_le_one (zero_le_one.trans hX)) (r.nonneg _ _)⟩

lemma add (hf : r.Controls f) (hg : r.Controls g) :
    r.Controls (fun X => f X + g X) := by
  obtain ⟨a, ha, A, hA, h⟩ := hf
  obtain ⟨b, hb, B, hB, h'⟩ := hg
  refine ⟨min a b, lt_min ha hb, A+B, add_pos hA hB, ?_⟩
  intro X hX
  have hX0 := zero_le_one.trans hX
  refine (add_le_add (h X hX) (h' X hX)).trans ?_
  rw [add_mul, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (r.antitone _ (min_le_left ..)) (mul_nonneg hA.le hX0))
    (mul_le_mul_of_nonneg_left (r.antitone _ (min_le_right ..)) (mul_nonneg hB.le hX0))

lemma const_mul (hf : r.Controls f) {K : ℝ} (hK : 0 ≤ K) :
    r.Controls (fun X => K * f X) := by
  rcases hK.eq_or_lt with h | h
  · simpa [← h] using zero r
  obtain ⟨c, hc, C, hC, hf⟩ := hf
  refine ⟨c, hc, K * C, mul_pos h hC, ?_⟩
  intro X hX
  rw [mul_assoc K C, mul_assoc K]
  exact mul_le_mul_of_nonneg_left (hf X hX) hK

lemma std (hf : r.Controls f) : Rate.std.Controls f := by
  cases r with
  | std => exact hf
  | sharp =>
    obtain ⟨c, hc, C, hC, h⟩ := hf
    refine ⟨1, one_pos, C*(64*exp 1), by positivity, ?_⟩
    intro X hX
    refine (h X hX).trans ?_
    rw [mul_right_comm C (64*exp 1) X, mul_assoc (C*X)]
    exact mul_le_mul_of_nonneg_left (sharp_le_std c (log_nonneg hX))
      (mul_nonneg hC.le (zero_le_one.trans hX))

lemma of_sharp (hf : sharp.Controls f) (r : Rate) : r.Controls f := by
  cases r
  · exact hf.std
  · exact hf

lemma bounded (r : Rate) (C : ℝ) (h : ∀ X : ℝ, 1 ≤ X → f X ≤ C) :
    r.Controls f := by
  refine of_sharp ((sharp_controls_iff _).mpr ⟨max C 1, lt_of_lt_of_le one_pos
    (le_max_right _ _), ?_⟩) r
  intro X hX
  have hc : 0 ≤ max C 1 := zero_le_one.trans (le_max_right _ _)
  calc
    f X ≤ max C 1 := (h X hX).trans (le_max_left ..)
    _ = max C 1 * √1 * (1 + log 1)^2 := by simp
    _ ≤ _ := by
      rw [log_one, add_zero]
      have l := log_nonneg hX
      gcongr
      exact le_add_of_nonneg_right l

end Controls
end Rate
end OAI.NumberTheory.Langlands.PNT
