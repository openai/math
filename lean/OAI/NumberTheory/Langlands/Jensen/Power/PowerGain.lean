module

public import OAI.NumberTheory.Langlands.Jensen.Power.Deck.Expansion
public import OAI.NumberTheory.Langlands.LMS.Convolution
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.LMS.ConvMoment

/-!
# The gain from taking powers

Paper 1 calculus:jensen. The scalar criterion. Fix finitely many terminals
of nonpositive (oriented) valuation. Suppose normalized call errors at
length up to k n are exponentially small, at slack n δ. If the
exponential rate compensates the expansion cost, the valuation at center
is bounded by δ. Zero errors work too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Jensen.Power

open Geometry.Langlands

open Rack

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
  {Ω : Type*} {D : Deck S Ω} {i : Side}

open MeasureTheory BTMetric

private theorem prob (x y : S A) : IsProbabilityMeasure (displacement x y) := by
  rw [isProbabilityMeasure_iff_real, displacement_univ, S.mass]

private def sd (x : S A) := dist x (shift 0 (rk x))

private lemma variance_mul (hc : S.Convolution) (x : S A) (y : S B) :
    sd (S.mul x y) ^ 2 = sd x ^ 2 + sd y ^ 2 := by
  have := prob x (shift 0 (rk x))
  have := prob y (shift 0 (rk y))
  simp only [sd, dist_eq_d₂, ← integral_sq_displacement]
  have h := hc x (shift 0 (rk x)) y (shift 0 (rk y))
  rw [S.shift_mul_shift, S.mul_zero_zero, ← S.rk_mul] at h
  rw [h, LMS.ConvMoment.second (memLp_displacement ..) (memLp_displacement ..)]
  simp [integral_displacement, rk_shift]

def value (i : Side) (x : S A) := i.orient (rk x)

lemma value_shift (i : Side) (x : S A) (r : ℝ) :
    value i (shift x r) = value i x + i.orient r := by
  cases i <;> simp [value, rk_shift, add_comm]

lemma gap_value (i : Side) (x y : S A) :
    i.gap x y = value i (i.bound x y) - value i y := by
  cases i
  · exact gap_eq ..
  · simp [value, gap, inf_comm]
    ring

private lemma value_le (i : Side) (x : S A) :
    value i x ≤ i.gap x 0 := by
  cases i
  · simp [value, gap, show rk (x ⊓ 0) ≤ 0 from (S.rk_zero _).symm ▸ rk_mono inf_le_right]
  · simp only [value, Side.neg_orient, Side.neg_gap, gap, S.rk_zero]
    linarith [show rk (0 ⊓ x) ≤ rk x from rk_mono inf_le_right]

private lemma gap_le (x : S A) (h : value i x ≤ 0) :
    i.gap x 0 ≤ sd x := by
  have hle : i.LE (shift (0 : S A) (rk x)) 0 := by
    cases i
    · exact shift_le _ h
    · exact le_shift _ (neg_nonpos.mp h)
  refine (gap_anti i hle).trans ?_
  cases i
  · simpa [sd] using gap_le_dist x (shift 0 (rk x))
  · simpa [sd, dist_comm] using gap_le_dist (shift 0 (rk x)) x

private lemma Trial.gain (P : Trial Ω) (x : Ω → S A)
    (h : ∀ t ∈ P.terminals, value i (x t) ≤ 0) :
    value i (x P.center) - P.slack ≤ P.loss i x + ∑ t ∈ P.terminals, sd (x t) := by
  have v := value_le i (shift (x P.center) (-(i.orient P.slack)))
  rw [value_shift, show i.orient (-(i.orient P.slack)) = -P.slack by cases i <;> simp,
    ← sub_eq_add_neg] at v
  refine v.trans ((gap_triangle i _ (i.collect P.nonempty x) _).trans (add_le_add le_rfl ?_))
  exact (gap_collect ..).trans (Finset.sum_le_sum (fun t ht => gap_le _ (h t ht)))

variable {x : Ω → S A} {k : ℕ} {c : ℝ}

private lemma pow_exists (hc : S.Convolution) (hx : D.Expands i x k c) (n : ℕ) :
    ∃ A, ∃ y : Ω → S A, D.Expands i y (k*n) (c^n) ∧
      (∀ t, value i (y t) = n * value i (x t)) ∧
      (∀ t, sd (y t) ^ 2 = n * sd (x t) ^ 2) := by
  induction n with
  | zero =>
    refine ⟨1, fun _ => 0, ?_, ?_⟩
    · rw [pow_zero]; exact .const ..
    · cases i <;> simp [sd, value]
  | succ n ih =>
    obtain ⟨_, y, hy, hv, hs⟩ := ih
    rw [pow_succ, Nat.mul_succ]
    refine ⟨_, _, hy.mul hx, fun t => ?_, fun t => ?_⟩

    · have em : value i (S.mul (y t) (x t)) = value i (y t) + value i (x t) := by
        cases i <;> simp [value, S.rk_mul, add_comm]
      rw [em, hv, Nat.cast_succ]
      ring
    · rw [variance_mul hc, hs, Nat.cast_succ]
      ring

def Trial.repeatSlack (P : Trial Ω) (n : ℕ) : Trial Ω :=
  { P with slack := n * P.slack }

/-- Estimates for a single trial. -/
structure Low (D : Deck S Ω) (i : Side) (P : Trial Ω) (k : ℕ) (e : ℝ) : Prop where
  bare {n h} (hn : n ≤ k) (hh : D.Tune n h) :
    P.loss i (fun t => shift (0 : S 1) (h t)) ≤ e
  phrase {n h} (hn : n ≤ k) (hh : D.Tune n h) {B : Row C} {w : Ω → S B}
      {m} (hm : m ≤ k) (hw : D.Phrase m w) :
    P.loss i (fun t => shift (w t) (h t)) ≤ e

lemma Deck.Expands.gain {P : Trial Ω} (hx : D.Expands i x k c)
    (hc : S.Convolution)
    (ht : ∀ t ∈ P.terminals, value i (x t) ≤ 0)
    (h : ∀ n : ℕ, 0 < n → ∃ e, c^n * e ≤ 1 ∧ Low D i (P.repeatSlack n) (k*n) e) :
    value i (x P.center) ≤ P.slack := by
  by_contra! hv
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((1 + ∑ t ∈ P.terminals, sd (x t)) /
      (value i (x P.center) - P.slack)) 1)
  obtain ⟨hl, hm⟩ := max_lt_iff.mp hm

  have hm0 : 0 < m := by exact_mod_cast (zero_lt_one.trans hm)
  rw [div_lt_iff₀ (sub_pos.mpr hv)] at hl
  obtain ⟨e, he, hlo⟩ := h (m^2) (by positivity)
  obtain ⟨_, y, hy, hyval, hys⟩ := pow_exists hc hx (m^2)
  have sd_eq t : sd (y t) = m * sd (x t) := by
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (by positivity) dist_nonneg)).mp
    simpa only [sd, Nat.cast_pow, mul_pow] using hys t
  have b := (P.repeatSlack (m^2)).gain y (i := i) (by
    intro t ht'
    rw [hyval]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (ht t ht'))
  have loss := (hy.loss hlo.bare (fun hn hh _ _ _ hm hw => hlo.phrase hn hh hm hw)).trans he
  have w := b.trans (add_le_add loss le_rfl)
  simp only [hyval, Trial.repeatSlack, sd_eq, ← Finset.mul_sum, Nat.cast_pow] at w
  linarith [mul_lt_mul_of_pos_left hl (zero_lt_one.trans hm)]

end OAI.NumberTheory.Langlands.Jensen.Power
