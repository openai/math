module

public import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.Basic
import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.RiemannSpace

/-!
# Heights of positive-degree real combinations are bounded below

Scale and round to an integral combination still of positive degree, even high enough that
it is linearly equivalent to effective. Use one-sided rounding to avoid needing control of
unbounded individual heights.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

variable {F : Type} [Field F] [Algebra K F]
variable {ι : Type} [Fintype ι]

private def rounded (D : ι → Divisor F) (c : ι → ℝ) (N : ℝ) : Divisor F :=
  ∑ i, (⌊N * c i⌋ • D i - |D i|)

private lemma rounded_one (f : Divisor F →+ ℝ) (hf : Monotone f) (D : Divisor F) (x : ℝ) :
    x * f D - f (⌊x⌋ • D - |D|) ∈ Set.Icc 0 (2 * f |D|) := by
  have h : |f D| ≤ f |D| :=
    max_le (hf (le_abs_self _)) (by rw [← map_neg]; exact hf (neg_le_abs _))
  have h' : |(x - ⌊x⌋) * f D| ≤ f |D| := by
    change |Int.fract x * f D| ≤ f |D|
    rw [abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans h
  rw [Set.mem_Icc, map_sub, map_zsmul, zsmul_eq_mul]
  obtain ⟨hl, hr⟩ := abs_le.mp h'
  constructor
  · linarith only [hl]
  · linarith only [hr]

private lemma rounded_estimate (D : ι → Divisor F) (c : ι → ℝ) (N : ℝ)
    (f : Divisor F →+ ℝ) (hf : Monotone f) :
    N * (∑ i, c i * f (D i)) - f (rounded D c N) ∈ Set.Icc 0 (∑ i, 2 * f |D i|) := by
  rw [Finset.mul_sum, rounded, map_sum, ← Finset.sum_sub_distrib]
  simp_rw [← mul_assoc]
  exact ⟨Finset.sum_nonneg fun _ _ => (rounded_one f hf _ _).1,
    Finset.sum_le_sum fun _ _ => (rounded_one f hf _ _).2⟩

private lemma choose_scale (D : ι → Divisor F) (c : ι → ℝ)
    (hD : 0 < ∑ i, c i * deg (D i)) :
    ∃ N : ℝ, 0 < N ∧ (genus F : ℤ) ≤ deg (rounded D c N) := by
  let d : Divisor F →+ ℝ := (Int.castAddHom ℝ).comp deg
  have hd : Monotone d := fun _ _ h => Int.cast_le.mpr (deg_mono h)
  change 0 < ∑ i, c i * d (D i) at hD
  obtain ⟨N, hn⟩ := exists_gt (max (0 : ℝ)
    ((genus F + ∑ i, 2 * d |D i|) / ∑ i, c i * d (D i)))
  obtain ⟨hn, hN⟩ := max_lt_iff.mp hn
  have h := (rounded_estimate D c N d hd).2
  have h' : genus F ≤ d (rounded D c N) :=
    le_of_add_le_add_right (((div_lt_iff₀ hD).mp hN).le.trans (sub_le_iff_le_add'.mp h))
  change genus F ≤ (deg (rounded D c N) : ℝ) at h'
  exact ⟨N, hn, by exact_mod_cast h'⟩

public lemma divHt_lower [IsCurve F] [RiemannRochBounds]
    (D : ι → Divisor F) (c : ι → ℝ) (hD : 0 < ∑ i, c i * deg (D i)) :
    ∃ C, ∀ P : Place F, C ≤ ∑ i, c i * divHt P (D i) := by
  obtain ⟨N, hn, hN⟩ := choose_scale D c hD
  obtain ⟨x, _, hx⟩ := exists_effective hN
  obtain ⟨C, hC⟩ := divHt_divs x
  refine ⟨-C / N, fun P => (div_le_iff₀' hn).mpr ?_⟩
  have hm : Monotone (divHt P) :=
    (monotone_iff_map_nonneg _).mpr fun _ h => divHt_nonneg P h
  apply le_trans _ (sub_nonneg.mp (rounded_estimate D c N (divHt P) hm).1)
  have h := divHt_nonneg P hx
  rw [map_add] at h
  exact (neg_le_neg (le_of_abs_le (hC P))).trans (neg_le_iff_add_nonneg'.mpr h)

end OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
