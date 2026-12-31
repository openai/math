module

public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Geometric means of scores
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify

open Finset Filter Topology

/-- At most linear growth. -/
def Slow (f : ℕ → ℝ) : Prop := ∃ M : ℝ, ∀ k, |f k| ≤ M * (k + 1 : ℝ)

def geoWeight (d : ℝ) (k : ℕ) : ℝ := (d / (d+1)) ^ k / (d+1)

/-- Expectation against the geometric distribution of mean `d`. -/
def geo (d : ℝ) (f : ℕ → ℝ) : ℝ := ∑' k, geoWeight d k * f k

variable {d : ℝ} {f g : ℕ → ℝ}

lemma geoWeight_nonneg (hd : 0 ≤ d) (k : ℕ) : 0 ≤ geoWeight d k := by
  unfold geoWeight; positivity

lemma norm_ratio_lt (hd : 0 ≤ d) : ‖d / (d+1)‖ < 1 := by
  rw [Real.norm_of_nonneg (by positivity)]
  exact (div_lt_one (by positivity)).mpr (lt_add_one d)

lemma Slow.summable_pow_mul (hf : Slow f) {r : ℝ} (hr : ‖r‖ < 1) :
    Summable fun k => r ^ k * f k := by
  have hr' : ‖|r|‖ < 1 := by simpa using hr
  obtain ⟨M, hM⟩ := hf
  refine (((hasSum_coe_mul_geometric_of_norm_lt_one hr').summable.add
    (hasSum_geometric_of_norm_lt_one hr').summable).mul_left M).of_norm_bounded fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact (mul_le_mul_of_nonneg_left (hM k) (by positivity)).trans_eq (by ring)

lemma Slow.summable (hf : Slow f) (hd : 0 ≤ d) :
    Summable fun k => geoWeight d k * f k :=
  ((hf.summable_pow_mul (norm_ratio_lt hd)).div_const (d+1)).congr fun _ => by
    unfold geoWeight; ring

lemma geo_mono (hd : 0 ≤ d) (hf : Slow f) (hg : Slow g) (h : f ≤ g) : geo d f ≤ geo d g :=
  (hf.summable hd).tsum_le_tsum (fun k => by gcongr; exacts [geoWeight_nonneg hd k, h k])
    (hg.summable hd)

lemma geo_mul (c : ℝ) (d : ℝ) (f : ℕ → ℝ) :
    geo d (fun k => c * f k) = c * geo d f := by
  rw [geo, geo, ← tsum_mul_left]
  exact tsum_congr (fun _ => by ring)

lemma geo_add (hd : 0 ≤ d) (hf : Slow f) (hg : Slow g) :
    geo d (fun k => f k + g k) = geo d f + geo d g := by
  simp only [geo, mul_add]; exact (hf.summable hd).tsum_add (hg.summable hd)

lemma geo_sub (hd : 0 ≤ d) (hf : Slow f) (hg : Slow g) :
    geo d (fun k => f k - g k) = geo d f - geo d g := by
  simp only [geo, mul_sub]; exact (hf.summable hd).tsum_sub (hg.summable hd)

lemma hasSum_geoWeight (hd : 0 ≤ d) : HasSum (geoWeight d) 1 := by
  convert! (hasSum_geometric_of_norm_lt_one (norm_ratio_lt hd)).div_const (d+1) using 1
  have : d+1 ≠ 0 := by positivity
  rw [show 1 - d / (d+1) = (d+1)⁻¹ by field_simp; ring, inv_inv, div_self this]

lemma geo_const (hd : 0 ≤ d) (c : ℝ) : geo d (fun _ => c) = c := by
  rw [geo, tsum_mul_right, (hasSum_geoWeight hd).tsum_eq, one_mul]

lemma geo_id (hd : 0 ≤ d) : geo d (fun k => k) = d := by
  apply HasSum.tsum_eq
  convert! (hasSum_coe_mul_geometric_of_norm_lt_one (norm_ratio_lt hd)).div_const (d+1) using 1
  · ext; unfold geoWeight; ring
  · have : d+1 ≠ 0 := by positivity
    rw [show 1 - d / (d+1) = (d+1)⁻¹ by field_simp; ring]
    field_simp

lemma slow_of_bdd {C : ℝ} (h : ∀ k, |f k| ≤ C) : Slow f :=
  ⟨C, fun k => (h k).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h k)) (by simp))⟩

lemma slow_const (c : ℝ) : Slow (fun _ => c) := slow_of_bdd fun _ => le_rfl

lemma slow_id : Slow (fun k => k) := ⟨1, fun k => by simp⟩

lemma Slow.mul (hf : Slow f) (c : ℝ) : Slow (fun k => c * f k) := by
  obtain ⟨M,h⟩ := hf
  exact ⟨|c| * M, fun k => by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)⟩

end OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify
