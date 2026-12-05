module

public import Mathlib.Analysis.SpecialFunctions.Exp

namespace OAI

/-! # Exponential lengths and scale comparisons -/

public noncomputable section
open Filter
open scoped Topology
namespace Yamabe.Surgery.ToricCorner

/-- Length corresponding to depth `d` with scale parameter `R`. -/
@[expose] def thin (R d : ℝ) : ℝ := Real.exp (-d * R)

theorem thin_pos (R d : ℝ) : 0 < thin R d := Real.exp_pos _

theorem thin_zero (R : ℝ) : thin R 0 = 1 := by simp [thin]

theorem thin_add (R a b : ℝ) : thin R (a + b) = thin R a * thin R b := by
  simp only [thin, neg_add, add_mul, Real.exp_add]

theorem thin_sub (R a b : ℝ) : thin R (a - b) = thin R a / thin R b := by
  simp only [thin, ← Real.exp_sub]
  congr 1
  ring

theorem thin_strictAnti {R : ℝ} (hR : 0 < R) : StrictAnti (thin R) :=
  fun _ _ hab ↦ Real.exp_lt_exp.mpr (by gcongr)

theorem tendsto_thin {d : ℝ} (hd : 0 < d) : Tendsto (thin · d) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hd))

theorem eventually_thin {d : ℝ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, thin R d < ε :=
  tendsto_thin hd (gt_mem_nhds hε)

theorem eventually_mul_thin {d : ℝ} (hd : 0 < d) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, C * thin R d < ε := by
  have h : Tendsto (fun R ↦ C * thin R d) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_thin hd).const_mul C
  exact h (gt_mem_nhds hε)

theorem eventually_mul_thin_lt {a b : ℝ} (hab : b < a) (C : ℝ) :
    ∀ᶠ R in atTop, C * thin R a < thin R b := by
  filter_upwards [eventually_mul_thin (sub_pos.mpr hab) C zero_lt_one] with R h
  rwa [thin_sub, ← mul_div_assoc, div_lt_one (thin_pos _ _)] at h

end Yamabe.Surgery.ToricCorner

end

end OAI
