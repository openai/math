module

public import OAI.NumberTheory.Langlands.Normal.Density
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Standard normal tail

Two-sided Mills bounds on `tail x` by comparison with explicit primitives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Normal

open MeasureTheory Set Filter Topology Real

/-- Standard normal tail integral. -/
def tail (x : ℝ) := ∫ t in Ioi x, density t

theorem integrable_density : Integrable density := by
  rw [show density = fun x => (√(2 * π))⁻¹ * exp (-(1/2) * x ^ 2) from by
    ext
    unfold density
    ring_nf]
  exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _

theorem density_deriv (x : ℝ) : HasDerivAt density (-x * density x) x := by
  unfold density
  convert ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp.const_mul (√(2 * π))⁻¹) using 1; try rfl
  push_cast
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

theorem leading_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt leading (-(density x * (1 + (x ^ 2)⁻¹))) x := by
  convert (density_deriv x).div (hasDerivAt_id' x) hx using 1 <;> try rfl
  field_simp
  ring

theorem tail_sub (a b : ℝ) : tail a - tail b = ∫ x in a..b, density x :=
  intervalIntegral.integral_Ioi_sub_Ioi' integrable_density.integrableOn
    integrable_density.integrableOn

theorem tail_deriv (x : ℝ) : HasDerivAt tail (-density x) x := by
  rw [show tail = fun u => (∫ y in u..x, density y) + tail x from
    funext fun u => sub_eq_iff_eq_add.mp (tail_sub u x)]
  have h : Continuous density := continuous_iff_continuousAt.mpr fun y =>
    (density_deriv y).continuousAt
  exact (intervalIntegral.integral_hasDerivAt_left
    (h.intervalIntegrable x x) h.stronglyMeasurable.stronglyMeasurableAtFilter
    h.continuousAt).add_const _

theorem tail_tendsto : Tendsto tail atTop (𝓝 0) := by
  have e : ⋂ x : ℝ, Ioi x = (∅ : Set ℝ) := by
    ext x
    exact ⟨fun h => (lt_irrefl x (mem_iInter.mp h x)).elim, fun h => h.elim⟩
  have h := tendsto_setIntegral_of_antitone (s := fun x : ℝ => Ioi x)
    (fun _ => measurableSet_Ioi) (fun _ _ => Ioi_subset_Ioi)
    ⟨0, integrable_density.integrableOn⟩
  rwa [e, setIntegral_empty] at h

theorem density_tendsto : Tendsto density atTop (𝓝 0) := by
  unfold density
  rw [← mul_zero ((√(2 * π))⁻¹)]
  apply Tendsto.mul tendsto_const_nhds
  apply Real.tendsto_exp_atBot.comp
  apply Tendsto.atBot_div_const (by norm_num : (0:ℝ) < 2)
  exact tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide))

theorem leading_tendsto : Tendsto leading atTop (𝓝 0) :=
  density_tendsto.div_atTop tendsto_id

private theorem compare {x : ℝ} {f : ℝ → ℝ} (f' : ℝ → ℝ)
    (hl : Tendsto f atTop (𝓝 0))
    (hd : ∀ y ≥ x, HasDerivAt f (f' y) y) (h : ∀ y ≥ x, f' y ≤ 0) : 0 ≤ f x := by
  have ha : AntitoneOn f (Ici x) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici x)
    (fun _ hy => (hd _ hy).continuousAt.continuousWithinAt)
    (fun _ hy => (hd _ (interior_subset hy)).hasDerivWithinAt)
    (fun _ hy => h _ (interior_subset hy))
  exact le_of_tendsto hl ((eventually_ge_atTop x).mono fun _ hy => ha self_mem_Ici hy hy)

theorem tail_le_leading {x : ℝ} (hx : 0 < x) : tail x ≤ leading x := by
  apply sub_nonneg.mp
  exact compare (f := fun y => leading y - tail y)
    (fun y => -(density y * (1 + (y ^ 2)⁻¹)) - -density y)
    (by simpa only [sub_zero] using leading_tendsto.sub tail_tendsto)
    (fun y hy => (leading_deriv (hx.trans_le hy).ne').sub (tail_deriv y))
    fun y _ => by
      have : 0 ≤ density y * (y ^ 2)⁻¹ := mul_nonneg (density_pos y).le (by positivity)
      linarith

theorem leading_le_tail_mul {x : ℝ} (hx : 0 < x) :
    leading x ≤ tail x * (1 + (x ^ 2)⁻¹) := by
  let c := 1 + (x ^ 2)⁻¹
  apply sub_nonneg.mp
  exact compare (f := fun y => tail y * c - leading y)
    (fun y => -density y * c - -(density y * (1 + (y ^ 2)⁻¹)))
    (by simpa only [zero_mul, sub_zero] using (tail_tendsto.mul_const c).sub leading_tendsto)
    (fun y hy => ((tail_deriv y).mul_const c).sub (leading_deriv (hx.trans_le hy).ne'))
    fun y hy => by
      have h : 1 + (y ^ 2)⁻¹ ≤ c :=
        add_le_add le_rfl (inv_anti₀ (by positivity) (pow_le_pow_left₀ hx.le hy _))
      rw [neg_mul, sub_nonpos, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left h (density_pos y).le

theorem tail_pos (x : ℝ) : 0 < tail x := by
  have hanti : StrictAnti tail :=
    strictAnti_of_deriv_neg fun y => by rw [(tail_deriv y).deriv]; exact neg_lt_zero.mpr (density_pos y)
  have hx : 0 ≤ tail (x + 1) :=
    le_of_tendsto tail_tendsto ((eventually_ge_atTop (x + 1)).mono fun _ h => hanti.antitone h)
  exact hx.trans_lt (hanti (lt_add_one x))

end OAI.NumberTheory.Langlands.Normal
