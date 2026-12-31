module

public import OAI.NumberTheory.Langlands.Tensor.Calc
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.DSlope

/-!
# Soft maxima at high temperature

Convergence to (weighted) averages after removing the natural
entropy/log-size centering term.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor

open Filter
open scoped Topology
set_option autoImplicit false

variable {ι : Type*}

/-- Soft maximum of real inputs, as a real number (for nonempty families). -/
def softReal (w : ℝ) (f : ι → ℝ) : ℝ := (soft w (fun i => ↑(f i))).unbotD 0

section

variable [Finite ι] [Nonempty ι]

lemma coe_softReal (w : ℝ) (f : ι → ℝ) :
    (softReal w f : WithBot ℝ) = soft w (fun i => ↑(f i)) := by
  have h : soft w (fun i => ↑(f i)) ≠ ⊥ := by simp [Ne, soft_eq_bot]
  unfold softReal
  generalize soft .. = b at *
  cases b
  · contradiction
  · rfl

lemma softReal_parameter {w v : ℝ} (hw : w ≤ v) (f : ι → ℝ) :
    softReal w f ≤ softReal v f := by
  rw [← WithBot.coe_le_coe, coe_softReal, coe_softReal]
  exact soft_parameter hw _

lemma softReal_add (w : ℝ) (f : ι → ℝ) (a : ℝ) :
    softReal w (fun i => f i + a) = softReal w f + a := by
  apply WithBot.coe_injective
  simp [coe_softReal, soft_add]

end

lemma softReal_pos [Fintype ι] [Nonempty ι] {w : ℝ} (hw : 0 < w) (f : ι → ℝ) :
    softReal w f = w * Real.log (∑ i, Real.exp (f i / w)) := by
  apply WithBot.coe_injective
  rw [coe_softReal, soft, ite_eq_left hw, finsum_eq_sum_of_fintype]
  simp_rw [← WithBot.coe_mul, wexp_coe]
  rw [wlog_pos_arg (by positivity)]
  simp [div_eq_inv_mul]

variable {α : Type*} {l : Filter α} {w : α → ℝ}

private lemma deriv_step {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f 1 a) {g : α → ℝ}
    (hg : Tendsto g l (𝓝 a)) {x : ℝ} (hx : Tendsto (fun k => w k * (g k - a)) l (𝓝 x)) :
    Tendsto (fun k => w k * (f (g k) - f a)) l (𝓝 x) := by
  have hd : Tendsto (fun k => dslope f a (g k)) l (𝓝 1) := by
    have := (continuousAt_dslope_same.mpr h.differentiableAt).tendsto.comp hg
    rwa [dslope_same, h.deriv] at this
  have he (t) : (t-a)*dslope f a t = f t - f a := sub_smul_dslope f a t
  simpa only [mul_assoc, he, mul_one] using hx.mul hd

variable [Fintype ι]

/-- Weighted soft mean at high temperature. -/
lemma tendsto_log_exp_average (hw : Tendsto w l atTop) {p : ι → ℝ} (hp : ∑ i, p i = 1)
    {f : α → ι → ℝ} {x : ι → ℝ} (hf : ∀ i, Tendsto (fun k => f k i) l (𝓝 (x i))) :
    Tendsto (fun k => w k * Real.log (∑ i, p i * Real.exp (f k i / w k)))
      l (𝓝 (∑ i, p i * x i)) := by
  have h0 (i) : Tendsto (fun k => f k i / w k) l (𝓝 0) :=
    (hf i).div_atTop hw
  have hd (i) : Tendsto (fun k => w k * (Real.exp (f k i / w k) - Real.exp 0)) l (𝓝 (x i)) := by
    refine deriv_step (by simpa using Real.hasDerivAt_exp 0) (h0 i) ((hf i).congr' ?_)
    filter_upwards [hw.eventually (eventually_gt_atTop 0)] with k hk
    rw [sub_zero, mul_div_cancel₀ _ hk.ne']
  have he (k) : (∑ i, p i * Real.exp (f k i / w k)) - 1 =
      ∑ i, p i * (Real.exp (f k i / w k) - Real.exp 0) := by
    simp [mul_sub, Finset.sum_sub_distrib, hp]
  let g k := ∑ i, p i * Real.exp (f k i / w k)
  suffices Tendsto (fun k => w k * (Real.log (g k) - Real.log 1)) l
      (𝓝 (∑ i, p i * x i)) by simpa [g]
  refine deriv_step (by simpa using Real.hasDerivAt_log (x := 1) one_ne_zero) ?_ ?_
  · simpa [g, hp] using tendsto_finsetSum Finset.univ
      (fun i _ => ((h0 i).rexp).const_mul (p i))
  · simp only [g, he, Finset.mul_sum, mul_left_comm (w _) (p _)]
    exact tendsto_finsetSum _ fun i _ => (hd i).const_mul (p i)

variable [Nonempty ι]

lemma tendsto_softReal_center (hw : Tendsto w l atTop)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) {D} (hD : ∑ i, d i = D)
    {f : α → ι → ℝ} {x : ι → ℝ}
    (hf : ∀ i, Tendsto (fun k => f k i - w k * Real.log (d i)) l (𝓝 (x i)))
    (c : ℝ) :
    Tendsto (fun k => softReal (w k + c) (f k) - w k * Real.log D)
      l (𝓝 (∑ i, d i / D * (x i - c * Real.log (d i / D)))) := by
  have hpos : 0 < D := hD ▸ Finset.sum_pos (fun _ _ => hd _) Finset.univ_nonempty
  have hp : ∑ i, d i / D = 1 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hD, mul_inv_cancel₀ hpos.ne']
  have hw' : Tendsto (fun k => w k + c) l atTop := tendsto_atTop_add_const_right l c hw
  let g k i := f k i - w k * Real.log (d i) - c * Real.log (d i / D)
  refine (tendsto_log_exp_average (f := g) hw' hp
    (fun i => (hf i).sub_const _)).congr' ?_
  filter_upwards [hw'.eventually (eventually_gt_atTop 0)] with k hk
  rw [sub_eq_add_neg _ (w k * Real.log D), ← softReal_add, softReal_pos hk]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.exp_log (div_pos (hd i) hpos), ← Real.exp_add]
  congr 1
  unfold g
  rw [Real.log_div (hd i).ne' hpos.ne']
  field_simp
  ring

lemma tendsto_softReal_average (hw : Tendsto w l atTop) (x : ι → ℝ) :
    Tendsto (fun k => softReal (w k) x - w k * Real.log (Fintype.card ι))
      l (𝓝 ((∑ i, x i) / (Fintype.card ι : ℝ))) := by
  simpa [div_eq_inv_mul, ← Finset.mul_sum] using
    tendsto_softReal_center (f := fun _ => x) (x := x) hw (fun _ => zero_lt_one) rfl
      (fun i => by simp; exact tendsto_const_nhds) 0

end OAI.NumberTheory.Langlands.Tensor
