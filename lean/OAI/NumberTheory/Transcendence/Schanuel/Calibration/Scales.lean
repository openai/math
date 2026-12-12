module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration

open Filter Places
open scoped Topology

structure Plan where
  U : Ultrafilter ℕ
  k : ℕ → ℕ
  k_large (n) : 2 ≤ k n
  k_grows : Tendsto k U atTop
  η : ℝ
  margin : η ∈ Set.Ioo (0 : ℝ) 1
  μ : ℕ → Law
  P : Type
  [finiteP : Finite P]
  packet : ℕ → P → Set Arch
  mass (n s) : (k n : ℝ) ^ (η-1) ≤ (μ n).mass (packet n s)

attribute [instance] Plan.finiteP

/-- Classical labels will be converted to words on this number of sites. -/
abbrev sites (b : ℕ) : ℕ := 2^b

lemma sites_pos (b) : 0 < sites b := pow_pos (by decide) _

abbrev Site (b : ℕ) := Fin (sites b)

def cloud : Ultrafilter ℕ := hyperfilter ℕ

lemma cloud_le : ↑cloud ≤ (atTop : Filter ℕ) := Nat.hyperfilter_le_atTop

lemma sites_grows : Tendsto sites cloud atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).mono_left cloud_le

namespace Plan

variable (p : Plan)

/-- `k` as a real. -/
def K (n : ℕ) : ℝ := p.k n

lemma two_le_K (n) : 2 ≤ p.K n := by unfold K; exact_mod_cast p.k_large n

lemma one_lt_K (n) : 1 < p.K n := one_lt_two.trans_le (p.two_le_K n)

lemma K_pos (n) : 0 < p.K n := zero_lt_one.trans (p.one_lt_K n)

lemma log_K_pos (n) : 0 < Real.log (p.K n) := Real.log_pos (p.one_lt_K n)

lemma K_grows : Tendsto p.K p.U atTop := tendsto_natCast_atTop_atTop.comp p.k_grows

/-- The thermal unit (metric here measured on the macro scale).

At `n` fixed, temperature `K n` along the vertical axis refers to
physical position `t n b * K n`. A top-end temperature move of size
`K n` on a label of size `d` should cost square distance
`log d / log (K n)` on the word register.
-/
def t (n b : ℕ) : ℝ := √(2 / (p.K n ^ 2 * Real.log (p.K n)) / sites b)

lemma t_pos (n b) : 0 < p.t n b :=
  Real.sqrt_pos.2 <| div_pos
    (div_pos zero_lt_two (mul_pos (pow_pos (p.K_pos _) _) (p.log_K_pos _)))
    (Nat.cast_pos.mpr (sites_pos _))

lemma t_sq_sites (n b) :
    p.t n b ^ 2 * sites b = 2 / (p.K n ^ 2 * Real.log (p.K n)) := by
  have s : (0 : ℝ) < sites b := Nat.cast_pos.mpr (sites_pos _)
  rw [t, Real.sq_sqrt, div_mul_cancel₀ _ s.ne']
  exact (div_pos (div_pos zero_lt_two
    (mul_pos (pow_pos (p.K_pos _) _) (p.log_K_pos _))) s).le

lemma t_small (n) : Tendsto (p.t n) cloud (𝓝 0) := by
  simpa only [Real.sqrt_zero] using!
    ((tendsto_const_nhds (x := 2 / (p.K n ^ 2 * Real.log (p.K n)))).div_atTop
      (tendsto_natCast_atTop_atTop.comp sites_grows)).sqrt

/-- Slack exponent, spending a small fixed fraction of the packet exponent. -/
def a : ℝ := p.η / 16

lemma a_pos : 0 < p.a := div_pos p.margin.1 (by norm_num)

lemma a_lt : p.a < 1 := by
  rw [a, div_lt_iff₀ (by norm_num : (0:ℝ) < 16), one_mul]
  exact p.margin.2.trans (by norm_num)

def h (n : ℕ) : ℝ := p.K n ^ p.a

lemma one_lt_h (n) : 1 < p.h n := Real.one_lt_rpow (p.one_lt_K _) p.a_pos

lemma h_pos (n) : 0 < p.h n := zero_lt_one.trans (p.one_lt_h n)

lemma h_grows : Tendsto p.h p.U atTop := (tendsto_rpow_atTop p.a_pos).comp p.K_grows

lemma h_pow (n) : p.h n ^ 16 = p.K n ^ p.η := by
  rw [h, ← Real.rpow_mul_natCast (p.K_pos _).le]
  rw [a, show p.η / 16 * (16:ℕ) = p.η by push_cast; ring]

lemma h_pow_lt (n) : p.h n ^ 16 < p.K n := by
  rw [h_pow]
  exact (Real.rpow_lt_rpow_of_exponent_lt (p.one_lt_K _) p.margin.2).trans_eq
    (Real.rpow_one _)

lemma mass_h (n s) :
    p.h n ^ 16 / p.K n ≤ (p.μ n).mass (p.packet n s) := by
  have h : p.K n ^ (p.η - 1) ≤ (p.μ n).mass (p.packet n s) := p.mass n s
  simpa only [Real.rpow_sub (p.K_pos n), Real.rpow_one, h_pow] using h

end Plan

structure Waist (p : Plan) where
  β : ℝ
  lower : 1 - p.a < β
  upper : β < 1

namespace Waist

variable {p : Plan} (w : Waist p)

def S (n : ℕ) : ℝ := p.K n ^ w.β

lemma β_pos : 0 < w.β := (sub_pos.mpr p.a_lt).trans w.lower

lemma one_lt_S (n) : 1 < w.S n := Real.one_lt_rpow (p.one_lt_K _) w.β_pos

lemma S_pos (n) : 0 < w.S n := zero_lt_one.trans (w.one_lt_S n)

lemma S_grows : Tendsto w.S p.U atTop := (tendsto_rpow_atTop w.β_pos).comp p.K_grows

lemma S_lt (n) : w.S n < p.K n :=
  (Real.rpow_lt_rpow_of_exponent_lt (p.one_lt_K _) w.upper).trans_eq (Real.rpow_one _)

lemma K_lt (n) : p.K n < w.S n * p.h n := by
  rw [S, Plan.h, ← Real.rpow_add (p.K_pos _)]
  exact (Real.rpow_one _).symm.trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt (p.one_lt_K _) (sub_lt_iff_lt_add.mp w.lower))

lemma ratio_grows : Tendsto (fun n => p.K n / w.S n) p.U atTop := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr w.upper)).comp p.K_grows
  refine h.congr (fun n => ?_)
  rw [Function.comp_apply, Real.rpow_sub (p.K_pos _), Real.rpow_one, S]

end Waist

/-! ## Sampling circles

`false` = outer circle, `true` = inner circle.
The (typically k-dependent) log-scale is `S`. We use absolute coordinates
`Phase.z` and coordinates relative to the outer circle `Phase.shrink`.
-/

def outer (S : ℝ) : ℝ := Real.exp (-(4*S/5))

lemma outer_pos (S) : 0 < outer S := Real.exp_pos _

abbrev Phase := Bool × Circle

namespace Phase

def shrink (S : ℝ) (q : Phase) : ℂ :=
  if q.1 then (Real.exp (-(S/5)) : ℝ) * (q.2 : ℂ) else (q.2 : ℂ)

def z (S : ℝ) (q : Phase) : ℂ := outer S * shrink S q

lemma shrink_false (S) (x : Circle) : shrink S (false, x) = x := rfl
lemma shrink_true (S) (x : Circle) : shrink S (true, x) =
    Real.exp (-(S/5)) * (x : ℂ) := rfl

lemma z_false (S) (x : Circle) : z S (false, x) = outer S * (x : ℂ) := rfl
lemma z_true (S) (x : Circle) : z S (true, x) = Real.exp (-S) * (x : ℂ) := by
  rw [z, outer, shrink_true, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    show -(4*S/5) + -(S/5) = -S by ring]

lemma continuous_shrink (S) : Continuous (shrink S) := by
  have h : Continuous (fun x : Circle => (x : ℂ)) := continuous_subtype_val
  rw [continuous_prod_of_discrete_left]
  rintro (_ | _)
  · exact h
  · exact continuous_const.mul h

lemma continuous_z (S) : Continuous (z S) :=
  continuous_const.mul (continuous_shrink S)

variable {S : ℝ}

lemma norm_shrink_le_one (h : 0 ≤ S) (q : Phase) : ‖shrink S q‖ ≤ 1 := by
  rcases q with ⟨_ | _, x⟩
  · rw [shrink_false, Circle.norm_coe]
  rw [shrink_true, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg h (by norm_num)))

lemma norm_z_le (h : 0 ≤ S) (q : Phase) : ‖z S q‖ ≤ outer S := by
  rw [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (outer_pos _).le]
  exact mul_le_of_le_one_right (outer_pos _).le (norm_shrink_le_one h q)

lemma norm_z_le_one (h : 0 ≤ S) (q : Phase) : ‖z S q‖ ≤ 1 :=
  (norm_z_le h q).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (div_nonneg (mul_nonneg (by norm_num) h) (by norm_num))))

lemma le_norm_z (h : 0 ≤ S) (q : Phase) : Real.exp (-S) ≤ ‖z S q‖ := by
  rcases q with ⟨_ | _, x⟩
  · rw [z_false, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (outer_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [z_true, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

end Phase

end OAI.NumberTheory.Transcendence.Schanuel.Calibration
