module

public import OAI.NumberTheory.Langlands.Tensor.Wlog
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Scaling log prices

Use multiplication by nonnegative coefficients in `WithBot ℝ`.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {x y : ℝ}

theorem coe_mul_bot (hx : x ≠ 0) : (↑x : WithBot ℝ) * ⊥ = ⊥ :=
  WithBot.mul_bot (fun h => hx (WithBot.coe_eq_coe.mp h))

theorem coe_mul_add (x : ℝ) (a b : WithBot ℝ) :
    ↑x * (a+b) = ↑x * a + ↑x * b := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  cases a
  · rw [WithBot.bot_add, coe_mul_bot hx, WithBot.bot_add]
  cases b
  · rw [WithBot.add_bot, coe_mul_bot hx, WithBot.add_bot]
  · exact congrArg _ (mul_add ..)

theorem coe_mul_sum {ι : Type*} (x : ℝ) (s : Finset ι) (f : ι → WithBot ℝ) :
    ↑x * (∑ i ∈ s, f i) = ∑ i ∈ s, ↑x * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, Finset.sum_insert h, coe_mul_add, ih]

theorem coe_add_mul (hx : 0 ≤ x) (hy : 0 ≤ y) (a : WithBot ℝ) :
    ↑(x+y) * a = ↑x * a + ↑y * a := by
  cases a
  · rcases hx.eq_or_lt with e | hx
    · subst x; simp
    rw [coe_mul_bot (add_pos_of_pos_of_nonneg hx hy).ne', coe_mul_bot hx.ne', WithBot.bot_add]
  · exact congrArg _ (add_mul ..)

theorem nat_mul_price (n : ℕ) (a : WithBot ℝ) : ↑n * a = n • a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← ih, ← WithBot.coe_natCast, Nat.cast_succ,
      coe_add_mul (Nat.cast_nonneg _) zero_le_one, WithBot.coe_one, one_mul, WithBot.coe_natCast]

theorem inv_mul_price (hx : x ≠ 0) (a : WithBot ℝ) : ↑(x⁻¹) * (↑x * a) = a := by
  rw [← mul_assoc, ← WithBot.coe_mul, inv_mul_cancel₀ hx, WithBot.coe_one, one_mul]

theorem mul_inv_price (hx : x ≠ 0) (a : WithBot ℝ) : ↑x * (↑(x⁻¹) * a) = a := by
  rw [← mul_assoc, ← WithBot.coe_mul, mul_inv_cancel₀ hx, WithBot.coe_one, one_mul]

theorem wexp_coe_mul (x : ℝ) (a : WithBot ℝ) :
    wexp (↑x * a) = wexp a ^ x := by
  cases a with
  | bot =>
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    rw [coe_mul_bot hx, wexp_bot, Real.zero_rpow hx]
  | coe a =>
    rw [← WithBot.coe_mul, wexp_coe, wexp_coe, mul_comm x a, Real.exp_mul]

theorem wlog_rpow (hx : 0 ≤ x) (y : ℝ) :
    wlog (x ^ y) = ↑y * wlog x := by
  rw [← wexp_inj, wexp_coe_mul, wexp_wlog hx, wexp_wlog (Real.rpow_nonneg hx y)]

open Filter Topology

variable {α : Type*}

theorem tendsto_mul_price {l : Filter α} {a : WithBot ℝ} {f : α → ℝ} {g : α → WithBot ℝ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 a)) (h : a ≠ ⊥ ∨ 0 < x) :
    Tendsto (fun i => ↑(f i) * g i) l (𝓝 (↑x * a)) := by
  rw [embedding_wexp.tendsto_nhds_iff] at hg ⊢
  simp only [Function.comp_def, wexp_coe_mul]
  exact hg.rpow hf (by simpa using h)

variable [TopologicalSpace α]

@[fun_prop]
theorem continuous_mul_price {f : α → ℝ} {g : α → WithBot ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ i, 0 < f i) :
    Continuous (fun i => ↑(f i) * g i) :=
  continuous_iff_continuousAt.mpr fun i =>
    tendsto_mul_price (hf.tendsto i) (hg.tendsto i) (.inr (h i))

theorem continuous_const_mul_price (hx : 0 ≤ x) :
    Continuous (fun a : WithBot ℝ => ↑x * a) := by
  rcases hx.eq_or_lt with e | h
  · subst x; simpa using (continuous_const (y := (0 : WithBot ℝ)))
  · exact continuous_mul_price continuous_const continuous_id (fun _ => h)

end OAI.NumberTheory.Langlands.Tensor
