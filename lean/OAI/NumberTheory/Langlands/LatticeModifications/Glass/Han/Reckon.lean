module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Han.Royalty
public import OAI.NumberTheory.Langlands.LatticeModifications.SimplexDefs
public import Mathlib.Analysis.SpecialFunctions.Exp
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Gamma

/-!
# Recovering factorial normalization from pressure royalties
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Han

set_option autoImplicit false

open Finset Filter Crystal.Singer
open scoped Topology

variable {δ : ℝ} (d : ℕ)

/-- Right-end gamma rectangle, shifted one mesh step. -/
private lemma rectangle (hd : 0 < δ) {b : ℝ} (hb : 0 ≤ b) (i : ℕ) :
    (gamma d (i * δ) - gamma d ((i + 1 : ℕ) * δ)) * (d.factorial * Real.exp (-δ) * b) ≤
      (score δ i) ^ d * (Real.exp (-score δ i) * b - Real.exp (-score δ (i + 1)) * b) := by
  have hi : 0 ≤ (i : ℝ) * δ := by positivity
  have h : (i : ℝ) * δ ≤ (i + 1 : ℕ) * δ := by gcongr; omega
  refine (mul_le_mul_of_nonneg_right (gamma_drop d hi h).2 (by positivity)).trans_eq ?_
  have e j : Real.exp (- score δ j) = Real.exp (-(j * δ)) * Real.exp (-δ) := by
    rw [← Real.exp_add, score, add_mul, one_mul, neg_add]
  rw [e, e, score]
  push_cast
  have hf : 0 < (d.factorial : ℝ) := by positivity
  field_simp

private lemma via_right (x : ℝ) (f g : ℝ → ℝ) (cf : ContinuousAt f x)
    (cg : ContinuousAt g x) (h : ∀ y > x, f y ≤ g y) :
    f x ≤ g x := by
  apply le_of_tendsto_of_tendsto
    (cf.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi x)))
    (cg.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] using h

lemma factorial_billed {b cost : ℝ} (hb : 0 ≤ b)
    (bill : ∀ δ > 0, ∀ n, royalty n d δ (fun t => Real.exp (-t) * b) ≤ cost) :
    d.factorial * b ≤ cost := by
  have h (δ : ℝ) (hd : 0 < δ) : d.factorial * Real.exp (-δ) * b ≤ cost := by
    have lim := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_gamma d).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hd))
    rw [sub_zero] at lim
    rw [← one_mul ((d.factorial : ℝ) * _ * _)]
    apply le_of_tendsto (lim.mul_const _)
    refine .of_forall fun n => le_trans ?_ (bill δ hd n)
    have rect := sum_le_sum (s := range n) fun i _ => rectangle d hd hb i
    rw [← sum_mul, sum_range_sub' (fun i => gamma d (i * δ)), Nat.cast_zero, zero_mul, gamma_zero] at rect
    exact rect
  simpa using via_right 0 (fun δ => d.factorial * Real.exp (-δ) * b)
    (fun _ => cost) (by fun_prop) continuousAt_const h

variable {ι : Type*} [Fintype ι]

/-- The density is sharply bounded at every tested axis tuple. -/
lemma calibrate_factor {z : ι → ℝ} (hz : ∀ i, 0 < z i) {b cost : ℝ} (hb : 0 ≤ b)
    (bill : ∀ h > 1, ∀ H > h, ∀ δ > 0, ∀ n,
      royalty n (Fintype.card ι) δ
          (fun t => Real.exp (-t) * (b * (simplexCall z h - simplexCall z 1))) ≤
        cost * H ^ Fintype.card ι * (H - 1)) :
    b ≤ cost * ∏ i, z i := by
  let d := Fintype.card ι
  let Z := ∏ i, z i
  have zp : 0 < Z := prod_pos fun _ _ => hz _
  suffices ∀ h > (1 : ℝ), b / Z ≤ cost * h ^ d by
    apply (div_le_iff₀ zp).mp
    simpa using via_right 1 (fun _ => b / Z) (fun h => cost * h ^ d) continuousAt_const (by fun_prop) this
  intro h hh
  let diff := simplexCall z h - simplexCall z 1
  have fac : (0 : ℝ) < d.factorial := by positivity
  have lower : (h - 1) / d.factorial / Z ≤ diff := by
    unfold diff simplexCall
    dsimp only
    rw [max_eq_left (by linarith : 0 ≤ h), max_eq_left zero_le_one,
      one_pow, ← sub_div, ← sub_div]
    apply div_le_div_of_nonneg_right _ zp.le
    have a := one_add_mul_sub_le_pow (by linarith : -1 ≤ h) (d + 1)
    change _ ≤ (h ^ (d + 1) - 1) / (d + 1).factorial
    rw [Nat.factorial_succ, Nat.cast_mul, ← div_div]
    apply div_le_div_of_nonneg_right _ fac.le
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact le_sub_iff_add_le'.mpr a
  have bid : ∀ H > h, b / Z * (h - 1) ≤ cost * H ^ d * (H - 1) := by
    intro H high
    have nd : 0 ≤ diff := le_trans (by have := sub_pos.mpr hh; positivity) lower
    calc
      _ = d.factorial * (b * ((h - 1) / d.factorial / Z)) := by field_simp
      _ ≤ d.factorial * (b * diff) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lower hb) fac.le
      _ ≤ _ := factorial_billed d (mul_nonneg hb nd) (bill h hh H high)
  exact le_of_mul_le_mul_right (via_right h (fun _ => b / Z * (h - 1)) (fun H => cost * H ^ d * (H - 1))
    continuousAt_const (by fun_prop) bid) (sub_pos.mpr hh)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Han
