module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.JetLifting
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Rounding

Elementary scalar approximation to feed tinting.

p-adic digit step adapted with modifications from OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs.Local
(`digit_exists`), there further credits: OAI.NumberTheory.Transcendence.PeriodRelations.Freq.Tuner,
Mathlib.NumberTheory.Padics.ProperSpace;
latter: Copyright (c) 2024 Jou Glasheen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jou Glasheen, Kevin Buzzard

Part of MapConcentration (map concentration). This adapts earlier OpenAI proofs using Lean and Mathlib.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration

open Budget

variable (B : Budget)

public theorem scaledIntegerApprox_real : ScaledIntegerApprox B ℝ := by
  let θ := B (-200)
  have pos : 0 < θ := B.pos _
  refine ⟨θ, fun x hx => ?_⟩
  let y := θ⁻¹ * x
  let z := ⌊y⌋
  have close : ‖(z : ℝ) - y‖ ≤ 1 := by
    rw [norm_sub_rev, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (Int.fract_lt_one _).le
  have low : B.OK 200 θ⁻¹ := OK.inv (by rw [Real.norm_eq_abs, abs_of_pos pos])
  refine ⟨z, ?_, ?_⟩
  · have high := (OK.unit close).add (low.mul hx)
    have eq : θ⁻¹ * x = y := rfl
    rw [eq, sub_add_cancel] at high
    exact (high.mono (by decide)).of le_rfl
  · rw [show θ * z - x = θ * ((z : ℝ) - y) from by
      unfold y; rw [mul_sub, mul_inv_cancel_left₀ pos.ne']]
    rw [OK, norm_mul, Real.norm_of_nonneg pos.le]
    exact mul_le_of_le_one_right pos.le close

public theorem scaledIntegerApprox_padic (p : ℕ) [Fact p.Prime] (small : p ≤ B 1) :
    ScaledIntegerApprox B ℚ_[p] := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pv : ‖(p : ℚ_[p])⁻¹‖ = p := by rw [norm_inv, Padic.norm_p, inv_inv]
  obtain ⟨θ, ne, lo, hi⟩ := B.scalars
    (c := (p : ℚ_[p])⁻¹) (pv.symm ▸ hp) (pv.symm ▸ small) 122
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (x := B 322)
    (B.zero ▸ B.mono (by decide)) hp
  refine ⟨θ, fun x hx => ?_⟩
  let y := θ⁻¹ * x
  let u : ℤ_[p] := ⟨y, ((OK.inv lo).mul hx).le_one⟩
  let z : ℤ := u.appr (k + 1)
  have close : B.OK (-322) ((z : ℚ_[p]) - y) := by
    rw [OK, norm_sub_rev, B.neg]
    apply le_trans _ (inv_anti₀ (B.pos _) hk'.le)
    have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (u.appr_spec (k + 1))
    change ‖((u - (u.appr (k + 1) : ℤ_[p])) : ℚ_[p])‖ ≤ _ at h
    rw [zpow_neg, zpow_natCast] at h
    simpa [u, z] using h
  refine ⟨z, ?_, ?_⟩
  · have hz : ‖z‖ ≤ (p : ℝ) ^ (k + 1) := by
      rw [Int.norm_natCast]
      exact_mod_cast (u.appr_lt (k + 1)).le
    rw [pow_succ] at hz
    exact hz.trans ((mul_le_mul hk small (by positivity) (B.pos _).le).trans
      (by rw [← B.add]; exact B.mono (by decide)))
  · have h := hi.mul close
    unfold y at h
    rw [mul_sub, mul_inv_cancel_left₀ ne] at h
    exact h

end OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration
