module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill.Detect

import OAI.NumberTheory.Langlands.Layout.Align
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request.PrimeDot

/-!
# Budgets for layout errors

The slot defect δ is already tiny. The resulting error for growing squares,
even with a large safety factor, fits into H/T² (the allowance to
represent low vertices by layouts). Finally, a large multiple even of
this fits in H/T.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill

open Real Restr Incidence

variable (d : Drill)

@[expose] def purse := d.H / d.T^2

theorem δ_nonneg : 0 ≤ d.δ := d.slot.defect_nonneg _

namespace Valid

variable {d} (hd : d.Valid)
include hd

theorem purse_nonneg : 0 ≤ d.purse :=
  div_nonneg hd.H0 (sq_nonneg _)

theorem δ_le : d.δ ≤ d.error := by
  have : 0 < d.T := hd.T0
  have : 0 ≤ d.R.ε := by
    change 0 ≤ d.T ^ 200 * (d.T ^ 512)⁻¹
    positivity
  exact le_add_of_nonneg_left (mul_nonneg this hd.H0)

theorem error_nonneg : 0 ≤ d.error := d.δ_nonneg.trans hd.δ_le

private theorem δ_small : d.δ ≤ d.H / d.T ^ 256 := by
  apply le_trans (hd.packs.slot_defect hd.contact)
  let u := d.Q.highOrd d.H
  let n := d.W.n d.v
  let E := exp d.Q.I.hi
  have hn : 0 < n := d.r.n_pos d.v
  have hn' : n ≤ 1 := d.r.n_le_one d.v
  have ht := hd.T0
  have h100 : 100 ≤ d.T := le_trans (by norm_num) hd.T_min
  have he : u * E ≤ (d.T ^ 1024)⁻¹ := by
    simpa using hd.fits.deep' ht (by decide : 1 ≤ 3)
  calc
    100 * n * d.H * u * d.T * E =
        d.H * (100 * n * d.T * (u * E)) := by ring
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ hd.H0
      apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
      apply le_trans (b := d.T * 1 * d.T * (d.T ^ 1024)⁻¹)
      · gcongr
      rw [mul_one, ← sq, ← one_div (d.T ^ 256), le_div_iff₀ (by positivity),
        mul_right_comm, ← pow_add, mul_inv_le_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ hd.T1 (by decide)

theorem error_small : 1000000 * d.error ≤ d.purse := by
  have ht := hd.T0
  have he : d.R.ε ≤ (d.T ^ 256)⁻¹ := scale_ε hd.T1
  have he' : d.error ≤ 2 * (d.H / d.T ^ 256) := by
    rw [error, two_mul]
    exact add_le_add (by rw [mul_comm, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left he hd.H0)
      hd.δ_small
  apply le_trans (mul_le_mul_of_nonneg_left he' (by norm_num))
  rw [← mul_assoc, purse, div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hd.H0
  rw [← one_div (d.T ^ 2), le_div_iff₀ (by positivity),
    mul_right_comm, mul_inv_le_iff₀ (by positivity), one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show 1000000 * 2 ≤ d.T from le_trans (by norm_num) hd.T_min) (by positivity))
  rw [← pow_succ']
  exact pow_le_pow_right₀ hd.T1 (by decide)

theorem purse_small : 1000000 * d.purse ≤ d.H / d.T := by
  have ht := hd.T0
  rw [purse, sq, div_mul_eq_div_div]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show 1000000 ≤ d.T from le_trans (by norm_num) hd.T_min)
    (div_nonneg (div_nonneg hd.H0 ht.le) ht.le))
  rw [mul_div_cancel₀ _ ht.ne']

theorem error_purse : d.error ≤ d.purse := by
  linarith only [hd.error_small, hd.error_nonneg]

end Valid

end OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill
