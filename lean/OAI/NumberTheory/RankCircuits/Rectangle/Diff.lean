/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Manifest
public import OAI.NumberTheory.RankCircuits.Place.API
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace NF
variable (k : NF)

@[trop_trigger diff] theorem diff_nonneg (p) : 0 ≤ k.diff p := by
  standardize; exact diffLog_nonneg _ _

theorem diff_zero {p} (h : ¬ k.Ram p) : k.diff p = 0 := by
  standardize with h; exact Unram.diffLog_eq h

end NF

namespace Params
variable (z : Params)

theorem sum_diff : hsumOn z.primes (fun p => z.k.diff p) = z.k.rd := by
  have h := z.fits.ram
  standardize with h

  rw [FMeasure.eval_count]
  exact (rdLog_sum _ (fun p hp hr => hp (h p hr))).symm

@[trop_trigger NF.diff] theorem diff_le (p) : z.k.diff p ≤ z.k.rd := by
  by_cases h : z.k.Ram p
  · have hp := z.fits.ram p h
    rw [← sum_diff]
    standardize with hp
    rw [FMeasure.eval_count]
    exact Finset.single_le_sum (fun p _ => diffLog_nonneg _ p) hp
  · rw [z.k.diff_zero h]; exact z.k.rd_nonneg

@[trop_trigger NF.rd] theorem mod_rd : z.u.Mod z.k.rd := z.fits.rd

theorem mod_diff (p) : z.u.Mod (z.k.diff p) := by trop

theorem sum_res_diff :
    Scale.sumOn z.primes (fun p => z.G.res (z.k.diff p)) = z.G.res z.k.rd := by
  rw [Scale.sumOn_res _ (g := fun p => z.k.diff p) (by legal) (fun _ _ => by trop), sum_diff]

end Params
end OAI.NumberTheory.RankCircuits.Square
