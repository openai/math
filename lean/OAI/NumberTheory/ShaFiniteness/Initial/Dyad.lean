module
public import OAI.NumberTheory.ShaFiniteness.Initial.Fits

/-!
# Dyadic thickening
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

namespace Play
open ScaleSeq

private theorem ceiling_pow (s : Stamp) (j : ℤ) (h : s.t = 2 ^ j) (n : ℕ)
    (hj : 0 ≤ n + j) :
    ∃ m : ℕ, ⌈((2^n : ℕ) : ℝ) * s.t⌉₊ = 2^m := by
  refine ⟨(n+j).toNat, ?_⟩
  suffices ((2^n : ℕ) : ℝ) * s.t = ((2^(n+j).toNat : ℕ) : ℝ) by rw [this,Nat.ceil_natCast]
  rw [h]
  push_cast
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num),
    ← zpow_natCast, Int.toNat_of_nonneg hj]

theorem dyad_of_t (u : Play) (s : Stamp) (j : ℤ) (h : s.t = 2 ^ j) :
    u.z.Dyad (lip s) := by
  unfold Params.Dyad
  rw [show u.z.n = 2^Qbits 1000000000 from u.invites.precision]
  have hj : std (- (j : ℝ)) ≤ (Qbits 1000000000 : ℝˢ) := by trop
  standardize with hj
  exact ceiling_pow s j h _ (neg_le_iff_add_nonneg.mp (by exact_mod_cast hj))

theorem thicken (u : Play) (s : Stamp) :
    ∃ t : Stamp, s ≤ t ∧ u.z.Dyad (lip t) ∧ ceiling u.κ t ≤ 4 * ceiling u.κ s := by
  obtain ⟨j,h,k⟩ := exists_mem_Ico_zpow s.t_pos (show (1:ℝ) < 2 by norm_num)
  let t := { s with t := 2^(j+1), t_pos := by positivity }
  have ht : t.t ≤ 2 * s.t := by
    change (2:ℝ)^(j+1) ≤ _
    rw [zpow_add₀ (by norm_num), zpow_one]; linarith
  refine ⟨t,⟨Band.subset_iff.mpr ⟨le_rfl,le_rfl⟩,k.le⟩, u.dyad_of_t t (j+1) rfl, ?_⟩
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.t_pos.le ht 2) u.factor_pos.le)
    s.pos.le).trans ?_
  unfold ceiling
  exact (le_of_eq (by ring))

end OAI.NumberTheory.ShaFiniteness.Init.Play
