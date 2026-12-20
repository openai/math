/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pool.Tiny
public import OAI.NumberTheory.RankCircuits.VF.Pool

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

variable (z : Archive) {s : Slot} (l : Low s)
include l

omit l in theorem gS_le_main_d : gS ≤ z.main.d := by trop only

theorem pool_ratio :
    z.main.depthRatio s hiSlot =ₐ[z.main.G.res gS.v] 1 := by
  exact (z.poolCross l).depthRatio_tiny z.gS_le_main_d (pool_error l)

theorem pool_highRatio : pin.Mod (z.main.highRatio s hiSlot).val := by
  exact Station.PoolCross.highRatio_mod (by trop only) (by trop) (by trop only)


theorem pool_unit :
    (z.Pool s).unit = (z.main.pool s hiSlot).dim := (z.poolCross l).pool_unit

theorem pool_mass :
    (z.Pool s).mass = 1 := mass_volView _ _ (z.pool_unit l)

theorem pool_vol :
    (z.Pool s).unit / z.main.G.res (s.nu * hiSlot.mu) =ₐ[z.main.G.res gS.v] 1 := by
  rw [z.pool_unit l]
  exact (z.poolCross l).dim_pool_tiny z.gS_le_main_d (pool_error l)

theorem pool_vol_range :
    s.nu * hiSlot.mu ≼ (z.Pool s).unit.val ∧
    (z.Pool s).unit.val ≼ s.nu * hiSlot.mu := by
  rw [z.pool_unit l]; exact (z.poolCross l).dim_pool_range

theorem pool_low_dim (U) :
    (z.main.poolLow s hiSlot U).dim / (z.Pool s).unit =ₐ[z.main.G.res gS.v]
      U.dim / z.main.G.res s.mu := by
  rw [← (z.poolCross l).low_unit]
  change (_ / (z.main.pool s hiSlot).volumeUnit) =ₐ[_] _
  trop only [(z.poolCross l).low_dilation.dim U (z.pool_unit l),z.pool_ratio l]

end OAI.NumberTheory.RankCircuits.Archive
