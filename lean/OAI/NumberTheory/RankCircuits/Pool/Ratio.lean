/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pool.Volume
public import OAI.NumberTheory.RankCircuits.Pool.Dilation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

open Tally

variable {z : Station} {L H : Slot} {p : HPrime}

/-- Crude leakage dilation on high side. -/
def highRatio (z : Station) (L H : Slot) :=
  4 * z.G.res (HitSide.lo.depthFactor L H) * z.G.res H.mu

namespace PoolCross
variable (c : z.PoolCross L H)
include c

theorem highRatio_pos : 0 < z.highRatio L H := by
  have d := c.depthRatio_pos
  unfold depthRatio at d
  unfold highRatio
  have hn : 0 < z.G.res H.mu := by rtrop [c.goodSlots]
  have ln : 0 < z.G.res L.mu := by rtrop [c.goodSlots]
  trop

theorem low_leak (hp : p ∈ z.hits L H) (U T) :
    (z.poolLowCut hp U).leak (z.poolLowCut hp T) ≤
      (z.lensObj .lo L H p).dim * (z.depthRatio L H * (U.leak T / (z.X L).volumeUnit)) := by
  have a := c.low_lip hp U T
  rw [c.depth_eq hp] at a
  rw [c.depthRatio_dim,mul_assoc _ (z.X L).volumeUnit,mul_div_cancel₀ _ (volumeUnit_pos _).ne']
  rw [mul_comm (z.G.res _) _] at a
  rw [← mul_assoc]
  exact a

theorem high_leak (hp : p ∈ z.hits L H) (U T) :
    (z.poolHighCut hp U).leak (z.poolHighCut hp T) ≤
      (z.lensObj .lo L H p).dim * (z.highRatio L H * (U.leak T / (z.X H).volumeUnit)) := by
  have a := c.high_lip hp U T
  rw [c.depth_eq hp] at a
  rw [highRatio,← c.high_unit,mul_assoc _ (z.X H).volumeUnit,mul_div_cancel₀ _ (volumeUnit_pos _).ne']
  rw [← mul_assoc 4, mul_comm (4 * _)] at a
  rw [← mul_assoc]
  exact a

theorem lowCut_dilation (hp : p ∈ z.hits L H) :
    (z.poolLowCut hp).Dilation (z.depthRatio L H) where
  nonneg := c.depthRatio_pos.le
  leak U T := by
    rw [div_le_iff₀' (volumeUnit_pos _),c.lens_unit hp]
    exact c.low_leak hp U T

theorem low_dilation :
    (z.poolLow L H).Dilation (z.depthRatio L H) where
  nonneg := c.depthRatio_pos.le
  leak U T := by
    rw [div_le_iff₀' (volumeUnit_pos _),c.pool_unit,z.poolLow_eq,z.poolLow_eq]
    rw [dim_pi (fun i : z.hitIdx L H => z.lensObj .lo L H (ival i)),
      Sub.leak_pi (fun i => z.lensLowAt .lo L H (ival i) U)
        (fun i => z.lensLowAt .lo L H (ival i) T)]
    focus_sum
    intro i
    exact c.low_leak (z.mem_hits_ival i) U T

theorem highCut_dilation (hp : p ∈ z.hits L H) :
    (z.poolHighCut hp).Dilation (z.highRatio L H) where
  nonneg := c.highRatio_pos.le
  leak U T := by
    rw [div_le_iff₀' (volumeUnit_pos _),c.lens_unit hp]
    exact c.high_leak hp U T

theorem high_dilation :
    (z.poolHigh L H).Dilation (z.highRatio L H) where
  nonneg := c.highRatio_pos.le
  leak U T := by
    rw [div_le_iff₀' (volumeUnit_pos _),c.pool_unit,z.poolHigh_eq,z.poolHigh_eq]
    rw [dim_pi (fun i : z.hitIdx L H => z.lensObj .lo L H (ival i)),
      Sub.leak_pi (fun i => z.lensHighAt .lo L H (ival i) U)
        (fun i => z.lensHighAt .lo L H (ival i) T)]
    focus_sum
    intro i
    exact c.high_leak (z.mem_hits_ival i) U T

end PoolCross
end OAI.NumberTheory.RankCircuits.Square.Station
