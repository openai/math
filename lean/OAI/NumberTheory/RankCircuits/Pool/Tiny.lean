/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pool.Ratio

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace PoolCross

variable {z : Station} {L H : Slot} (c : z.PoolCross L H)
include c
variable {g : Scale}

theorem depthRatio_tiny (gd : g ≤ z.d) (e : g.Tiny (HitSide.lo.error L H)) :
    z.depthRatio L H =ₐ[z.G.res g.v] 1 := by
  have u : z.G.res (HitSide.lo.error L H) =ₐ[z.G.res g.v] 0 := by rtrop
  trop only [u,c.depthRatio_err]

omit c in theorem highRatio_mod (gd : g ≤ z.d) (l : L.Good g) (h : H.Good g) :
    g.Mod (z.highRatio L H).val := by
  unfold highRatio
  rtrop [(HitSide.lo.reads_of_good l h).depthFactor_mod]


theorem dim_pool_range :
    hitVolume L H ≼ (z.pool L H).dim.val ∧ (z.pool L H).dim.val ≼ hitVolume L H := by
  trop [c.dim_pool_estimate,c.small]

theorem dim_pool_tiny (gd : g ≤ z.d) (e : g.Tiny (HitSide.lo.error L H)) :
    (z.pool L H).dim / z.G.res (hitVolume L H) =ₐ[z.G.res g.v] 1 := by
  have hp : 0 < z.G.res (hitVolume L H) := by rtrop [c.vol_regular]
  have id : ∀ a b : z.G.R, 0 < b → a / b = (a-b)/b + 1 := by
    intro a b h; rw [sub_div,div_self h.ne']; ring
  rw [id _ _ hp]
  rtrop [c.dim_pool_estimate,c.vol_regular]

end PoolCross
end OAI.NumberTheory.RankCircuits.Square.Station
