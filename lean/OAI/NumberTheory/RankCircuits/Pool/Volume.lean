/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pool.Flags
public import OAI.NumberTheory.RankCircuits.Lens.DepthFactor
public import OAI.NumberTheory.RankCircuits.SQ.RawPts

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station

open Tally
open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

variable {z : Station} {L H : Slot} {p : HPrime}

variable (z L H) in
theorem sum_hitIdx (f : HPrime → z.G.R) (hf : Legal f := by legal) :
    Scale.sum (fun i : z.hitIdx L H => f (ival i)) = Scale.sumOn (z.hits L H) f := by
  have := z.G.small_hFinite (z.hitIdx L H)
  exact Scale.sumOn_bij ival (by legal) (fun x _ => z.mem_hits_ival x)
    (fun _ _ _ _ => ival_inj)
    (fun i hi => ⟨isub i (HFinset.mem_pred.mpr hi),HFinset.mem_univ _,ival_isub ..⟩)
    hf (fun _ _ => rfl)


variable (z L H) in
theorem dim_pool :
    (z.pool L H).dim = Scale.sumOn (z.hits L H) (fun p => (z.lensObj .lo L H p).dim) := by
  rw [dim_pi (fun i => z.lensObj .lo L H (ival i))]
  exact z.sum_hitIdx L H (fun p => (z.lensObj .lo L H p).dim)

namespace PoolCross
variable (c : z.PoolCross L H)
include c

theorem dim_pool_estimate :
    (z.pool L H).dim.val - hitVolume L H ≼ hitVolume L H * HitSide.lo.error L H := by
  rw [z.dim_pool]
  exact c.volume_total

theorem pool_unit : (z.pool L H).volumeUnit = (z.pool L H).dim := by
  apply volumeUnit_eq
  rtrop only [c.dim_pool_estimate,c.vol_regular,c.small]

theorem dim_pool_pos : 0 < (z.pool L H).dim := c.pool_unit ▸ volumeUnit_pos _

theorem exists_hit : ∃ p, p ∈ z.hits L H := by
  by_contra! no
  have d := c.dim_pool_pos
  rw [z.dim_pool] at d
  apply d.ne'
  focus_sum +ae
  intro p hp
  exact (no p hp).elim

theorem low_dim : (z.X L).volumeUnit = (z.X L).dim := by
  apply volumeUnit_eq; rw [z.dim_X c.low]; rtrop [c.goodSlots]

theorem high_dim : (z.X H).volumeUnit = (z.X H).dim := by
  apply volumeUnit_eq; rw [z.dim_X c.high]; rtrop [c.goodSlots]

theorem low_unit : (z.X L).volumeUnit = z.G.res L.mu := by rw [c.low_dim,z.dim_X c.low]
theorem high_unit : (z.X H).volumeUnit = z.G.res H.mu := by rw [c.high_dim,z.dim_X c.high]

theorem lens_unit (hp : p ∈ z.hits L H) :
    (z.lensObj .lo L H p).volumeUnit = (z.lensObj .lo L H p).dim := by
  apply volumeUnit_eq; rw [c.dim_lensObj hp]; rtrop [c.dim_mod hp,HitSide.lo.dim_pos L H p]

end PoolCross

variable (z L H)

/-- Relative depth factor, low leakage constant. -/
def depthRatio := z.G.res (HitSide.lo.depthFactor L H) * z.G.res L.mu

namespace PoolCross
variable {z L H} (c : z.PoolCross L H)
include c

theorem depthRatio_err :
    z.depthRatio L H - 1 ≼ z.G.res (HitSide.lo.error L H) := by
  unfold depthRatio
  have a := c.goodSlots
  have b := c.reads.depthFactor_mod
  rw [← Scale.res_mul (by trop) (by trop), ← Scale.res_one (G := z.G),
    ← Scale.res_sub (by trop) (by trop)]
  rtrop [c.err_regular,c.small,HitSide.depthFactor_mu L H]

theorem depthRatio_pos : 0 < z.depthRatio L H := by
  trop only [c.depthRatio_err, show z.G.res (HitSide.lo.error L H) ≺ 1 by rtrop [c.small]]


theorem depthRatio_dim :
    z.depthRatio L H = z.G.res (HitSide.lo.depthFactor L H) * (z.X L).volumeUnit := by
  rw [c.low_unit]; rfl

end PoolCross

end OAI.NumberTheory.RankCircuits.Square.Station
