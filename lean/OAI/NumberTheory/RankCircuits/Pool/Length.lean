/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pool.Tiny

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096


private theorem scale_err {G : Scale} {a b A B : G.R} {c d e : ℝˢ}
    (h : a.val - c * b.val ≼ d * e)
    (j : A.val - c * B.val ≼ d * e)
    (k : d ≼ A.val)
    (pos : A ≠ 0) (pos' : B ≠ 0) (le : b ≼ B)
    (reg : G.Mod e⁻¹) (sm : e ≺ 1) :
    a / A - b / B ≼ G.res e := by
  change (a/A-b/B).val ≼ (G.res e).val
  rw [Scale.R.val_sub,Scale.R.val_div,Scale.R.val_div]
  rw [show a.val / A.val - b.val / B.val =
    ((a.val - c * b.val) - (A.val - c * B.val)*(b.val/B.val))/A.val from ?_]
  · rtrop
  · field_simp [show A.val ≠ 0 by rtrop only [pos],
      show B.val ≠ 0 by rtrop only [pos']]
    ring

namespace PoolCross

variable {z : Station} {L H : Slot} (c : z.PoolCross L H)
variable {f : Scale}

include c

theorem high_dim_err
    (fd : f ≤ z.d) (rd : HitSide.lo.Reads L H f)
    (logs : ∀ p : HPrime, p ∈ z.hits L H → f.Mod p.log)
    {U} (st : z.Stable H f U) :
    (z.poolHigh L H U).dim.val - L.nu * U.dim.val
      ≼ hitVolume L H * HitSide.lo.error L H := by
  rw [z.poolHigh_eq,Sub.dim_pi (fun i => z.lensHighAt .lo L H (ival i) U)]
  rw [z.sum_hitIdx _ _ (fun p => (z.lensHighAt .lo L H p U).dim)]
  exact (c.highRead fd rd logs U (fun _ => st.split) st.scalar).total

theorem high_length_err
    (fd : f ≤ z.d) (rd : HitSide.lo.Reads L H f)
    (logs : ∀ p : HPrime, p ∈ z.hits L H → f.Mod p.log)
    {U} (st : z.Stable H f U) :
    (z.poolHigh L H U).dim / (z.pool L H).volumeUnit - U.dim / (z.X H).volumeUnit
      ≼ z.G.res (HitSide.lo.error L H) := by
  apply scale_err (c.high_dim_err fd rd logs st) _ _ (volumeUnit_pos _).ne' (volumeUnit_pos _).ne'
    (by trop only [U.dim_nonneg,U.dim_le.trans (dim_le_volumeUnit _)])
    (c.err_regular.2.mono (by trop only)) c.small
  · rw [c.pool_unit,c.high_dim]
    simpa only [CutMap.top,Sub.dim_top] using c.high_dim_err fd rd logs StableFor.top
  · rw [c.pool_unit]; exact c.dim_pool_range.1

theorem low_length_err (U) :
    (z.poolLow L H U).dim / (z.pool L H).volumeUnit - U.dim / (z.X L).volumeUnit
      ≼ z.G.res (HitSide.lo.error L H) := by
  trop only [c.low_dilation.dim U c.pool_unit,c.depthRatio_err]

end PoolCross
end OAI.NumberTheory.RankCircuits.Square.Station
