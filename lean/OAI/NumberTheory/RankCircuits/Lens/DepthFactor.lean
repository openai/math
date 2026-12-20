/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.SlotReading

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace HitSide

/-- Factor converting hit volume to low projection depth. -/
def depthFactor (n : HitSide) (L H : Slot) : ℝˢ :=
  n.pick ((1 + L.t/H.t) / (L.a * L.nu))
    ((1 + H.t/L.t) / (H.a * H.nu))

theorem depthFactor_lo (L H : Slot) :
    lo.depthFactor L H = (1 + L.t/H.t) / (L.a * L.nu) := rfl

theorem depthFactor_hi (L H : Slot) :
    hi.depthFactor L H = (1 + H.t/L.t) / (H.a * H.nu) := rfl

@[legal] theorem legal_depthFactor (n : HitSide) : Legal n.depthFactor := by
  unfold depthFactor; legal

@[trop_trigger depthFactor] theorem depthFactor_pos (n : HitSide) (L H : Slot) :
    0 < n.depthFactor L H := by
  cases n
  · rw [depthFactor_lo]; trop
  · rw [depthFactor_hi]; trop

variable {n : HitSide} {L H : Slot}

theorem Reads.depthFactor_mod {g : Scale} (rd : n.Reads L H g) :
    g.Mod (n.depthFactor L H) := by
  cases n
  · rw [depthFactor_lo]
    rw [Reads,lo_nar] at rd
    trop [L.nu_bounds,L.b_le]
  · rw [depthFactor_hi]
    rw [Reads,hi_nar] at rd
    trop [H.nu_bounds,H.b_le]

theorem Eligible.depth_eq {p : HPrime} (e : n.Eligible L H p) :
    n.depth L H p = n.depthFactor L H * n.dim L H p := by
  have low := (n.low_sub L H p).t
  have high := (n.high_sub L H p).t
  unfold depth hitDepth dim
  cases n
  · rw [e.align.dim_low,e.align.left,depthFactor_lo,lo_low,high]
    field_simp [L.nu_pos.ne',L.a_pos.ne',p.num_pos.ne',H.t_pos.ne']
  · rw [depthFactor_hi,hi_high,hitDim,low]
    field_simp [H.nu_pos.ne',H.a_pos.ne',L.t_pos.ne']
    ring

/-- Sharp depth normalisation on the full low slot. -/
theorem depthFactor_mu (L H : Slot) :
    lo.depthFactor L H * L.mu - 1 ≼ lo.error L H := by
  rw [depthFactor_lo,div_mul_eq_mul_div,mul_div_assoc,add_mul,one_mul]
  have a : L.mu / (L.a * L.nu) - 1 ≼ L.ell := by
    have : 1 ≤ L.mu / (L.a * L.nu) ∧ L.mu / (L.a * L.nu) ≤ 1 + 2*L.ell := by
      constructor
      · rw [le_div_iff₀ (mul_pos L.a_pos L.nu_pos),one_mul,mul_comm]
        exact (le_div_iff₀ L.a_pos).mp L.nu_bounds.2
      · rw [div_le_iff₀ (mul_pos L.a_pos L.nu_pos),← mul_assoc]
        apply le_trans (b := L.b * L.nu)
        · rw [mul_comm]; exact (div_le_iff₀ L.b_pos).mp L.nu_bounds.1
        · apply mul_le_mul_of_nonneg_right _ L.nu_pos.le
          cash [L.rel_width,L.b_le,L.ell_pos]
    trop
  simp only [error,lo_nar,lo_wide]
  trop

end HitSide

namespace Station.LensCross

variable {z : Station} {g : Scale} {n : HitSide} {L H : Slot} {S : HFinset hPrimes}
variable (lc : z.LensCross n L H S)
include lc

theorem depth_eq {p : HPrime} (hp : p ∈ S) :
    z.G.res (n.depth L H p) =
      z.G.res (n.depthFactor L H) * (z.lensObj n L H p).dim := by
  have dG : z.d ≤ z.G := by trop only
  rw [(lc.hit hp).depth_eq,lc.dim_lensObj hp]
  exact Scale.res_mul (lc.reads.depthFactor_mod.mono dG) ((lc.dim_mod hp).1.mono dG)

theorem depth_pos {p : HPrime} (hp : p ∈ S) : 0 < z.G.res (n.depth L H p) := by
  rtrop only [(lc.pairing hp).good le_rfl (lc.reads.hit (lc.hit hp)),lc.has hp]

variable [z.G.Light S]

open Tally

/-- Relative tiny errors sum. -/
theorem sum_tiny (gd : g ≤ z.d) (f : HPrime → z.G.R)
    (h : ∀ p : HPrime, p ∈ S → (f p).val ≺ₐ[g.v] n.dim L H p)
    (lf : Legal f := by legal) :
    (Scale.sumOn S f).val ≺ₐ[g.v] hitVolume L H := by
  have r : TotLittle (z.G.res g.v) (Scale.sumOn S f)
      (Scale.sumOn S fun p => (z.lensObj n L H p).dim) := by
    focus_sum +ae
    intro p hp
    rw [lc.dim_lensObj hp]
    rtrop only [h p hp,gd,lc.dim_mod hp,n.dim_pos L H p]
  rtrop only [r,gd,lc.volume_total,lc.small]

theorem sum_tiny_depth (gd : g ≤ z.d) (rd : n.Reads L H g)
    (f : HPrime → z.G.R)
    (h : ∀ p : HPrime, p ∈ S → (f p).val ≺ₐ[g.v] (z.G.res (n.depth L H p)).val)
    (lf : Legal f := by legal) :
    (Scale.sumOn S f).val ≺ₐ[g.v] hitVolume L H := by
  apply lc.sum_tiny gd f
  intro p hp
  have b : g.Mod ((z.G.res (n.depth L H p)).val / n.dim L H p) :=
    (lc.pairing hp).res_depth_ratio gd (rd.hit (lc.hit hp))
  trop only [h p hp,b,n.dim_pos L H p]

end Station.LensCross
end OAI.NumberTheory.RankCircuits.Square
