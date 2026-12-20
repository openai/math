/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Expense
public import OAI.NumberTheory.RankCircuits.VF.Ratio
public import OAI.NumberTheory.RankCircuits.Pool.Length

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

theorem pool_error_small {s} (l : Low s) : brisk.Tiny (HitSide.lo.error s hiSlot) := by
  unfold HitSide.error
  change brisk.Tiny (s.ell / hiSlot.ell + _ + _ + _ / s.ell)
  trop

theorem pool_error_tiny (z : Archive) {s} (l : Low s) :
    z.main.G.res (HitSide.lo.error s hiSlot) =ₐ[z.main.G.res brisk.v] 0 := by
  have h := pool_error_small l
  have h' := Scale.res_approx (G:=z.main.G) (x:=HitSide.lo.error s hiSlot) (by trop -triggers)
  rtrop -triggers only [h,h',edge_v (brisk_G z),brisk_G z]

theorem pool_logs (z : Archive) {s} (l : Low s) (p : HPrime) (hp : p ∈ z.main.hits s hiSlot) :
    pin.Mod p.log := by
  trop only [z.pool_hits_num l hp]

namespace Region

variable {z : Archive} {a : Flank} (r : Region z a)

theorem send_length {U} (h : z.main.Stable r.slot pin U) :
    (r.send U).dim / (z.Pool r.s).unit =ₐ[z.main.G.res brisk.v]
      U.dim / (z.main.X r.slot).volumeUnit := by
  have e :
      (r.send U).dim / (z.Pool r.s).unit - U.dim / (z.main.X r.slot).volumeUnit
        ≼ z.main.G.res (HitSide.lo.error r.s hiSlot) := by
    cases a
    · exact (z.poolCross r.low).low_length_err _
    · exact (z.poolCross r.low).high_length_err (pin_d z)
        (HitSide.lo.reads_of_good (by trop only [r.low.good]) r.slot_good)
        (pool_logs z r.low) h
  trop only [e,pool_error_tiny z r.low]

theorem volume_unit :
    (z.main.X r.slot).volumeUnit = z.main.G.res r.slot.mu := by
  cases a
  · exact (z.poolCross r.low).low_unit
  · exact (z.poolCross r.low).high_unit

theorem base_tiny :
    r.base / (z.Pool r.s).unit =ₐ[z.main.G.res brisk.v] 0 := by
  rtrop -triggers only [r.geometry.2.2.2.1,r.base_pin,z.pool_vol_range r.low,edge_v (brisk_G z)]

theorem Brisk.length [PlaceAPI] [SQ.Passage] {r : Region z a} {U} (u : r.Brisk U) :
    (r.send U).dim / (z.Pool r.s).unit =ₐ[z.main.G.res brisk.v]
      U.dim / (z.main.X r.slot).volumeUnit :=
  r.send_length (u.stable.weaken (pin_f z))

end Region
end OAI.NumberTheory.RankCircuits.VF
