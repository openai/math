/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Total
public import OAI.NumberTheory.RankCircuits.Rectangle.LensPage

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

instance {G : Scale} {n : HitSide} {L H : Slot} {S : HFinset hPrimes} [G.Light S]
    {q : ℝˢ} : G.Light (n.across L H S q) :=
  Scale.light_of_subset (t := S) fun _ h => (HitSide.mem_across.mp h).1

namespace Station
open Params Chassis Sheets Plates Trial Factory

namespace Pairing
variable {z : Station} {s t : Slot} {p : HPrime} {k : ℕˢ}

theorem _root_.OAI.NumberTheory.RankCircuits.Square.Params.Pairing.dim_exact (h : z.Pairing s t p k) :
    (z.Lens s t p).dim.val =ₐ[z.G.v] hitDim s t p := by
  have e : (z.Lens s t p).dim = z.G.res (hitDim s t p) := z.dim_Lens h
  rtrop [h.dim_mod]

end Pairing

namespace LensCross
variable {z : Station} {n : HitSide} {L H : Slot} {S : HFinset hPrimes}
variable (lc : z.LensCross n L H S)
include lc

/-- On any subset, sum of lens lengths. -/
theorem volume_subset {T : HFinset hPrimes} [z.G.Light T] (sub : T ⊆ S) :
    (Scale.sumOn T fun p => (z.Lens (n.low L H p) (n.high L H p) p).dim).val
      =ₐ[z.G.v] hsumOn T (n.dim L H) := by
  apply AlmostEq.symm
  refine reval_approx_on (g:=n.dim L H)
    (f:=fun p => (z.Lens (n.low L H p) (n.high L H p) p).dim) (HMeasure.count T) (by legal) ?_
  rw [HMeasure.supp_count]
  intro p hp
  exact (lc.pairing (sub hp)).dim_exact.symm


variable [z.G.Light S]

theorem volume_inside {l r} (c : (n.wide L H).Cell l r) :
    (Scale.sumOn (n.inside L H S l r)
      fun p => (z.Lens (n.low L H p) (n.high L H p) p).dim).val -
      L.nuOn (n.pick L.a l) (n.pick L.b r) * H.muOn (n.pick l H.a) (n.pick r H.b)
    ≼ hitVolume L H * n.error L H := by
  have sub : n.inside L H S l r ⊆ S := fun _ hp => (HitSide.mem_inside.mp hp).1
  trop [lc.volume_subset sub,lc.toStencil.dim_inside c,lc.vol_regular,lc.err_regular]

theorem volume_total :
    (Scale.sumOn S fun p => (z.Lens (n.low L H p) (n.high L H p) p).dim).val -
        hitVolume L H ≼ hitVolume L H * n.error L H := by
  trop [lc.volume_subset (T:=S) (fun _ hp => hp), lc.toStencil.dim_total,
    lc.vol_regular, lc.err_regular]

theorem volume_across (q : ℝˢ) :
    (Scale.sumOn (n.across L H S q)
      fun p => (z.Lens (n.low L H p) (n.high L H p) p).dim).val
    ≼ hitVolume L H * n.error L H := by
  have sub : n.across L H S q ⊆ S := fun _ hp => (HitSide.mem_across.mp hp).1
  trop [lc.volume_subset sub,lc.toStencil.dim_across q,lc.vol_regular,lc.err_regular]

end LensCross
end Station
end OAI.NumberTheory.RankCircuits.Square
