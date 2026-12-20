module

public import OAI.NumberTheory.RankCircuits.SQ.Portal
public import OAI.NumberTheory.RankCircuits.Lens.LensCross

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open HitSide

/-- Working slot for raw/corrected comparisons. -/
@[trop_unfold] abbrev Sail {z : Station} (k : Setup z) (s : Slot) : Prop := s.Good k.f

namespace Sail

variable {z : Station} {k : Setup z} {s : Slot} (hs : k.Sail s)
include hs

theorem live : z.Live s := by trop

theorem err : k.T.Tiny (HitSide.hi.error s k.B) := by
  unfold error
  rw [hi_nar, hi_wide]
  trop

theorem tinyErr : k.T.Tiny (hitVolume s k.B * HitSide.hi.error s k.B) := by
  trop [hs.err]

theorem remote {p : HPrime} (hp : p ∈ HitSide.hi.eligible s k.B) : k.Remote p := by
  unfold Remote
  trop [(mem_eligible.mp hp).num]

theorem cross : z.LensCross .hi s k.B (HitSide.hi.eligible s k.B) :=
  Station.LensCross.of_good
    (Stencil.of_eligible k.effective (by trop [hs.err])) (by trop) (by trop)
    (fun _ hp => (hs.remote hp).has)

theorem reads : HitSide.hi.Reads s k.B k.J := by
  unfold Reads; rw [hi_nar]; trop

omit hs in
theorem hit {i} : k.prime i ∈ HitSide.hi.eligible s k.B ↔ k.Hit s i := by
  rw [mem_eligible, eligible_iff, Hit, HB.subset, fp_a, fp_b, hi_nar, hi_wide]
  rw [mul_comm _ k.B.a, mul_comm _ k.B.b, ← div_eq_mul_inv, ← div_eq_mul_inv]; rfl

theorem tile {i} (h : k.Hit s i) :
    HitSide.hi.low s k.B (k.prime i) = k.low s i := by
  have e := (mem_eligible.mp (hit.mpr h)).tile
  rw [hi_tile,hi_nar] at e
  apply Slot.ext
  · rw [k.low_I]
    apply HB.ext
    · rw [fp_a]; exact e.1.trans (by rw [mul_comm,← div_eq_mul_inv]; rfl)
    · rw [fp_b]; exact e.2.trans (by rw [mul_comm,← div_eq_mul_inv]; rfl)
  · rw [(low_sub ..).t, k.low_t, thick, ite_eq_left h, min_eq_left (by trop)]

theorem gather {S : HFinset hPrimes} [z.G.Light S]
    (h : S ⊆ HitSide.hi.eligible s k.B)
    (f : k.Rix → z.G.R) (g : HPrime → z.G.R)
    (e : ∀ i, f i = if k.prime i ∈ S then g (k.prime i) else 0)
    (lg : Legal g := by legal) :
    Scale.sum f = Scale.sumOn S g := by
  have : z.G.Light k.corr.remote := inferInstance
  have : z.G.Small (ISub (HFinset.pred k.corr.remote)) := inferInstanceAs (z.G.Small k.Rix)
  let q := fun p => if p ∈ S then g p else 0
  have l : Legal q := by unfold q; legal
  calc
    _ = Scale.sum fun i => q (k.prime i) := by rw [funext e]
    _ = Scale.sumOn k.corr.remote q := Scale.sum_subtype (s := k.corr.remote) (fun _ => HFinset.mem_pred) l
    _ = Scale.sumOn S q := Eq.symm (Scale.sumOn_subset (s := S) (t := k.corr.remote) l
      (fun _ hp => mem_remote.mpr (hs.remote (h hp))) (fun _ _ hp => ite_eq_right hp))
    _ = _ := Scale.sumOn_congr S l lg fun _ hp => ite_eq_left hp

end Sail
end OAI.NumberTheory.RankCircuits.SQ.Setup
