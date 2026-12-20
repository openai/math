/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Cost
public import OAI.NumberTheory.RankCircuits.Pool.Flags
public import OAI.NumberTheory.RankCircuits.Flags.VolView

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

section
variable (z : Archive)

/-- Pool view at Tunnel precision. -/
abbrev Pool (s : Slot) : z.main.H.View gS :=
  (z.main.pool s hiSlot).volView gS (by trop)

@[legal] theorem legal_Pool : Legal z.Pool := by unfold Pool; legal

example (s : Slot) : z.main.G.Small (z.main.hitIdx s hiSlot) := inferInstance

end

variable {s : Slot} {p : HPrime}

theorem pool_error (l : Low s) : gS.Tiny (HitSide.lo.error s hiSlot) := by
  unfold HitSide.error
  change gS.Tiny (s.ell / hiSlot.ell + _ + _ + _ / s.ell)
  trop

theorem pool_num (l : Low s) (h : HitSide.lo.Eligible s hiSlot p) :
    (wickRatio⁻¹)^8 ≤ p.num ∧ p.num ≤ Q 20000001 := by trop [h.num]

variable (z : Archive)

theorem poolCross (l : Low s) : z.main.PoolCross s hiSlot :=
  z.main.poolCross_of z.effective (by trop) z.main_slots
    (by trop [pool_error l])
    (fun p hp => (z.main_primes p).mpr (by trop [pool_num l hp]))

theorem pool_hits_num (l : Low s) (hp : p ∈ z.main.hits s hiSlot) :
    (wickRatio⁻¹)^8 ≤ p.num ∧ p.num ≤ Q 20000001 :=
  pool_num l (z.main.hits_eligible hp)

theorem pool_test (l : Low s) (hp : p ∈ z.main.hits s hiSlot) :
    TestPrime z.E p :=
  z.main_test p (z.main.hits_has hp) (by trop [z.pool_hits_num l hp])

variable [PlaceAPI]

theorem pool_pays (l : Low s) (hp : p ∈ z.main.hits s hiSlot) :
    p ∈ z.vf.roof.pays :=
  (z.vf.pays_iff p).mpr ⟨z.main.hits_has hp,fun h => by trop [h.1,z.pool_hits_num l hp]⟩

theorem pool_coat (l : Low s) (hp : p ∈ z.main.hits s hiSlot) :
    z.vf.coat p = .canon := z.vf.coat_big (by trop [z.pool_hits_num l hp])

end OAI.NumberTheory.RankCircuits.Archive
