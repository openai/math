/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Ranges
public import OAI.NumberTheory.RankCircuits.Pool.Flags

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

/-- Shift k carries a VF Low slot L to radial subslot T of a main slot H. -/
structure Arrival (z : Archive) (L T H : Slot) (p : HPrime) (k : ℕˢ) : Prop where
  low : Low L
  main : H.Good gS
  sub : T.RadSub H
  pair : z.main.Pairing L T p k

variable {z : Archive} {L T H : Slot} {p : HPrime} {k : ℕˢ}

namespace Arrival
variable (a : Arrival z L T H p k)
include a

theorem good_low : L.Good pin := by trop [a.low]

theorem good_high : H.Good pin := by trop [a.main]

theorem good_tile : T.Good pin := by
  trop [a.main, a.sub, a.pair.align.ell, a.low]

theorem live : z.main.Live H := z.main.live (by trop [a.main])

theorem p_mod : pin.Mod p.num := by
  have : p.num ≤ p.num ^ k := by
    have o := a.pair.pos
    have r : 1 ≤ p.num := by trop
    standardize with o r
    exact le_self_pow₀ r o.ne'
  trop [a.pair.left,a.good_tile,a.good_low]

theorem log : pin.Mod p.log := by trop [a.p_mod]

theorem volume :
    pin.Mod (hitDim L T p) ∧ wickRatio ^ 3 ≺ hitDim L T p := by
  trop [a.log,a.low,a.main,a.sub,a.pair.align.ell]

theorem sized : Sized (hitDim L T p) := by trop [a.volume]

theorem error_low : gS.Tiny (L.ell + L.t / T.t) := by
  trop [a.low,a.main,a.sub]

theorem error_high :
    gS.Tiny (T.ell + T.t / ((p.num ^ k)*L.t)) := by
  trop [a.low,a.main,a.sub,a.pair.align.ell,a.pair.left]

theorem reads : HitReads L T pin := by trop [a.good_low,a.good_tile]


theorem dim_lens : (z.main.Lens L T p).dim = z.main.G.res (hitDim L T p) :=
  z.main.dim_Lens a.pair

theorem unit_lens : (z.main.Lens L T p).volumeUnit = (z.main.Lens L T p).dim := by
  rw [volumeUnit_eq, a.dim_lens]
  rw [a.dim_lens]
  rtrop only [a.volume]

/-- Shorthand for loCut with whole low. -/
abbrev lo := z.main.loCut a.pair a.pair.low le_rfl

/-- Shorthand for hiCut through tile. -/
abbrev hi := z.main.hiCut a.pair a.live a.sub.le

theorem lo_apply (U) :
    a.lo U = (z.main.lo L T p).image (z.main.paint L p .canon U) := by
  rw [lo,z.main.loCut_eq,Plates.loOn,
    z.main.resY_self a.pair.low a.pair.has z.main.valid_canon]
  simp

theorem hi_apply (U) :
    a.hi U = (z.main.hiOn L T H p).image (z.main.paint H p .canon U) := rfl

end Arrival
end OAI.NumberTheory.RankCircuits.VF
