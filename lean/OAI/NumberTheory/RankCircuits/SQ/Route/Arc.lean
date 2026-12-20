/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Route.Socket

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes

variable {z : Station} {k : Setup z}

variable {L H s t : Slot} {p : HPrime} {n : ℕˢ}

/-- Common depth per prime and pair of cards. -/
def arcDepth (z : Station) (p : HPrime) (L H : Slot) :=
  4 * z.G.res (hitDepth L H p)

/-- A pairing on a sub-interval of each slot. -/
structure Arc (k : Setup z) (p : HPrime) (n : ℕˢ) (L H s t : Slot) : Prop where
  pair : z.Pairing s t p n
  lit : k.Lit p
  subLow : s.RadSub L
  subHigh : t.RadSub H
  goodLow : L.Good k.g
  goodHigh : H.Good k.g

theorem arcDepth_bounds (lit : k.Lit p) (g : L.Good k.g) (g' : H.Good k.g) :
    0 ≤ arcDepth z p L H ∧ k.g.Mod (arcDepth z p L H) := by
  unfold arcDepth
  constructor <;> xrtrop only [lit.bounded,g,g']

namespace Arc
variable (h : k.Arc p n L H s t)
include h

theorem lowLive : z.Live L := by xtrop only [h.goodLow]
theorem highLive : z.Live H := by xtrop only [h.goodHigh]

theorem bounds : 0 ≤ arcDepth z p L H ∧ k.g.Mod (arcDepth z p L H) :=
  arcDepth_bounds h.lit h.goodLow h.goodHigh

theorem thick :
    0 ≤ z.G.res (hitDepth s t p) ∧
    4 * z.G.res (hitDepth s t p) ≤ arcDepth z p L H := by
  obtain ⟨_,st⟩ := (s.le_def L).mp h.subLow.le
  obtain ⟨a,tt⟩ := (t.le_def H).mp h.subHigh.le
  have b := (HB.subset.mp a).1
  unfold arcDepth
  constructor <;>
    xrtrop only [h.goodLow,h.goodHigh,h.lit.bounded,b,st,tt]

def low : k.Socket p L (z.Lens s t p) where
  l := s.a
  r := s.b
  span := s.lt.le
  depth := arcDepth z p L H
  view := z.loCut h.pair h.lowLive h.subLow.le
  tap := z.loOn s t L p
  read _ := rfl
  slice := (z.lowProjection h.pair h.lowLive h.subLow).slice
  roll := by
    have b : z.G.res (hitDepth s t p) ≤ arcDepth z p L H := by linarith [h.thick]
    exact (rollIm_anti _ b).trans (z.lowProjection h.pair h.lowLive h.subLow).upper
  bounds := h.bounds
  lit := h.lit
  good := h.goodLow

def high : k.Socket p H (z.Lens s t p) where
  l := t.a
  r := t.b
  span := t.lt.le
  depth := arcDepth z p L H
  view := z.hiCut h.pair h.highLive h.subHigh.le
  tap := z.hiOn s t H p
  read _ := rfl
  slice := (z.highProjection h.pair h.highLive h.subHigh).slice
  roll := by
    have v := z.vlModel h.highLive h.lit.has z.valid_canon
    exact (rollIm_anti _ h.thick.2).trans
      ((z.highProjection h.pair h.highLive h.subHigh).roll_le
        v.toVLShape v.hot h.subHigh)
  bounds := h.bounds
  lit := h.lit
  good := h.goodHigh

theorem sync : h.low.feed = h.high.feed := by
  have w : z.Width k.W.v := by xtrop
  have i := z.integralAt_powMat_other h.lit.away.symm (-(k.offset : ℤˢ))
  have ok := z.okLocal_vertical.mpr i
  obtain ⟨el,eh⟩ := z.beam_commOn h.pair h.lowLive h.subLow.le h.highLive h.subHigh.le
    ok ok (z.coherent_vertical ..) (z.coherent_vertical ..) (by standardize; intros; rfl)
  change (z.loOn _ _ _ _).comp (k.ignite L p) = (z.hiOn _ _ _ _).comp (k.ignite H p)
  unfold ignite Plates.verY
  rw [← Hom.comp_assoc, ← Hom.comp_assoc, ← el, ← eh, Hom.comp_assoc, Hom.comp_assoc,
    z.loOn_ey h.pair h.lowLive h.subLow.le w,
    z.hiOn_ey h.pair h.highLive h.subHigh.le w, z.lo_ey h.pair w]

end Arc

end OAI.NumberTheory.RankCircuits.SQ.Setup
