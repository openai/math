module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.LensRead
public import OAI.NumberTheory.Langlands.Arc

/-!
# Change of width

P8 lem:threshold-width and P7 extension. API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections _root_.MeasureTheory

variable {R : Arith} {K : Sky} (S : Seat R K)

/-- Cost of a read charged at the edge of the broad width range, in this
axis orientation. (For P8, fees on low slots use the other axis.) -/
def edge (C : R.Bundle) (F : Profile K.G) (x : S.Ink C) : EReal :=
  S.xi C F x + ↑(F.mass * (S.occ C F x).moment : ℝ)

/-- Family with inclusion under radices, and a lower bound `f` on
its intersections with all location masks. -/
structure Under (C : R.Bundle) (F : Profile K.G) (x : S.Ink C)
    (W : ℝ) (f : Profile K.G) : Prop where
  le_slot {w} (hw : W < w) : x w ≤ S.slot C w F
  rad {q v w} (hq : q ∈ S.t.uses) (hv : W < v) (h : v ≤ w) :
    S.rad C q v w (x w) ≤ x v
  rank {w} (hw : W < w) {s : Set K.Z} (hs : MeasurableSet s) :
    (f.restrict hs).mass ≤ rk (x w ⊓ S.slot C w (F.restrict hs))

structure HeightLaw : Prop where
  slot (C : R.Bundle) (hC : C.Neutral) (F : Profile K.G) (hF : K.Regular F)
      {w} (hw : F.mass < w) :
    S.ht C w (S.slot C w F)
      = ↑((K.energy F).toReal * C.rank + (w - F.mass) * F.moment * C.rank : ℝ)
  /-- Height of a raw read, at any broad width. -/
  affine (C : R.Bundle) (hC : C.Neutral) {F : Profile K.G} (hF : K.Regular F)
      {x} (hx : S.Read C F x) {w} (hw : F.mass < w) :
    S.ht C w (x w) = S.xi C F x + ↑(w * (S.occ C F x).moment : ℝ)
  /-- One-sided rate for families not necessarily split or exactly coherent.
  Includes a strict bonus for a uniform excess rank `r`. -/
  lower (C : R.Bundle) (hC : C.Neutral) {F : Profile K.G} (hF : K.Regular F)
      {q} (hq : q ∈ S.m.retained) (ha : Arc K q F)
      {x W f} (hx : S.Under C F x W f)
      {r : ℝ} (hr : 0 ≤ r) (he : ∀ w, W < w → f.mass + r ≤ rk (x w))
      {c : ℝ} (hc : 0 ≤ c) (hc' : ∀ᵐ z ∂K.κ, F z ≠ 0 → c ≤ Real.exp z.1.toAdd)
      {v w} (hv : F.mass < v) (hw : W < w) (h : v ≤ w) :
    S.ht C v (S.rad C q v w (x w)) + ↑((w - v) * (f.moment + c * r) : ℝ)
      ≤ S.ht C w (x w)
  xi_draw (C : R.Bundle) (hC : C.Neutral) {F : Profile K.G} (hF : K.Regular F)
      {X : C.Cutᵒᵈ} (hX : C.d X.ofDual = 0) :
    S.xi C F (S.draw C F X) =
      ↑(((K.energy F).toReal - F.mass * F.moment) * rk X : ℝ)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
