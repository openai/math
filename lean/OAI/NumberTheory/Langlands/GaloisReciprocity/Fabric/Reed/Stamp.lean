module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength

/-!
# Stamping

The key bridge between panels and horizontal lifts in §72.

A stamp has a width. At widths broad enough for a slot it is
lossless (ranks preserved up to normalization) and compatible
with the arc lift of every reduction in that slot. At each
width it preserves intersections, and it respects pullback
along every radix.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

abbrev arc := A.arc r.y r.x

/-- Lift of a reduction by the arc of the other axis, putting tape first.
Use at broad widths. -/
def image (w : NNReal) (p : Profile T.K) (x : (duo T).pred X) :
    (duo T).pred (A.tapeWire w ⊗ₒ X) :=
  (duo T).map (tBraid ..).hom (r.arc.wCut w p x)

/-- Raw stencil evaluation in arc lifts. -/
def pattern (w : NNReal) (s : Motif T X) : (duo T).pred (A.tapeWire w ⊗ₒ X) :=
  s.eval (r.image w)

/-- The slot denominator in the horizontal lift. -/
def den (w : NNReal) (p : Profile T.K) (X : B.R.N) : (duo T).pred (A.tapeWire w ⊗ₒ X) :=
  (duo T).ten.cyl X (A.kernel r.x w.prop p)

abbrev Stamping (X : B.R.N) :=
  ∀ w : NNReal, r.Pan X → (duo T).pred (A.tapeWire w ⊗ₒ X)

structure Stamps (N : r.Stamping X) : Prop where
  gap_le (w : NNReal) {x y} (hx : r.Woven x) (hy : r.Woven y) :
    gap (N w x) (N w y) ≤ gap x y
  inf (w : NNReal) {x y} (hx : r.Woven x) (hy : r.Woven y) :
    N w (x ⊓ y) = N w x ⊓ N w y
  rad {w v : NNReal} (h : w ≤ v) (i) {x} (hx : r.Woven x) :
    (duo T).pre (A.rad i w.prop v.prop ▷ₐ X) (N v x) = N w x
  red {p : Profile T.K} {w : NNReal} (h : p.mass ≤ w) (x) :
    N w (r.red p x) = r.image w p x
  rank {p : Profile T.K} {w : NNReal} (h : p.mass ≤ w) {x} (hx : r.Fits p x) :
    rk (N w x) = w * (duo T).mass X - x.colen

class Stamped : Prop where
  exists_stamps (X : B.R.N) : ∃ N : r.Stamping X, r.Stamps N

def stamp : r.Stamping X :=
  Classical.epsilon r.Stamps

theorem stamped [r.Stamped] : r.Stamps (X := X) r.stamp :=
  Classical.epsilon_spec (Stamped.exists_stamps X)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
