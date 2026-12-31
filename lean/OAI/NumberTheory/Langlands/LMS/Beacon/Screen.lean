module

public import OAI.NumberTheory.Langlands.LMS.Signals
public import OAI.NumberTheory.Langlands.EN.EntropyWorld
public import OAI.NumberTheory.Langlands.LMS.LMSHeightBeam

/-!
# From raw concrete points to an entropy World

Paper 7 Wave bridge (new seam route). We supply a "screen" in the World's
local geometry at each head, including one corresponding to concrete
generic measurements. It sees **all** centered raw points (not just the
priced signals) in the transverse metric. Signals satisfying a sector
condition also give generic states of controlled height.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Beacon

open EN Lab Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C] {K : LabelKit} {I : Type}
variable {n : I → ℝ} {L : I → LMS C} {base : I} {q : Signals n L base}

/-- Triangular anchor-control symmetry on raw anchors.
It suffices to have this in the star head. -/
def Triangular (D : Beacon q) (F : SGFun K.groupoid (Row.core C)) : Prop :=
  ∀ {a b : Lab K} (e : Gate (a.prod b) (a.prod b)), (∀ x y, (e (x,y)).1 = x) →
    ∀ {t : ℝ}, 0 ≤ t →
      let l := L base
      let z := l.act (F.mulIso a b) (l.mul (D.trace (F.row a) base t) 0)
      l.act (F.iso e) z = z

/-- Identifications between the transverse geometry and a World.
`area` is a positive metric-square and height scale divisor.
We totalize `wk` outside centered points for convenience. -/
structure Screen (D : Beacon q) (F : SGFun K.groupoid (Row.core C))
    (area : ℝ) (W : World K I) where
  area_pos : 0 < area
  wt : W.wt = n
  beam (i) : Beam F area (L i) (fun A => D.trace A i) (W.loc i)
  realize (a : Lab K) {x : Trace L (F.row a)} {c}
      (hx : q.cap x c) (hflat : D.Flat x) (hz : rk (x base 1) = 0) :
    ∃ z : State W.gen a, W.height z ≤ ↑(c / area) ∧
      ∀ (i) {t : ℝ}, 0 ≤ t → W.sun i (dilate t z) = (beam i).wk a (x i t)

end OAI.NumberTheory.Langlands.LMS.Beacon
