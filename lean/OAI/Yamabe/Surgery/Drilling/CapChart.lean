module

public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
public import OAI.Yamabe.Manifolds.TorusCharts
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
The exceptional chart has a deck involution combining a half-turn in the normal plane with a half-
period translation on the torus.
-/

namespace OAI

/-!
Coordinates at the exceptional corner. `CornerChart` and `DoubleCornerChart` express topological
compatibility with the ambient manifold (single-valued charts and double-
cover charts, respectively).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Surgery

open Manifolds

/-- Ambient cap coordinates. -/
abbrev AmbientCapPoint := ℂ × UnitAddCircle × UnitAddCircle

namespace Drilling

/-- Deck involution in the raw half-corner model. -/
def deck (w : AmbientCapPoint) : AmbientCapPoint := (-w.1, w.2.1, w.2.2 + ((1/2 : ℝ) : UnitAddCircle))

/-- Double the first short angle. -/
def doubleAngle (w : AmbientCapPoint) : AmbientCapPoint := (w.1, (2:ℕ) • w.2.1, w.2.2)

/-- Change to adapted cap coordinates, on the double cover.
`k` is the normal scale. -/
def halfBack (k : ℝ) (w : AmbientCapPoint) : AmbientCapPoint :=
  ((k : ℂ) * (AddCircle.toCircle w.2.1 : ℂ) * w.1,
    (8:ℕ) • w.2.1 + (3:ℕ) • w.2.2, -((3:ℕ) • w.2.1) - w.2.2)

variable {X : Type}

/-- Adapted cap chart. Choose either preimage for `dbl`; on the
region in use this is independent. -/
def capped (k : ℝ) (raw : AmbientCapPoint → X) (w : AmbientCapPoint) : X :=
  raw (halfBack k (w.1, ((circleLog w.2.1 / 2 : ℝ) : UnitAddCircle), w.2.2))

variable [TopologicalSpace X] [Space X]

/-- `c` is a chart up to radius `r`. -/
structure CornerChart (r : ℝ) (c : AmbientCapPoint → X) : Prop where
  pos : 0 < r
  inj {v w : AmbientCapPoint} (hv : ‖v.1‖ < r) (hw : ‖w.1‖ < r) : c v = c w → v = w
  la (w : AmbientCapPoint) (hw : ‖w.1‖ < r) : LocalDiffeomorphismAt ⊤ c w

/-- `raw` is a half-corner double-cover chart up to radius `r`. -/
structure DoubleCornerChart (r : ℝ) (raw : AmbientCapPoint → X) : Prop where
  pos : 0 < r
  fiber (v w : AmbientCapPoint) (hv : ‖v.1‖ < r) (hw : ‖w.1‖ < r) :
    raw v = raw w ↔ v = w ∨ v = deck w
  la (w : AmbientCapPoint) (hw : ‖w.1‖ < r) : LocalDiffeomorphismAt ⊤ raw w

end Drilling
end Yamabe.Surgery

end

end OAI
