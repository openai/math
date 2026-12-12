module

public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
public import OAI.Yamabe.Manifolds.TorusCharts
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
The exceptional corner admits a double chart. Its deck transformation combines a
half-turn in the normal plane with translation by a half-period on the torus.
-/

namespace OAI

@[expose] public noncomputable section

namespace Yamabe.Surgery

open Manifolds

/-- Ambient cap coordinates. Used in three ways:
* raw (η, ξ₂, ξ₅)
* adapted (ζ, a, b)
* adapted cover (ζ, α, b) -/
abbrev AmbientCapPoint := ℂ × UnitAddCircle × UnitAddCircle

namespace Drilling

/-- Deck involution in the raw half-corner model. -/
def deck (w : AmbientCapPoint) : AmbientCapPoint :=
    (-w.1, w.2.1, w.2.2 + ((1 / 2 : ℝ) : UnitAddCircle))

/-- From adapted cover to adapted, doubling α. -/
def doubleAngle (w : AmbientCapPoint) : AmbientCapPoint := (w.1, (2 : ℕ) • w.2.1, w.2.2)

/-- From adapted cover to raw, with normal scale `k`. -/
def halfBack (k : ℝ) (w : AmbientCapPoint) : AmbientCapPoint :=
  ((k : ℂ) * (AddCircle.toCircle w.2.1 : ℂ) * w.1,
    (8 : ℕ) • w.2.1 - (21 : ℕ) • w.2.2, -((3 : ℕ) • w.2.1) + (8 : ℕ) • w.2.2)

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
