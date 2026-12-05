module

public import Mathlib.Topology.Algebra.Ring.Real

namespace OAI

/-!
# Set-theoretic tubes and gluings

Embedding data and exact matching conditions without smoothness.
-/

@[expose] public section

noncomputable section
open Set

namespace Yamabe.Manifolds

/-- Which half of the interval? -/
inductive Side where
  | neg | pos | both
deriving DecidableEq

/-- Interval of radius `r`, one- or two-sided. -/
def Side.span : Side → ℝ → Set ℝ
  | neg, r => Ioc (-r) 0
  | pos, r => Ico 0 r
  | both, r => Ioo (-r) r

/-- A one- or two-sided tube in `X` about `Y` at time 0.
Maps are total with laws on `dom` or `range`. -/
structure Tube (X Y : Type*) where
  side : Side
  width : ℝ
  width_pos : 0 < width
  embedding : ℝ × Y → X
  inv : X → ℝ × Y
  left_inv : LeftInvOn inv embedding (side.span width ×ˢ univ)

namespace Tube

variable {X Y : Type*}

/-- The time interval. -/
def span (t : Tube X Y) := t.side.span t.width

/-- Valid coordinates. -/
def domain (t : Tube X Y) : Set (ℝ × Y) := t.span ×ˢ univ

instance : CoeFun (Tube X Y) (fun _ => ℝ × Y → X) := ⟨embedding⟩

/-- Image of valid coordinates. -/
def range (t : Tube X Y) := t.embedding '' t.domain

/-- Time-zero section. -/
def centralSlice (t : Tube X Y) (y : Y) := t.embedding (0, y)

/-- Seam hypersurface. -/
def seam (t : Tube X Y) := Set.range t.centralSlice

end Tube

/-- Gluing two tubes, left and right. Set-theoretic pushout. -/
structure Glue (A B X Y : Type*) where
  leftTube : Tube A Y
  rightTube : Tube B Y
  tube : Tube X Y
  leftTube_side : leftTube.side = .neg
  rightTube_side : rightTube.side = .pos
  tube_side : tube.side = .both
  leftTube_width : leftTube.width = tube.width
  rightTube_width : rightTube.width = tube.width
  left : A → X
  right : B → X
  leftInv : X → A
  rightInv : X → B
  left_inv : Function.LeftInverse leftInv left
  right_inv : Function.LeftInverse rightInv right
  cover : range left ∪ range right = univ
  inter : range left ∩ range right = tube.seam
  left_eq : EqOn (left ∘ leftTube.embedding) tube.embedding leftTube.domain
  right_eq : EqOn (right ∘ rightTube.embedding) tube.embedding rightTube.domain

end Yamabe.Manifolds

end

end

end OAI
