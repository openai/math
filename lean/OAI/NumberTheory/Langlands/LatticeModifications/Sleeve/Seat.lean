module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Bracket

/-!
# Buyer poses and ticks for a single booster appointment
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Peak Rees Wall

variable {r : Roster} {S : Shape r}
    {I : Type} {M : Machine I} {x y : Pod S M} {v : Arena S M}

/-- Widths and labels at the two slots; also used for increments. -/
structure Seat (x y : Pod S M) where
  X : Qty
  Y : Qty
  a : x.P.Yaw
  b : y.P.Yaw

namespace Seat

def cost (q : Seat x y) : Qty := q.X + q.Y

/-- A left increment. -/
def left (w : Qty) (a : x.P.Yaw) : Seat x y := ⟨w, 0, a, 0⟩

/-- A right increment. -/
def right (w : Qty) (b : y.P.Yaw) : Seat x y := ⟨0, w, 0, b⟩

def el (q : Seat x y) : Entry I x.P.Yaw := ⟨q.X, 0, q.a⟩

def er (q : Seat x y) : Entry I y.P.Yaw := ⟨q.Y, 0, q.b⟩

def bracket (q : Seat x y) (a : Batch M.N) : Bracket x y := ⟨q.el, q.er, a⟩

structure Fits (p : Duo x y v) (h : ℚ) (q : Seat x y) : Prop where
  single : q.a = 0 ∨ q.b = 0
  left : Margin x ((p.C + 1)*h) q.el
  right : Margin y ((p.C + 1)*h) q.er

/-- Move from q to q' by a tick. -/
structure Hop (tick q q' : Seat x y) : Prop where
  Xstep : q'.X = q.X + tick.X
  Ystep : q'.Y = q.Y + tick.Y
  astep : q'.a = q.a + tick.a
  bstep : q'.b = q.b + tick.b

variable {p : Duo x y v} {h : ℚ} {tick q q' : Seat x y}

lemma Hop.cost (g : Hop tick q q') :
    q'.cost = q.cost + tick.cost := by
  unfold Seat.cost
  rw [g.Xstep,g.Ystep,add_add_add_comm]

@[simp] lemma left_cost (w : Qty) (a : x.P.Yaw) : (left (x := x) (y := y) w a).cost = w :=
  add_zero _

@[simp] lemma right_cost (w : Qty) (b : y.P.Yaw) : (right (x := x) (y := y) w b).cost = w :=
  zero_add _

end Seat
