module
-- OAI.NumberTheory.EllipticRank: sparse cardinal estimate.
public import OAI.NumberTheory.RankCircuits.Marker.Move
public import OAI.NumberTheory.RankCircuits.Ramp.Size

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

/-- Bundle a shell permutation with a packet of inner permutations
indexed by source shell. -/
def ensemble {I A : Type*} (p : Equiv.Perm I) (f : I → Equiv.Perm A) :
    Equiv.Perm (I × A) where
  toFun x := (p x.1, f x.1 x.2)
  invFun x := (p⁻¹ x.1, (f (p⁻¹ x.1))⁻¹ x.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

namespace Rack

variable {E : EC.Env} {r : Rack} {u : EC.Job E}

abbrev Actor (r : Rack) (u : EC.Job E) := r.Tile × r.Cell u
abbrev Stroke (r : Rack) (u : EC.Job E) := r.Tile → r.Registry u

/-- Translation on registers over tiles. -/
def actorShift (x : r.Stroke u) : Equiv.Perm (r.Actor u) :=
  ensemble 1 (fun b => cellShift (x b))

theorem actorShift_apply (x : r.Stroke u) (a : r.Actor u) :
    actorShift x a = (a.1, x a.1 + a.2.1, a.2.2) := rfl

theorem actorShift_zero : actorShift (0 : r.Stroke u) = 1 := by
  apply Equiv.ext; intro a; simp [actorShift_apply]

theorem actorShift_add (x y : r.Stroke u) :
    actorShift (x+y) = actorShift x * actorShift y := by
  apply Equiv.ext; intro a; simp [actorShift_apply,add_assoc]

/-- Apply a marker change. -/
def moveActor (u : EC.Job E) (s : r.Move) : Equiv.Perm (r.Actor u) :=
  ensemble s.perm (fun b => paintCell u (s.paint b))

theorem moveActor_apply (s : r.Move) (a : r.Actor u) :
    moveActor u s a = (s.perm a.1, paintCell u (s.paint a.1) a.2) := rfl

theorem moveActor_one (u : EC.Job E) :
    moveActor u (1 : r.Move) = 1 := by
  apply Equiv.ext
  intro a
  rw [moveActor_apply,PaintedPerm.paint_one,paintCell_one]
  rfl

theorem moveActor_mul (u : EC.Job E) (s t : r.Move) :
    moveActor u (s*t) = moveActor u s * moveActor u t := by
  apply Equiv.ext
  intro a
  rw [moveActor_apply, PaintedPerm.paint_mul, paintCell_mul]
  rfl

/-- Pull back a shift across a marker change. -/
def moveStroke (s : r.Move) (x : r.Stroke u) : r.Stroke u :=
  fun b => tug (s.paint b) (x (s.perm b))

theorem moveActor_shift (s : r.Move) (x : r.Stroke u) :
    moveActor u s * actorShift (moveStroke s x) = actorShift x * moveActor u s := by
  apply Equiv.ext; intro a
  exact Prod.ext rfl (paintCell_shift (s.paint a.1) (x (s.perm a.1)) a.2)

end Rack

variable {E : EC.Env}

/-- Acting lanes. -/
abbrev Actor (E : EC.Env) := Tile ×ᵢ Cell E

abbrev Stroke (E : EC.Env) := Tile ⟶ᵢ Registry E

@[internal] def actorShift (x : Stroke E) : HPerm (Actor E) := ★(Rack.actorShift x)

@[internal] def moveActor (E : EC.Env) (s : Move) : HPerm (Actor E) :=
  ★[u := job E](Rack.moveActor u s)

@[internal] def moveStroke (s : Move) (x : Stroke E) : Stroke E :=
  ★(Rack.moveStroke s x)

theorem moveActor_one (E : EC.Env) : moveActor E 1 = 1 := by
  standardize; exact Rack.moveActor_one _

theorem moveActor_mul (E : EC.Env) (s t : Move) :
    moveActor E (s*t) = moveActor E s * moveActor E t := by
  standardize; exact Rack.moveActor_mul ..

theorem moveActor_shift (s : Move) (x : Stroke E) :
    moveActor E s * actorShift (moveStroke s x) = actorShift x * moveActor E s := by
  standardize; exact Rack.moveActor_shift ..

instance Rack.tiles (r : Rack) : Nonempty r.Tile := Fin.pos_iff_nonempty.mp (Frames.length_pos _)

instance hasTile : Nonempty Tile := by standardize; exact Rack.tiles _

example : Nonempty (Actor E) := inferInstance
example : HFinite (Actor E) := inferInstance

theorem actor_log (E : EC.Env) :
    hlog (hcard (Actor E)) ≺ Slack 680000000 := by
  change Ramp.info (Tile ×ᵢ Cell E) ≺ _
  rw [Ramp.info_prod]
  have : Ramp.info Tile = hlog tileCount := by standardize; simp
  rw [this]
  trop [Ramp.info_cell E,tileCount_log]

theorem actor_card (E : EC.Env) :
    1 ≤ (hcard (Actor E) : ℝˢ) ∧ (hcard (Actor E) : ℝˢ) ≤ Cloud 680000000 :=
  Ramp.card_limits_step _ _ (by trop [actor_log E])

example : Testable (Actor E) := inferInstance

end OAI.NumberTheory.RankCircuits.Igneous
