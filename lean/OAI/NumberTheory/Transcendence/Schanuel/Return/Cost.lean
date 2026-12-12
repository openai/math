module

public import OAI.NumberTheory.Transcendence.Schanuel.Return.Projection
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.TailBounds
import OAI.NumberTheory.Transcendence.Schanuel.Return.TailBound
import OAI.NumberTheory.Transcendence.Schanuel.Growth.NormalPairs

/-!
# Compatibility: the return projector and finance

`finance_press`: tail control survives projection onto joint return invariants.
-/

public section

namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Growth LimitState CAT
open scoped Alphabet

variable {ι α : Type} [Finite α] {n : ι → ℕ}
variable {B : ScaledFamily ι} [∀ i, (B.arena i).Buffered]

theorem finance_paintRaw (p : RotationTree ι GaussianGL)
    {x y : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α))} (h : StateFamily.UniformTail x y) :
    StateFamily.UniformTail (paintRaw p x) (paintRaw p y) := by
  refine h.of_le (.of_forall fun i s => ?_)
  rw [paintRaw_apply, paintRaw_apply]
  apply p.tailNorm_run_le
  intro _ _ _
  simp

variable [StateSpace.Facts]

theorem finance_paint (p : RotationTree ι GaussianGL)
    {x y : Register B n (α ⊕ α)} (h : UniformTail x y) :
    UniformTail (paint p x) (paint p y) :=
  ((paint_represents p x.represents).finance_iff (paint_represents p y.represents)).mp
    (finance_paintRaw p h.rep)

variable [Facts]
variable (M : DigitScale ι) [∀ i, (M.arena i).Buffered]
variable {s : RotationTree ι GaussianGL → Prop}
variable {r x y : Register M.toScaledFamily n (α ⊕ α)}

theorem finance_press (hr : Seat s r) (hx : Here r x) (hy : Here r y) :
    UniformTail x y → UniformTail (press s r x) (press s r y) :=
  (projectionLaws M).press_rel UniformTail hr hx hy (fun h ha hb => finance_of_sqLim ha hb h)
    UniformTail.geo (fun p _ => finance_paint p)

theorem finance_hot_press (hx : Here (anchor _ _ 1) x)
    (h : UniformTail (anchor _ _ 1) x) :
    UniformTail (anchor _ _ 1) (press s (anchor _ _ 1) x) := by
  have hr : Seat s (anchor M.toScaledFamily (fun i => ComplexDigits (n i) (α ⊕ α)) 1) := seat_hot s
  -- The anchor is itself fixed, so we can apply joint invariance.
  have hh : Here (anchor M.toScaledFamily (fun i => ComplexDigits (n i) (α ⊕ α)) 1) (anchor _ _ 1) :=
    ⟨hr.band, .refl _⟩
  simpa only [(projectionLaws M).press_fast hr hh hr.fast] using finance_press M hr hh hx h

end OAI.NumberTheory.Transcendence.Schanuel.Return
