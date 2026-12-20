module

public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw
public import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# The mesh under maps on cuts
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable {X Y : Type*} [Flags X] [Flags Y] {g : Levels} {x y : X}
variable {c : ℝ} {f : Obj X → Obj Y}

namespace Levels.Supports

theorem d1_eq (hx : g.Supports x) (hy : g.Supports y) :
    d1 x y = ∑ i, g.jump i * dist (cut x (g i.succ)) (cut y (g i.succ)) := by
  rw [← integral_dist_cut, ← g.integral_eq (f := fun t => dist (cut x t) (cut y t))]
  · symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rcases not_and_or.mp ht with l|h
    · rw [hx.lo (not_lt.mp l), hy.lo (not_lt.mp l), dist_self]
    · rw [hx.hi (not_le.mp h), hy.hi (not_le.mp h), dist_self]
  · intro i t ht
    rw [hx.gap i ht.1 ht.2, hy.gap i ht.1 ht.2]

theorem push (h : g.Supports x) (p : Push c f) : g.Supports (push f x : Y) := by
  intro s t hst
  rw [p.cut_push, p.cut_push, h hst]

end Levels.Supports

theorem Push.push_round (p : Push c f) (g : Levels) (x : X) :
    push f (g.round x) = g.round (push f x : Y) := by
  apply ((g.supports_round x).push p).ext (g.supports_round _)
  intro i
  rw [g.cut_round, p.cut_push, p.cut_push, g.cut_round]

end OAI.NumberTheory.ShaFiniteness
