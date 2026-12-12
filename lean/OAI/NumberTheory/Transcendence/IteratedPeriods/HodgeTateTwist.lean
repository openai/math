module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs

/-!
# Tate twists of Hodge actions

The integer Tate twist multiplies the Deligne torus action by a power of
the inverse product character on the torus.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups Matrix

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Twist a Hodge action by the indicated power of the Tate line. -/
def twistHodgeAction (q : ℤ) (hod : HT → GL n ℂ) (t : HT) : GL n ℂ :=
  ((t.1 * t.2)⁻¹ ^ q) • hod t

end OAI.NumberTheory.Transcendence.IteratedPeriods
