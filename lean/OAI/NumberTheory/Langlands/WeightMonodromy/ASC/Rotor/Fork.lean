module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Palette
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.Pass

/-!
# Twists on an ASC stock

Same syntax for the primal and emitter orientations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity

variable {R : Arith}

/-- Replace the integral structure on the hot register. -/
structure Fork (r : Regs finiteKit.groupoid R) (P : Stock) where
  hot : Frame (r.tile P.Hot).gen

namespace Fork

variable {r : Regs finiteKit.groupoid R} {P : Stock} (t : Fork r P)

@[implicit_reducible] def core : R.Bundle :=
  (t.hot.bundle.tensor (r.tile P.Rest)).reframe (r.mulIso P.Hot P.Rest).bdlGen

@[implicit_reducible] def full : R.Bundle :=
  (t.core.tensor (r.tile P.Fresh)).reframe (r.mulIso P.core P.Fresh).bdlGen

@[implicit_reducible] def double : R.Bundle :=
  (t.core.tensor t.core).reframe (r.mulIso P.core P.core).bdlGen

end Fork

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
