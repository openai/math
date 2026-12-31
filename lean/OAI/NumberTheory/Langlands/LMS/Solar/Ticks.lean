module

public import OAI.NumberTheory.Langlands.ArithGeneric
public import OAI.NumberTheory.Langlands.LMS.SolarDefs

/-!
# Busemann charge on cuts in absolute-rank units
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Solar

open ArithmeticIntersections Arith

variable {R : Arith} [LengthComplete R.G] {t : Bool} {T : LMS R.B t}

def ticks (f : R.generic.Solar T) (A : Row R.B) (z : T A) (u : A.bdl.Cut) : ℝ :=
  A.dim * f.J (A.ofScore (.ind u)) z

end OAI.NumberTheory.Langlands.LMS.Solar
