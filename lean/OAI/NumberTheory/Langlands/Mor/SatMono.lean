module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic

/-!
# Saturated mono
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

/-- A monomorphism with bundle cokernel. -/
structure _root_.OAI.NumberTheory.Langlands.Mor.SatMono {R : Arith} {X Y : R.C} (f : Mor X Y) : Prop where
  monic : f.Monic
  bundle : Arith.IsBundle f.range.quot

end OAI.NumberTheory.Langlands.ArithmeticIntersections
