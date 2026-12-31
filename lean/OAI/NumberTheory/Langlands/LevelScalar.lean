module

public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample

/-! The scalar system. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace ArithmeticIntersections.PrimePlaces

variable {R : Arith}

/-- Motion with trivial group at all primes. -/
abbrev scalarMotion (P : PrimePlaces R) :=
  PrimeMotion.trivial P Unit Set.univ

end ArithmeticIntersections.PrimePlaces

namespace Base

/-- The scalar horizontal wire system. -/
abbrev D (B : Base) [B.R.NeutralTensor] :=
  B.P.scalarMotion.D

end Base
end OAI.NumberTheory.Langlands
