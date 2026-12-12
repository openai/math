module

public import OAI.NumberTheory.Transcendence.Eff.AlgOps

/-! # Effectivity of the algebra linear map -/

public section

namespace OAI.NumberTheory.Transcendence.Effective

@[effect] theorem can_algebra_linearMap :
    Can (ALL (R : Type*) (A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
      [ERep R] [ERep A],
      getE (algebraMap R A) ⟶ₑ getE (Algebra.linearMap R A)) := by
  eff_intro R A _ _ _ _ _ h
  eff_apply h

end OAI.NumberTheory.Transcendence.Effective
