module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Noetherian.Defs


public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open scoped TensorProduct

class GenericEtale : Prop where
  exists_finite_etale (A B : Type) [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [CharZero A] [IsNoetherianRing A]
    [Algebra A B] [FaithfulSMul A B] [Algebra.FiniteType A B] [Algebra.IsAlgebraic A B] :
    ∃ a : A, a ≠ 0 ∧
      Module.Finite (Localization.Away a) (Localization.Away a ⊗[A] B) ∧
      Algebra.Etale (Localization.Away a) (Localization.Away a ⊗[A] B)

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
