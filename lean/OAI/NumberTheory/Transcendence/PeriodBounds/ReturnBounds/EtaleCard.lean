module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting

/-!
# Number of solutions

Small wrappers for the project's and Mathlib's rank formulas.
Adapting also the approach to finite flat rank in
OAI.NumberTheory.Transcendence.PeriodRelations.Moduli.Near.Specialize.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open Module
open scoped TensorProduct

public theorem finrank_finite_flat (R S M : Type) [CommRing R] [CommRing S]
    [Algebra R S] [IsDomain R] [IsDomain S] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Flat R M] :
    finrank S (S ⊗[R] M) = finrank R M := by
  have h := rankAtStalk_baseChange (M := M) (R := R) (⊥ : PrimeSpectrum S)
  simpa only [rankAtStalk_eq, Ideal.finrank_fiber_eq_finrank] using h

public theorem etale_card (R A K : Type)
    [CommRing R] [CommRing A] [Field K] [Algebra R A] [Algebra R K]
    [IsDomain R] [IsAlgClosed K] [Module.Finite R A] [Algebra.Etale R A] :
    Nat.card (A →ₐ[R] K) = finrank R A := by
  have : Finite (Sol (algebraMap K K) (K ⊗[R] A)) := Sol.finite _
  let := Fintype.ofFinite (Sol (algebraMap K K) (K ⊗[R] A))
  rw [Nat.card_congr (AlgHom.liftEquiv R K A K), ← Nat.card_congr Sol.equivAlgHom,
    Nat.card_eq_fintype_card, Sol.card, finrank_finite_flat]

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
