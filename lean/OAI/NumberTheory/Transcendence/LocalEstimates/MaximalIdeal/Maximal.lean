module

public import OAI.NumberTheory.Transcendence.TateAlgebra.DaggerPoints
import OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry.Ball.Dimension

/-!
# Golf consolidation: the common maximal-ideal lemma

Over an algebraically closed base field (as below),
the maximal ideals of an affinoid algebra are kernels of characters.
Shared ingredient for rerouting, between the p-adic geometry here
and also Loom's annulus theory (Wind).

Close adaptation of `TateAlgebra.W.rationalMax` (Points),
including code. Case of `Aff.exists_ker` (Maxima);
the point is precisely to avoid such extra generality.
-/

namespace OAI.NumberTheory.Transcendence.LocalEstimates.MaximalIdeal

open TateAlgebra OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry

public lemma rationalMax
    {ι K : Type} [Finite ι] [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsAlgClosed K] {A : Type} [CommRing A] [Algebra K A]
    (p : T ι K 1 →ₐ[K] A) (hp : Function.Surjective p) :
    RationalMax K A := by
  intro m hm
  have := Ball.finite_max p hp m hm
  let φ : A ⧸ m →ₐ[K] K := IsAlgClosed.lift
  refine ⟨φ.comp (Ideal.Quotient.mkₐ K m), hm.eq_of_le (RingHom.ker_ne_top _) ?_⟩
  intro x hx
  simpa using congrArg φ (Ideal.Quotient.eq_zero_iff_mem.mpr hx)

end OAI.NumberTheory.Transcendence.LocalEstimates.MaximalIdeal
