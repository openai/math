module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.GeoDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.E.ExpressionDefs

/-!
# Checking theorem E applicability

The following corroboration uses the native local coefficient fields.
In particular it lets one see the hypotheses of `FinalFlag` are met
in the intended case, with the right action in integral coordinates,
both for the qualitative and effective statement.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Groups Matrix

/-- The family A is a rational Betti subquotient (in étale realization),
and the standard lattice is stable (the matrices have integral entries).

As everywhere, finite coordinates. Subquotient means a quotient of
a stable subspace, witnessed by an injective then surjective rational
map. Thus this condition covers in particular any rational Betti
subquotient of the étale action with a basis on which the lattice is
stable. Includes a rational reframing even when no other subquotient
operation is involved. -/
structure LocalFlag {K : IntermediateField ℚ ℂ}
    {n m u : Type} [DecidableEq n] [Fintype n]
    [DecidableEq m] [Fintype m] [DecidableEq u] [Fintype u]
    (X : Sys K n) (A : ∀ p : Nat.Primes, GK K → GL m ℚ_[p])
    (j : Matrix n u ℚ) (q : Matrix m u ℚ) : Prop where
  inj : Function.Injective j.mulVec
  surj : Function.Surjective q.mulVec
  subquotient (p : Nat.Primes) (σ : GK K) :
    let j' := j.map (algebraMap ℚ ℚ_[p])
    let q' := q.map (algebraMap ℚ ℚ_[p])
    ∃ D : GL u ℚ_[p],
      (X.rhoAdic p σ).val * j' = j' * D.val ∧
      (A p σ).val * q' = q' * D.val
  integral (p : Nat.Primes) (σ : GK K) (k l : m) :
    ‖(A p σ).val k l‖ ≤ 1

/-- For any local action as above coming from a geometric system with
the stated subquotient and lattice hypotheses, the integral action
exists, `Conclusion` applies to it, and `FinalFlag` holds for those very
same input matrices and action.

In this check we need `X.Etale` since we use `X.rhoAdic`. For actual
geometric input, supplied by the general realization theory.
-/
def NativeCheck : Prop :=
  ∀ (geo : GeoPred) (_ : GeometricTheorem geo)
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (n m u : Type) [DecidableEq n] [Fintype n]
    [DecidableEq m] [Fintype m] [DecidableEq u] [Fintype u]
    (X : Sys K n), geo K X → X.Etale →
    ∀ (A : ∀ p : Nat.Primes, GK K → GL m ℚ_[p])
      (j : Matrix n u ℚ) (q : Matrix m u ℚ),
      LocalFlag X A j q →
      ∃ ρ : GK K →* GL m ZHat,
        (∀ p σ, localRep ρ p σ = A p σ) ∧ Continuous ρ ∧
        Conclusion ρ ∧ FinalFlag X ρ j q

end OAI.NumberTheory.Transcendence.MumfordTate.E
