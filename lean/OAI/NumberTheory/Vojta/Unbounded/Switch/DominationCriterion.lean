module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.GeneratedExpressions
public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Valuative domination lemma (statement)

Cf. Main lines 3763–3848 on dominating rational charts by generated ones.
Here we need a statement one valuation at a time, also with a strictness
clause. Our proof will eliminate one variable at a time as in Main (including
the general rational linear change of variables), but using the dlog isometry
instead of splitting the monic polynomials and using partial fractions.

Informal reading: work in a field `K` of characteristic zero with a tuple
`x` algebraically independent over ℚ and a volume functional `ℓ` on
differentials, normalized so `dx` has volume one. Given a valuation
(trivial on ℚ) and a finite set `S` of tests in ℚ(`x`), there is a generated
expression `j` dominating all logarithmic Jacobians (`ℓ` applied to the
tuple of logarithmic differentials) of tuples `f` of elements of `S`.
The comparison is by the multiplicative valuation. And it is strict if
every entry of `f` is a unit but some nonzero test is not.
-/

@[expose] public section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open KaehlerDifferential OAI.NumberTheory.Vojta.Geometry

def ValuativeDominationCriterion : Prop :=
  ∀ {K I : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    (O : ValuationSubring K) (_ : ∀ q, algebraMap ℚ K q ∈ O)
    (x : I → K) (ℓ : Ω[K⁄ℚ] [⋀^I]→ₗ[K] K) (_ : ℓ (D ℚ K ∘ x) = 1)
    (S : Finset K) (_ : ∀ t ∈ S, t ∈ IntermediateField.adjoin ℚ (Set.range x)),
    ∃ (j : K) (l : Multiset ℕ), Generated x j l ∧
      ∀ f : I → K, (∀ i, f i ∈ S) →
        O.valuation (ℓ (dlog ℚ ∘ f)) ≤ O.valuation j ∧
        ((∀ i, O.valuation (f i) = 1) → (∃ t ∈ S, t ≠ 0 ∧ O.valuation t ≠ 1) →
          O.valuation (ℓ (dlog ℚ ∘ f)) < O.valuation j)

end OAI.NumberTheory.Vojta.Unbounded.Switch
