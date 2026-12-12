module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theorem
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QuasiSpec

/-! # Elliptic triples, P2 introduction -/

@[expose] public section

open UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

structure TripleHistory : Prop where
  over_FT {ι : Type} [Finite ι] {A} : Independent (ι := ι) A →
    ∀ τ : ι → ℍ, (∀ i, j (τ i) = jInvariant (A i)) →
    AlgebraicIndependent FT (triples τ)
  three (τ : ℍ) : (minpoly ℚ (τ : ℂ)).natDegree ≠ 2 → j τ ∈ qbar →
    let vals := ({(τ : ℂ), j' τ, j'' τ} : Set ℂ)
    Algebra.trdeg qbar (IntermediateField.adjoin qbar vals) = 3 ∧
    Algebra.trdeg FT (IntermediateField.adjoin FT vals) = 3

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
