module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Basic.Complex.Basic

/-!
# Abstract isomorphisms between complex fields

For each prime p, the complex numbers and the completed algebraic
closure of ℚₚ are isomorphic as abstract ℚ-algebras.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

@[expose] public def ComplexPadicIsomorphism : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Nonempty (ℂ ≃ₐ[ℚ] ℂ_[p])

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
