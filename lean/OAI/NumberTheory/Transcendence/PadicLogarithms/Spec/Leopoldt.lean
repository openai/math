module
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Def
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Leopoldt specification. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms
-- Prefer group projections for the additive commutative monoid in Z-modules.
attribute [local instance 2000] AddCommGroup.toAddCommMonoid
open NumberField PadicComplex

/-- `thm:reg`(i), Leopoldt for any fundamental units.

The convention on "fundamental": units giving a basis of the unit group modulo torsion.
Mathlib's `NumberField.Units.fundSystem` constructs such a system by Dirichlet's theorem.
`Units.rank` is the number of infinite places minus one. -/
def Leopoldt : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (ι : Type) [Fintype ι] (ε : ι → (𝓞 F)ˣ)
    (B : Module.Basis ι ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))),
    (∀ i, Additive.ofMul (QuotientGroup.mk (ε i)) = B i) →
    (Matrix.of fun (σ : F →ₐ[ℚ] ℂ_[p]) i => log (σ (ε i))).rank = Units.rank F

end OAI.NumberTheory.Transcendence.PadicLogarithms
