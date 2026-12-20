module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Algebra.Algebra.Rat

/-!
# Ambient field conventions

We use `ℂ` as a common ambient overfield. Automorphisms of this
ambient are abstract field automorphisms; continuous automorphisms
would not suffice!
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

abbrev Amb := IntermediateField ℚ ℂ
abbrev AutC := ℂ ≃+* ℂ

/-- The algebraic numbers in ℂ. -/
def alg : Amb := algebraicClosure ℚ ℂ

def Fixes (g : AutC) (K : Amb) : Prop := ∀ z ∈ K, g z = z

end OAI.NumberTheory.ShaFiniteness
