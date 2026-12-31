module
public import OAI.NumberTheory.Langlands.AssemblyDefs

/-!
# Shadows
-/
@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {C : Ac} [Abel C] {V : C} {M : Type*} [GeneralizedBooleanAlgebra M]

/-- Shadow joined exactly under binary unions, e.g., finite-depth pressure displacement. -/
structure Resolves (D : M → Sb V) : Prop where
  bot : D ⊥ = ⊤
  sup (a b : M) : D (a ⊔ b) = D a ⊓ D b

end OAI.NumberTheory.Langlands.LatticeModifications
