module

public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Base change property of a semilinear map

See also `IsBC.AlgebraBasic` for lifting, composition, induction; `IsBCTensor` to
compare to tensoring up (`IsBaseChange`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

/-- A semilinear map exhibits its codomain as obtained by base change,
if it satisfies the universal property. -/
def IsBC (f : M →ₛₗ[σ] N) : Prop :=
  ∀ ⦃P : Type⦄ [AddCommGroup P] [Module S P] (g : M →ₛₗ[σ] P),
    ∃! g' : N →ₗ[S] P, ∀ m, g' (f m) = g m

end OAI.NumberTheory.Langlands
