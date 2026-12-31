module

public import Mathlib.Algebra.Module.FinitePresentation
public import OAI.NumberTheory.Langlands.FiniteProjective

/-!
# Finite-projective dimension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable (R : Type) [CommRing R]

/-- Admits a resolution by finite projectives of length at most n. -/
def PerfLength :
    ℕ → (M : Type) → [AddCommGroup M] → [Module R M] → Prop
  | 0, M, _, _ => FiniteProjective R M
  | n + 1, M, _, _ =>
      ∃ (K F : Type) (_ : AddCommGroup K) (_ : AddCommGroup F)
        (_ : Module R K) (_ : Module R F)
        (i : K →ₗ[R] F) (p : F →ₗ[R] M),
        Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p ∧
        FiniteProjective R F ∧ PerfLength n K

/-- Admits a finite resolution by finite projectives. -/
def PerfModule (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  ∃ n, PerfLength R n M

/-- Every finitely presented module is perfect. -/
def RegCoh : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M], PerfModule R M

end OAI.NumberTheory.Langlands
