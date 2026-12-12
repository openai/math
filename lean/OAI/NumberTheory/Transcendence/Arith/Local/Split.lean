module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Splitting (interface)

This definition is isolated so that statements don't have to depend on the local
embedding theory.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Arith.Local

open NumberField

/-- A rational prime that splits completely in a number field. -/
def SplitsCompletely (K : Type*) [Field K] [NumberField K] (p : ℕ) : Prop :=
  p.Prime ∧ ∀ P : Ideal (𝓞 K), P.IsPrime → (p : 𝓞 K) ∈ P →
    P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1

theorem SplitsCompletely.prime {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (h : SplitsCompletely K p) : p.Prime := h.1

end OAI.NumberTheory.Transcendence.Arith.Local
