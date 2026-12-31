module

public import OAI.NumberTheory.Langlands.AutCore
public import OAI.NumberTheory.Langlands.RSCompletion
public import OAI.NumberTheory.Langlands.Tempered

/-!
# Rankin–Selberg theorem statement

Completed functions with the local factors and conductor of `pu:completion`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
  (π : UCusp F n) (τ : UCusp F m)

noncomputable abbrev UCusp.pair : EulerData F := π.loc.pair τ.loc
noncomputable abbrev UCusp.pairRootNumber : ℂˣ := π.loc.pairRootNumber τ.loc

namespace RS

/-- Continuation and FE part. -/
structure CompletionLaw : Prop where
  ratio : (π.pair τ).archFactor * (π.pair τ).L =
    (∏ᶠ v, pairEpsilon (π.loc v) (τ.loc v)) *
      ((π.dual.pair τ.dual).archFactor * (π.dual.pair τ.dual).L).reflect 1
  continuation : (π.pair τ).HasContinuation
  fe : (π.pair τ).HasFE (π.pairRootNumber τ)
  dual (s : ℂ) : (π.pair τ).completedCentered s =
    π.pairRootNumber τ * (π.dual.pair τ.dual).completedCentered (1-s)
  conjugate (s : ℂ) : (π.pair τ).completedCentered s =
    π.pairRootNumber τ * conj ((π.pair τ).completedCentered (1-conj s))

def Exceptional (c : ℝ) : Prop :=
  ∃ h : m = n, π = h ▸ τ.dual.shift c

structure PoleLaw : Prop where
  regular (h : ¬ ∃ c, Exceptional π τ c) (s : ℂ) :
    0 ≤ (π.pair τ).completedCentered.ord s
  exceptional (c) (h : Exceptional π τ c) (s : ℂ) :
    let i := (π.pair τ).completedCentered.ord s
    if s = -(Complex.I * c) ∨ s = 1 - Complex.I * c then i = -1 else 0 ≤ i

/-- Strong FE, once the cusps are known tempered everywhere. -/
class StrongFE (F : Type) [Field F] [NumberField F] : Prop where
  law {n m : ℕ} [NeZero n] [NeZero m] (π : UCusp F n) (τ : UCusp F m)
    (hπ : π.loc.Tempered) (hτ : τ.loc.Tempered) :
    CompletionLaw π τ

/-- The Rankin–Selberg theorem `pu:poles`. -/
class Theorem (F : Type) [Field F] [NumberField F] : Prop where
  completion {n m : ℕ} [NeZero n] [NeZero m] (π : UCusp F n) (τ : UCusp F m) :
    CompletionLaw π τ
  poles {n m : ℕ} [NeZero n] [NeZero m] (π : UCusp F n) (τ : UCusp F m) :
    PoleLaw π τ

end RS
end OAI.NumberTheory.Langlands
