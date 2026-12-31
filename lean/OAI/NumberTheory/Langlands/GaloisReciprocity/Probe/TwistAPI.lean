module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Resonance

/-!
# Twisting character API
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open Filter

/-- A sparse menu of high auxiliary conductors. -/
structure Menu (C : Nat.Primes → ℕ) : Prop where
  high q : C q ≠ 0 → 3 ≤ C q
  sparse : ∀ᶠ q in cofinite, C q = 0

/-- An even character with specified exact conductors. -/
structure Twist (C : Nat.Primes → ℕ) (ψ : AbsGal ℚ →* ℂ) : Prop where
  lc : IsLocallyConstant ψ
  norm g : ‖ψ g‖ = 1
  even {g} : g * g = 1 → ψ g = 1
  unram (q : Nat.Primes) (α : ClosureHom ℚ ℚ_[q.val]) {w} :
    w ∈ cutoff q (C q) → ψ (α.galMap w) = 1
  primitive (q : Nat.Primes) : C q ≠ 0 →
    ∃ (α : ClosureHom ℚ ℚ_[q.val]), ∃ w ∈ last q (C q), ψ (α.galMap w) ≠ 1

class TwistAPI : Prop where
  twist {C} : Menu C → ∃ ψ, Twist C ψ

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
