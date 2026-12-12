module

public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Arith.Arch

/-!
# Auxiliary symmetric quotients
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus

open Arith Arith.Local

/-- Image contains a transposition at some inertia over p. -/
def InertiaSwap {n : ℕ} (σ : GQ →* Equiv.Perm (Fin n)) (p : Nat.Primes) : Prop :=
  ∃ (ι : qbar →+* Qpbar p), ∃ g ∈ inertia p, (σ (resQ ι g)).IsSwap

/-- Symmetric groups with inertia control: pointwise unramified at small
primes, inertia realizing transpositions at two large primes. -/
def AuxSym : Prop :=
  ∀ (b : ℕ), ∃ (n : ℕ) (_ : b ≤ n)
    (σ : GQ →* Equiv.Perm (Fin n)),
    Function.Surjective σ ∧ IsOpen (σ.ker : Set GQ) ∧
    σ conjQ = 1 ∧
    (∀ p : Nat.Primes, p.val ≤ b → ∀ (ι : qbar →+* Qpbar p),
      ∀ g ∈ inertia p, σ (resQ ι g) = 1) ∧
    (∃ p q : Nat.Primes, b < p.val ∧ b < q.val ∧ p ≠ q ∧
      InertiaSwap σ p ∧ InertiaSwap σ q)

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus
