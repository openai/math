module

public import OAI.NumberTheory.Transcendence.Arith.Local.Defs

/-!
# Hermite interface

An explicit bound suitable for effective enumeration. Also the qualitative
form over number fields.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Arith

open Local Polynomial

/-- Crude coefficient bound. -/
def hermiteBound (b d : ℕ) : ℕ :=
  ((b + d + 4).factorial) ^ ((d + 4)^4)

class Hermite : Prop where
  bounded (b d : ℕ) (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) (hidx : H.index ≤ d)
      (hun : ∀ (p : Nat.Primes), b < p.val → ∀ (ι : qbar →+* Qpbar p),
        ∀ g ∈ inertia p, resQ ι g ∈ H) :
      ∃ (f : Polynomial ℤ) (x : qbar), f.Monic ∧ f.natDegree ≤ d ∧
        (∀ i, (f.coeff i).natAbs ≤ hermiteBound b d) ∧ aeval x f = 0 ∧
        ∀ σ : GQ, σ x = x ↔ σ ∈ H
  finite (K : IntermediateField ℚ ℂ) [NumberField K] (b d : ℕ) :
      {H : Subgroup (GK K) | IsOpen (H : Set (GK K)) ∧ H.index ≤ d ∧
        ∀ (p : Nat.Primes), b < p.val → ∀ (ι : qbar →+* Qpbar p),
          ∀ (g : localGal K ι), g.val ∈ inertia p → resK K ι g ∈ H}.Finite

end OAI.NumberTheory.Transcendence.Arith
