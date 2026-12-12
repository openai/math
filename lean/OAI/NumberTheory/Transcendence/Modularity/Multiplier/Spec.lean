module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Multiplier
public import OAI.NumberTheory.Transcendence.Modularity.Residual
public import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# Multiplier inputs to descent and lowering
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Multiplier

open Nat (Primes)
open UpperHalfPlane
open scoped MatrixGroups


abbrev TraceIndex (q : Primes) := (GLq.K q) ⧸ (GLq.Kp q 1).subgroupOf (GLq.K q)

/-- Principal q-level, integral expansions on K, prescribed level-one trace. -/
structure TraceTo (p q : Primes) (k : ℕ) (H : ℍ → ℂ) (h : GLAd → ℍ → ℂ) : Prop
    extends Multiplier k h where
  inv (g : GLAd) (a : GLAd) (ha : a ∈ GLAd.K) (hq : a q ∈ GLq.Kp q 1) :
    h (g * a) = h g
  integral (g : GLAd) (hg : g ∈ GLAd.K) (r : ℚ) : Integral p (Q r (h g))
  trace [Fintype (TraceIndex q)] :
    ∑ a : TraceIndex q, h (GLAd.single q a.out.val) = H

/-- Descent multiplier, trace a controlled scalar times a fixed discriminant power. -/
class TraceTheorem : Prop where
  exists_trace (p : Primes) :
    ∃ (c D : ℕ), 0 < c ∧ 0 < D ∧ ∀ q : Primes, 2 < q.val → q ≠ p →
    ∃ h, TraceTo p q (12*D)
      (((c:ℂ) * (2 * q.val)) • (ModularForm.discriminant ^ D)) h

/-- q-Iwahori character, full level elsewhere, expansion congruent to 1. -/
structure DiamondLike (p q : Primes) (χ : GLq.I q →* ℂ) (k : ℕ)
    (h : GLAd → ℍ → ℂ) : Prop extends Multiplier k h where
  diamond (g : GLAd) (a : GLAd) (ha : a ∈ GLAd.K) (hq : a q ∈ GLq.I q) :
    h (g * a) = χ ⟨a q, hq⟩ • h g
  congr (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p.val)
    (g : GLAd) (hg : g p ∈ GLq.K p) (r : ℚ) :
    pnorm p (Q r (h g) - if r = 0 then 1 else 0) ≤ pnorm p (ζ - 1)

/-- Lowering multiplier, with prescribed diamond character. -/
class DiamondTheorem : Prop where
  exists_diamond (p : Primes) (hp : p.val = 3 ∨ p.val = 5)
    (q : Primes) (hq : 2 < q.val) (hne : q ≠ p)
    (χ : GLq.I q →* ℂ) (hχ : ∀ a, χ a ^ p.val = 1)
    (htriv : ∀ a : GLq.I q, a.val ∈ GLq.Kp q 1 → χ a = 1) :
    ∃ (k : ℕ), 0 < k ∧ ∃ h, DiamondLike p q χ k h

end OAI.NumberTheory.Transcendence.Modularity.Multiplier
