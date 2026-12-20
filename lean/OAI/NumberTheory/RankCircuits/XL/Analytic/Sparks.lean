module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Globe
public import OAI.NumberTheory.RankCircuits.XL.Auto.LoopLaw

/-!
# Sparks: Loop bridge target

Character germs via holomorphic roots on ℍ. Definition and intended laws.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

open UpperHalfPlane Filter FieldChart
open scoped Manifold

variable {p : Primes}

/-- A character on Divs (for values of the multiplier system). -/
def chime (x : Divs p) : ℂ :=
  Classical.epsilon fun c => ∃ k a : ℕ,
    a • Divs.coin p k = x ∧ (arch (zeta (p.val ^ k))) ^ a = c

/-- Witness for a character germ. -/
structure Flicker (w : V p) (f : QG → Divs p) (k : ℕ) (x : X) (F : ℍ → ℂ) : Prop where
  rep : Rep (p.val ^ k) w x
  light : Light x
  holo : MDiff F
  root : F ^ (p.val ^ k) = face x
  dance : ∀ᶠ γ in congrFilter, ∀ τ : ℍ, F (γ • τ) = chime (f γ) * F τ

/-- The character germ matches the horizontal Kummer class. -/
def Loop : V p → (QG → Divs p) → Prop :=
  stopDelta (fun w f => ∃ k x F, Flicker w f k x F)

class Sparks : Prop extends Globe where
  law (p : Primes) : LoopLaw p Loop
  stage {p : Primes} {N : ℕ} {w : V p} {f : QG → Divs p}
    (hN : 3 ≤ N) (h : Loop w f) (hf : Par N f) : At N w

end OAI.NumberTheory.RankCircuits.XL.Analytic
