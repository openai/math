module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.FTNoCharacter
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # A geometric finiteness principle (interface) -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.FT

variable {K : Type} [Field K]

/-- Points fixed by an endomorphism. -/
abbrev Fix (X : Scheme.{0}) (τ : K →+* K) :=
  { x : Sp K ⟶ X // Sp.map τ ≫ x = x }

/-- An invariant is stable if it agrees at points linked by a "silent path":
a test scheme on which ℤ/ℓℤ characters of the fundamental group vanish,
with an endomorphism, and equivariant endpoints. -/
def Stable (ℓ : ℕ) {X : Scheme.{0}} {τ : K →+* K}
    {α : Type} (mark : Fix X τ → α) : Prop :=
  ∀ (x y : Fix X τ) (T : Scheme.{0}) [PreconnectedSpace T],
    Silent T ℓ → ∀ (f : T ⟶ X) (g : T ⟶ T), g ≫ f = f →
    ∀ a b : Sp K ⟶ T, a ≫ f = x.val → b ≫ f = y.val →
      Sp.map τ ≫ a = a ≫ g → Sp.map τ ≫ b = b ≫ g →
      mark x = mark y

open Arith.Local

variable {p : ℕ} [Fact p.Prime]

def act (g : GQp p) : ℂ_[p] →+* ℂ_[p] :=
  MulSemiringAction.toRingHom _ _ g

lemma act_pow (g : GQp p) (n : ℕ) : act (g^n) = act g ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact RingHom.ext (one_smul (GQp p))
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact RingHom.ext (mul_smul (g^n) g)

/-- For almost all primes, stable invariants on a smooth affine have finite range. -/
class Finitude : Prop where
  finite (X : Scheme.{0}) [IsAffine X] (π : X ⟶ Sp ℚ) [Smooth π] (ℓ : Nat.Primes) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, ∀ (g : GQp p) (q : ℕ), 1 < q →
      IsGeoFrob g q →
      ∀ (α : Type) (mark : Fix X (act g) → α), Stable ℓ mark → (Set.range mark).Finite

end OAI.NumberTheory.Transcendence.MumfordTate.H.FT
