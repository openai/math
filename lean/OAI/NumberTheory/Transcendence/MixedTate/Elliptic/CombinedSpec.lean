module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.J
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Joint algebraic independence, analytic formulation (Paper 2, cor:combined)

This version eliminates all algebraic geometry from the statement: ask just
that the modular invariant be algebraic, and formulate nonisogeny/non-CM by
the absence of nontrivial fractional-linear relations over ℚ. We also want
the elliptic curve formulation itself; compare `CombinedElliptic`.
-/

open UpperHalfPlane

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- π; real logarithms of primes; ζ(2n+3) for n ≥ 0. -/
def baseValues : ((Unit ⊕ Nat.Primes) ⊕ ℕ) → ℂ :=
  Sum.elim
    (Sum.elim (fun _ => Real.pi) (fun p => Real.log (p : ℕ)))
    (fun n => riemannZeta (2 * n + 3))

/-- One triple per entry of `τ`. -/
def triples {ι : Type} (τ : ι → ℍ) : ι × Fin 3 → ℂ :=
  fun (i, k) => ![(τ i : ℂ), j' (τ i), j'' (τ i)] k

def CombinedAI {ι : Type} (τ : ι → ℍ) : Prop :=
  AlgebraicIndependent qbar (Sum.elim baseValues (triples τ))

/-- Non-CM & pairwise nonisogenous in the analytic formulation: the only
rational fractional-linear relations within the tuple are trivial ones. -/
def NoFractionalRelations {ι : Type} (τ : ι → ℍ) : Prop :=
  ∀ (i i' : ι) (a b c d : ℚ), c ≠ 0 ∨ d ≠ 0 →
    (a : ℂ) * τ i + b = ((c : ℂ) * τ i + d) * τ i' →
    i = i' ∧ b = 0 ∧ c = 0 ∧ a = d

/-- **Paper 2, cor:combined**, analytic formulation. -/
def Combined : Prop :=
  ∀ (s : ℕ) (τ : Fin s → ℍ), (∀ i, j (τ i) ∈ qbar) →
    NoFractionalRelations τ → CombinedAI τ

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
