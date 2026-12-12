module
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Main

/-!
# A specialization principle, in universal form

This also handles specialization on a subgroup of algebraic numbers
and specialization to algebras with nilpotents.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms

variable {p : ℕ} [Fact p.Prime]

/-- The set of logarithms of algebraic numbers. -/
def logs (p : ℕ) [Fact p.Prime] : Set ℂ_[p] :=
  {x | ∃ a : ℂ_[p], a ≠ 0 ∧ IsAlgebraic ℚ a ∧ PadicComplex.log a = x}

/-- The algebra of polynomial expressions in logarithms of algebraic numbers. -/
abbrev logRing (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [Algebra k ℂ_[p]] :
    Subalgebra k ℂ_[p] :=
  Algebra.adjoin k (logs p)

/-- Universal specialization on logarithms.

Given elements `g x` that are logarithms, suppose we have desired images
`h x` in `A` respecting additive relations (`g`, `h` additive, kernels
nested). There exists a specialization realizing all these images.
Even if not every `g x` is a logarithm, we can still realize all the
requests for logarithms. -/
def Specialization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra k ℂ_[p]],
    (∀ x : k, IsAlgebraic ℚ (algebraMap k ℂ_[p] x)) →
    ∀ {G : Type} [AddCommGroup G] {A : Type} [CommRing A] [Algebra k A]
      (g : G →+ ℂ_[p]) (h : G →+ A), (∀ x, g x = 0 → h x = 0) →
      ∃ φ : logRing p k →ₐ[k] A, ∀ x (hx : g x ∈ logs p),
        φ ⟨g x, Algebra.subset_adjoin hx⟩ = h x

end OAI.NumberTheory.Transcendence.PadicLogarithms
