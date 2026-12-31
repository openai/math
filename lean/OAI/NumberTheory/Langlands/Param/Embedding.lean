module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Moving a parameter into a uniform algebra

Abstract extension lemma. The source field is generated topologically-algebraically by a
parameter. We prescribe its image, with analytic inverse. The valuations may scale
by a factor depending on the point. Analyticity just means membership in `R`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Param

open Polynomial

variable {F S : Type} [NormedField F]

structure Uniform (R : Subalgebra F (S → F)) : Prop where
  bounded {f : S → F} : f ∈ R → ∃ M, ∀ x, ‖f x‖ ≤ M
  closed {f : S → F} : (∀ ε : ℝ, 0 < ε → ∃ g ∈ R, ∀ x, ‖f x - g x‖ ≤ ε) → f ∈ R

/-- Existence of roots after specializing a field. -/
def HasRoots (R : Subalgebra F (S → F)) : Prop :=
  ∀ (K : Type) [Field K] (e : S → K →+* F), (∀ a, (fun x => e x a) ∈ R) →
    ∀ p : K[X], p.Monic → Irreducible p →
      ∃ f ∈ R, ∀ x, (p.map (e x)).eval (f x) = 0

/-- No proper closed relatively algebraically closed subfield contains `t`. -/
def Generates (t : F) : Prop :=
  ∀ K : Subfield F, t ∈ K → IsClosed (K : Set F) →
    (∀ a : F, IsIntegral K a → a ∈ K) → ∀ a : F, a ∈ K

def EmbeddingTheorem : Prop :=
  ∀ {F S : Type} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
    {R : Subalgebra F (S → F)}, Uniform R → HasRoots R →
    ∀ (k : Subfield F), (∀ a ∈ k, a ≠ 0 → ‖a‖ = 1) →
    ∀ {t : F}, 0 < ‖t‖ → ‖t‖ < 1 → Generates t →
    ∀ {z : S → F}, z ∈ R → z⁻¹ ∈ R →
    ∀ {c : S → ℝ}, (∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ c x) → (∀ x, ‖z x‖ = ‖t‖ ^ c x) →
      ∃ e : S → F →+* F,
        (∀ a, (fun x => e x a) ∈ R) ∧
        (∀ x a, ‖e x a‖ = ‖a‖ ^ c x) ∧
        (∀ x a, a ∈ k → e x a = a) ∧
        ∀ x, e x t = z x

end OAI.NumberTheory.Langlands.Param
