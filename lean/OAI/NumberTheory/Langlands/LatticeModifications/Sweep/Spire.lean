module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Basic.Real.Basic

/-!
# Single-aperture polynomial law with leading value
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open Polynomial

/-- One univariate polynomial predicts all readings `b` at each
aperture `a`. Put geometry and range restrictions into the graph
`f a b`. Doesn't require the graph to be total. -/
def Spire (d : ℕ) (l : ℝ) (f : ℚ → ℝ → Prop) : Prop :=
  ∃ p : ℝ[X], p.natDegree ≤ d ∧ p.eval 0 = l ∧
    ∀ ⦃a b⦄, f a b → p.eval (a:ℝ) = b

namespace Spire

variable {d D : ℕ} {l : ℝ} {f g : ℚ → ℝ → Prop}

lemma restrict (h : Spire d l f) (hf : ∀ ⦃a b⦄, g a b → f a b) : Spire d l g := by
  obtain ⟨p,h,j,k⟩ := h
  exact ⟨p,h,j,fun _ _ e => k (hf e)⟩

lemma widen (h : Spire d l f) (le : d ≤ D) : Spire D l f := by
  obtain ⟨p,h,j,k⟩ := h
  exact ⟨p,h.trans le,j,k⟩

end Spire

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
