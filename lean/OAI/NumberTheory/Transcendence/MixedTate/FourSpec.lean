module

public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # Four exponentials (paper 2, cor:four-exp, second paragraph) -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate

def FourExponentials : Prop :=
  (∀ x y : Fin 2 → ℂ, LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j, Transcendental ℚ (Complex.exp (x i * y j))) ∧
  (∀ x y : Fin 2 → ℂ, LinearIndependent qbar x → LinearIndependent qbar y →
    ∃ i j, x i * y j ∉ Submodule.span qbar (insert 1 {z | Complex.exp z ∈ qbar}))

end OAI.NumberTheory.Transcendence.MixedTate
