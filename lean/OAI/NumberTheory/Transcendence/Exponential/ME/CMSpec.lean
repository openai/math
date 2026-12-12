module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Spec
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

/-! # CM binomial exclusion input (paper 3)

This is a prerequisite from the multiplicative-independence argument.
We phrase the period hypothesis purely analytically, in terms of scaled
Eisenstein series. `Ω` corresponds to a holomorphic period on a CM elliptic
curve. The statement gives fixed-degree separation for both twists by
periods `Ω` and `2πi/Ω`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Complex ModularForm
open UpperHalfPlane hiding I
open scoped Real

def CMSeparation : Prop :=
  ∀ (τ : ℍ) (Ω : ℂ), Ω ≠ 0 → (minpoly ℚ (τ : ℂ)).natDegree = 2 →
    E₄ τ / (Ω / (2 * π * I)) ^ 4 ∈ qbar →
    E₆ τ / (Ω / (2 * π * I)) ^ 6 ∈ qbar →
    ∀ α : qbar, Separated (Ω * exp α) ∧ Separated ((2 * π * I) / Ω * exp α)

end OAI.NumberTheory.Transcendence.Exponential.ME
