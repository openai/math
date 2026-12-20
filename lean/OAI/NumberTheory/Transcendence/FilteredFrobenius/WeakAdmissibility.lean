module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Basic.Real.Basic

/-!
# Weak admissibility (linear Frobenius)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.FilteredFrobenius

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

structure FiniteFiltration (F : ℤ → Submodule K V) : Prop where
  anti : Antitone F
  high : ∃ i, F i = ⊥
  low : ∃ i, F i = ⊤

/-- The Hodge number of a filtered subspace. -/
def hodgeNumber (F : ℤ → Submodule K V) (U : Submodule K V) : ℤ :=
  ∑ᶠ i : ℤ, i * ((Module.finrank K ↥(U ⊓ F i) : ℤ) -
    (Module.finrank K ↥(U ⊓ F (i+1)) : ℤ))

structure WeaklyAdmissible (abs : K → ℝ) (b : ℝ) (F : ℤ → Submodule K V)
    (φ : Module.End K V) : Prop where
  filtration : FiniteFiltration F
  bound (U : Submodule K V) (h : ∀ x ∈ U, φ x ∈ U) :
    abs ((φ.restrict (fun {x} => h x)).det) ≤ b ^ hodgeNumber F U
  whole : abs φ.det = b ^ hodgeNumber F ⊤

end OAI.NumberTheory.Transcendence.FilteredFrobenius
