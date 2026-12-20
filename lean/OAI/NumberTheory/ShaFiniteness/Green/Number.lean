module
public import OAI.NumberTheory.ShaFiniteness.Green.Galois
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Ambient number fields
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open IntermediateField

variable {K L : Amb}

instance : NumberField (⊥ : Amb) := NumberField.of_module_finite ℚ _

instance [NumberField K] [NumberField L] : NumberField ↥(K ⊔ L) :=
  NumberField.of_module_finite ℚ _

instance [NumberField K] (f : ℂ →ₐ[ℚ] ℂ) : NumberField (K.map f) :=
  NumberField.of_module_finite ℚ _

instance {ι : Type*} [Finite ι] (K : ι → Amb) [∀ i, NumberField (K i)] :
    NumberField ↥(⨆ i, K i) :=
  NumberField.of_module_finite ℚ _

lemma numberField_mono [NumberField L] (h : K ≤ L) : NumberField K :=
  have : FiniteDimensional ℚ K :=
    FiniteDimensional.of_injective (inclusion h).toLinearMap (inclusion h).injective
  NumberField.of_module_finite ℚ _

lemma numberField_adjoin {s : Set ℂ} (hs : s.Finite) (h : ∀ x ∈ s, x ∈ alg) :
    NumberField (adjoin ℚ s) :=
  letI : Finite s := hs
  have : FiniteDimensional ℚ (adjoin ℚ s) :=
    finiteDimensional_adjoin (fun x hx => (mem_algebraicClosure_iff.mp (h x hx)).isIntegral)
  NumberField.of_module_finite ℚ _

lemma exists_numberField {x} (hx : x ∈ alg) : ∃ K : Amb, NumberField K ∧ x ∈ K :=
  ⟨_,numberField_adjoin (Set.finite_singleton x) (by simpa),mem_adjoin_simple_self _ _⟩

lemma le_alg (K : Amb) [NumberField K] : K ≤ alg :=
  le_algebraicClosure _ _ K

lemma mem_alg_of_finite_orbit {x} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ g : AutC, Fixes g alg → g x ∈ s) : x ∈ alg := by
  have := isAlgebraic_of_finite_orbit hs h
  apply mem_algebraicClosure_iff.mpr
  by_contra h'
  exact Transcendental.algebraicClosure h' this

end OAI.NumberTheory.ShaFiniteness
