module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Imaginary quadratic fields
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open NumberField

/-- An imaginary quadratic field. -/
def ImagQuad (F : Type) [Field F] [NumberField F] : Prop :=
  Module.finrank ℚ F = 2 ∧ IsTotallyComplex F

/-- An imaginary quadratic field split at p. -/
def ImagSplit (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] : Prop :=
  ImagQuad F ∧ Nonempty (F →+* ℚ_[p])

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

theorem ImagQuad.quadratic (h : ImagQuad F) : Algebra.IsQuadraticExtension ℚ F := ⟨h.1⟩

theorem ImagQuad.galois (h : ImagQuad F) : IsGalois ℚ F := by
  have := h.quadratic
  infer_instance

theorem ImagQuad.cmField (h : ImagQuad F) : IsCMField F := by
  have := h.quadratic
  have := h.2
  exact IsCMField.ofCMExtension ℚ _

end OAI.NumberTheory.Langlands
