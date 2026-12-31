module

public import OAI.NumberTheory.Langlands.Length.LengthPrecomp
public import OAI.NumberTheory.Langlands.ELength

/-! # Precomposing extended length -/

public section

namespace OAI.NumberTheory.Langlands.Length

open scoped ENNReal

variable {C : Ac} [Abel C] {D : Ac} [Abel D] {F : AF C D}
variable (ℓ : Length D ℝ≥0∞) (h : F.Exact) {X : C}

@[simp] theorem precomp_eGap (S T : Sb X) :
    (ℓ.precomp h).eGap S T = ℓ.eGap (F.sub S) (F.sub T) :=
  ℓ.precomp_rk_incl_proj h S T

@[simp] theorem precomp_sbEDist (S T : Sb X) :
    (ℓ.precomp h).sbEDist S T = ℓ.sbEDist (F.sub S) (F.sub T) := by
  simp only [sbEDist, precomp_eGap]

end OAI.NumberTheory.Langlands.Length
