module

public import OAI.NumberTheory.Langlands.AddCharacter.Whittaker
public import OAI.NumberTheory.Langlands.UnipQ

/-!
# Global Whittaker coefficient
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

/-- Integral against the inverse Whittaker character. -/
def whittakerCoeff (ψ : AddCharacter (Adele F)) (f : G → ℂ) (g : G) : ℂ :=
  ∫ u : unip n (Adele F), f (u.val * g) * (ψ.whit u)⁻¹ ∂(unipDHaar n F)

lemma whittakerCoeff_right (ψ : AddCharacter (Adele F)) (f : G → ℂ) (g h : G) :
    whittakerCoeff ψ (fun x => f (x * h)) g = whittakerCoeff ψ f (g * h) := by
  simp only [whittakerCoeff, mul_assoc]

lemma whittakerCoeff_smul (ψ : AddCharacter (Adele F)) (c : ℂ) (f : G → ℂ) :
    whittakerCoeff ψ (c • f) = c • whittakerCoeff ψ f := by
  ext1 g
  simp only [whittakerCoeff, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

end OAI.NumberTheory.Langlands.MGL
