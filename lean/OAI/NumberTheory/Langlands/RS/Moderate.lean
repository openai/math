module

public import OAI.NumberTheory.Langlands.MGL.Split
public import OAI.NumberTheory.Langlands.HeightDefs

/-!
# Moderate growth and the split central exponent
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.RS

open MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

/-- Continuous automorphic function of moderate growth. No smoothness conditions. -/
structure IsModerate (f : MGL n (Adele F) → ℂ) : Prop where
  continuous : Continuous f
  rat (γ : MGL n F) (g) : f (rat γ * g) = f g
  bound : ∃ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ g, ‖f g‖ ≤ C * height g ^ d

/-- Covariance under the split center with exponent `c`, i.e. `|det|^c`. -/
def SplitEigen (c : ℂ) (f : MGL n (Adele F) → ℂ) : Prop :=
  ∀ t g, f (split n F t * g) = Complex.exp (c * t.toAdd) * f g

lemma IsModerate.qbound {f : MGL n (Adele F) → ℂ} (hf : IsModerate f) :
    ∃ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ g, ‖f g‖ ≤ C * qheight g ^ d := by
  obtain ⟨d,C,hC,h⟩ := hf.bound
  refine ⟨d, C * 2 ^ d, by positivity, fun g => ?_⟩
  have lt : qheight g < 2 * qheight g := by linarith [qheight_pos g]
  obtain ⟨γ, hγ⟩ := exists_lt_of_ciInf_lt (show (⨅ γ : MGL n F, height (MGL.rat γ * g)) < _ from lt)
  rw [mul_assoc, ← mul_pow, ← hf.rat γ g]
  exact (h _).trans <| mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (height_pos _).le hγ.le _) hC.le

end OAI.NumberTheory.Langlands.RS
