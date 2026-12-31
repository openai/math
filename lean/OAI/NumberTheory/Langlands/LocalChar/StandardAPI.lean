module

public import OAI.NumberTheory.Langlands.LocalChar.Epsilon
public import OAI.NumberTheory.Langlands.MulHaar

/-!
# Standard test property for use in global theory
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open _root_.MeasureTheory

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
variable [MeasurableSpace K] [BorelSpace K]

/-- A standard local test. -/
structure IsStandardTest (χ : LocalChar K) (f : K → ℂ) : Prop where
  isLocalSB : IsLocalSB f
  zeta {s : ℂ} (hs : 0 < s.re + χ.exponent) : χ.zeta (mulHaar K) f s = χ.L s
  zeta_fourier {ψ : AddCharacter K} (hψ : ψ ≠ 1) {s : ℂ}
    (hs : s.re + χ.exponent < 1) :
    χ⁻¹.zeta (mulHaar K) (ψ.fourier f) (1-s) = χ.epsilon ψ s * χ⁻¹.L (1-s)
  zero {s : ℂ} (h : χ = normPow K s) : f 0 ≠ 0
  unramified [IsUltrametricDist K] (h : χ.Unramified) :
    f = (integers K : Set K).indicator 1

class StandardTheory : Prop where
  exists_test {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [MeasurableSpace K] [BorelSpace K] (χ : LocalChar K) :
    ∃ f, χ.IsStandardTest f

end OAI.NumberTheory.Langlands.LocalChar
