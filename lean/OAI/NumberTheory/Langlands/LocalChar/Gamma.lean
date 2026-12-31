module

public import OAI.NumberTheory.Langlands.LocalChar.Exponent
public import OAI.NumberTheory.Langlands.AddCharacter.LocalFourier
public import OAI.NumberTheory.Langlands.MerBasic

/-!
# Tate's γ-factor

Defined by the functional equation in a strip where both integrals converge.
Our convention is
`Z(f̂,χ⁻¹,1-s) = γ(s,χ,ψ) Z(f,χ,s)`,
with Fourier transform using `ψ(xy)`.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.LocalChar

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

/-- Integrand of the zeta integral. -/
def integrand (χ : LocalChar K) (f : K → ℂ) (s : ℂ) (x : Kˣ) : ℂ :=
  f x * χ x * normPow K s x

/-- Tate's local zeta integral before continuation, against a chosen multiplicative
Haar measure. For Schwartz–Bruhat `f`, it converges in `0 < re s + χ.exponent`. -/
def zeta [MeasurableSpace K] (χ : LocalChar K) (μ : Measure Kˣ) (f : K → ℂ) (s : ℂ) : ℂ :=
  ∫ x, χ.integrand f s x ∂μ

/-- Characterization of the meromorphic γ-factor. -/
def IsGamma (χ : LocalChar K) (ψ : AddCharacter K) (G : MerUnits) : Prop :=
  ∀ [MeasurableSpace K] [BorelSpace K] (μ : Measure Kˣ), μ.IsHaarMeasure →
    ∀ f : K → ℂ, IsLocalSB f →
    ∀ s : ℂ, s.re + χ.exponent ∈ Set.Ioo 0 1 →
    χ⁻¹.zeta μ (ψ.fourier f) (1 - s) = G s * χ.zeta μ f s


open Classical in
/-- Tate γ-factor for a nontrivial additive character. -/
@[no_expose] def gamma (χ : LocalChar K) (ψ : AddCharacter K) : MerUnits :=
  if h : ∃ G, χ.IsGamma ψ G then h.choose else 1

theorem isGamma_gamma_of_exists (χ : LocalChar K) (ψ : AddCharacter K)
    (h : ∃ G, χ.IsGamma ψ G) :
    χ.IsGamma ψ (χ.gamma ψ) := by
  rw [gamma, dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Langlands.LocalChar
