module

public import OAI.NumberTheory.Langlands.LocalChar.Epsilon
public import OAI.NumberTheory.Langlands.LocalChar.Conductor
public import OAI.NumberTheory.Langlands.MerRegular
public import OAI.NumberTheory.Langlands.AddCharacter.Conductor
public import OAI.NumberTheory.Langlands.StdCharacter

/-!
# The local theory of Tate zeta integrals

API; assumption `[LocalTate]` or `[LocalTateAt K]` for consumers.
Use `LocalTateAt` fields with either assumption.
-/

public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands

open Langlands

namespace LocalChar

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [MeasurableSpace K]
variable (χ : LocalChar K) (μ : Measure Kˣ) (f : K → ℂ)

/-- Meromorphic continuation of the local zeta integral for a Schwartz–Bruhat test. -/
def zetaMer : Mer :=
  Classical.epsilon fun g : Mer ↦ ∀ s : ℂ, 0 < s.re + χ.exponent → g s = χ.zeta μ f s

theorem zetaMer_spec_of_exists
    (h : ∃ g : Mer, ∀ s : ℂ, 0 < s.re + χ.exponent → g s = χ.zeta μ f s) :
    ∀ s : ℂ, 0 < s.re + χ.exponent → χ.zetaMer μ f s = χ.zeta μ f s :=
  Classical.epsilon_spec h

/-- Entire normalization of the local zeta integral. -/
@[expose] def zetaNorm : Mer := χ.zetaMer μ f / χ.L.val

end LocalChar

class LocalTateAt (K : Type) [NontriviallyNormedField K] [LocalFld K] : Prop where
  -- Integral
  integrable [MeasurableSpace K] [BorelSpace K]
    (χ : LocalChar K) (μ : Measure Kˣ) [μ.IsHaarMeasure]
    {f : K → ℂ} (hf : IsLocalSB f)
    {s : ℂ} (hs : 0 < s.re + χ.exponent) :
    Integrable (χ.integrand f s) μ
  zetaMer_apply [MeasurableSpace K] [BorelSpace K]
    (χ : LocalChar K) (μ : Measure Kˣ) [μ.IsHaarMeasure]
    {f : K → ℂ} (hf : IsLocalSB f)
    {s : ℂ} (hs : 0 < s.re + χ.exponent) :
    χ.zetaMer μ f s = χ.zeta μ f s
  zetaNorm_entire [MeasurableSpace K] [BorelSpace K]
    (χ : LocalChar K) (μ : Measure Kˣ) [μ.IsHaarMeasure]
    {f : K → ℂ} (hf : IsLocalSB f)
    (s : ℂ) :
    AnalyticAt ℂ (χ.zetaNorm μ f) s
  exists_zetaMer_eq_L [MeasurableSpace K] [BorelSpace K]
    (χ : LocalChar K) (μ : Measure Kˣ) [μ.IsHaarMeasure] :
    ∃ f, IsLocalSB f ∧ χ.zetaMer μ f = χ.L.val
  -- FE
  zetaMer_FE [MeasurableSpace K] [BorelSpace K]
    (χ : LocalChar K) {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (μ : Measure Kˣ) [μ.IsHaarMeasure] {f : K → ℂ} (hf : IsLocalSB f) :
    (χ⁻¹.zetaMer μ (ψ.fourier f)).reflect 1 = (χ.gamma ψ).val * χ.zetaMer μ f
  isGamma (χ : LocalChar K) {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    χ.IsGamma ψ (χ.gamma ψ)
  -- Factors
  epsilon_arch [IsArch K] (χ : LocalChar K) :
    χ.epsilon (stdCharacter K) =
      MerUnits.const (Units.mk0 Complex.I Complex.I_ne_zero ^ χ.weight.natAbs)
  epsilon_finite [IsUltrametricDist K]
    (χ : LocalChar K) {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    χ.epsilon ψ = MerUnits.const (χ.rootNumber ψ) *
      (MerUnits.expLinear (-((χ.conductor : ℂ) + ψ.conductor) *
        Real.log (resCard K))).translate (-(1/2))
  rootNumber_unramified [IsUltrametricDist K] {χ : LocalChar K} (hχ : χ.Unramified)
    {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    χ.rootNumber ψ = χ (uniformizer K) ^ ψ.conductor
  ord_epsilon (χ : LocalChar K) {ψ : AddCharacter K} (hψ : ψ ≠ 1) (s : ℂ) :
    (χ.epsilon ψ).ord s = 0
  coe_rootNumber (χ : LocalChar K) {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    (χ.rootNumber ψ : ℂ) = χ.epsilon ψ (1/2)
  norm_rootNumber {χ : LocalChar K} (hχ : χ.IsUnitary)
    {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    ‖(χ.rootNumber ψ : ℂ)‖ = 1
  gamma_mul_normPow (χ : LocalChar K) {ψ : AddCharacter K} (hψ : ψ ≠ 1) (z : ℂ) :
    (χ * LocalChar.normPow K z).gamma ψ = (χ.gamma ψ).translate z
  epsilon_mul_normPow (χ : LocalChar K) {ψ : AddCharacter K} (hψ : ψ ≠ 1) (z : ℂ) :
    (χ * LocalChar.normPow K z).epsilon ψ = (χ.epsilon ψ).translate z
  gamma_inv (χ : LocalChar K) {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    χ.gamma ψ * (χ⁻¹.gamma ψ).reflect 1 = MerUnits.const (χ (-1))
  epsilon_inv (χ : LocalChar K) {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    χ.epsilon ψ * (χ⁻¹.epsilon ψ).reflect 1 = MerUnits.const (χ (-1))
  epsilon_scale (χ : LocalChar K) {ψ : AddCharacter K} (hψ : ψ ≠ 1) (a : Kˣ) :
    χ.epsilon (ψ.scale a) =
      MerUnits.const (χ a) *
        (MerUnits.expLinear (Real.log (modulus K a))).translate (-(1/2)) * χ.epsilon ψ

/-- The local theory over every local field. -/
class LocalTate : Prop where
  atField (K : Type) [NontriviallyNormedField K] [LocalFld K] : LocalTateAt K

  gamma_eq_of_iso {K K' : Type}
    [NontriviallyNormedField K] [LocalFld K] [NontriviallyNormedField K'] [LocalFld K']
    (e : K ≃+* K') (he : Continuous e)
    {χ : LocalChar K} {χ' : LocalChar K'} {ψ : AddCharacter K} {ψ' : AddCharacter K'}
    (hχ : ∀ x, χ x = χ' (Units.map e.toRingHom.toMonoidHom x))
    (hψ : ∀ x, ψ x = ψ' (e x)) (h : ψ ≠ 1) :
    χ.gamma ψ = χ'.gamma ψ'

attribute [instance] LocalTate.atField

end OAI.NumberTheory.Langlands
