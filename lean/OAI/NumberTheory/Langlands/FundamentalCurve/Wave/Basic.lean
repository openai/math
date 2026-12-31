module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Defs
public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder
public import OAI.NumberTheory.Langlands.FiniteOffOne

/-!
# Basic wave laws for the distribution and measure

These consequences of the Lévy formula also hold after the scaled restriction
to an open subgroup. The cubic law (`eq_integral_prod`) amounts to testing with a
vanishing 2-jet, so both symmetrization and the diffusion term can be omitted.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open MeasureTheory.Langlands

open _root_.MeasureTheory TimeGroup
open scoped ComplexConjugate

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]

/-- Basic laws of the wave distribution and measure. -/
structure Basic (D : (TimeGroup K → ℂ) → ℂ) (μ : Measure (TimeGroup K)) : Prop where
  add {f g : TimeGroup K → ℂ} : CylTest f → CylTest g → D (f + g) = D f + D g
  smul (c : ℂ) {f : TimeGroup K → ℂ} : CylTest f → D (c • f) = c • D f
  real {f : TimeGroup K → ℂ} : CylTest f → D (fun z => conj (f z)) = conj (D f)
  central (a : TimeGroup K) {f : TimeGroup K → ℂ} : CylTest f →
    D (fun z => f (a * z * a⁻¹)) = D f
  inversion {f : TimeGroup K → ℂ} : CylTest f → D (fun z => f z⁻¹) = D f
  finite : FiniteOffOne μ
  map_inv : mapOrZero Inv.inv μ = μ
  map_conj (a : TimeGroup K) : mapOrZero (fun z => a * z * a⁻¹) μ = μ
  eq_integral {f : TimeGroup K → ℂ} : CylTest f → 1 ∉ tsupport f → D f = ∫ z, f z ∂μ
  integrable {f : TimeGroup K → ℂ} : CylTest f → (∀ z, f z⁻¹ = f z) → f 1 = 0 →
    Integrable f μ
  integrable_prod {f g : TimeGroup K → ℂ} :
    CylTest f → CylSmooth g → f 1 = 0 → g 1 = 0 → Integrable (f * g) μ
  eq_integral_prod {f g h : TimeGroup K → ℂ} :
    CylTest f → CylSmooth g → CylSmooth h → f 1 = 0 → g 1 = 0 → h 1 = 0 →
      D (f * g * h) = ∫ z, f z * g z * h z ∂μ

theorem Basic.map_inv_eq {D : (TimeGroup K → ℂ) → ℂ} {μ : Measure (TimeGroup K)}
    (h : Basic D μ) : μ.map Inv.inv = μ :=
  (mapOrZero_eq_self_iff.mp h.map_inv).2

theorem Basic.map_conj_eq {D : (TimeGroup K → ℂ) → ℂ} {μ : Measure (TimeGroup K)}
    (h : Basic D μ) (a : TimeGroup K) : μ.map (fun z ↦ a * z * a⁻¹) = μ :=
  (mapOrZero_eq_self_iff.mp (h.map_conj a)).2

/-- Vanishing of the diffusion term. -/
def HasNoDiffusion (D : (TimeGroup K → ℂ) → ℂ) (μ : Measure (TimeGroup K)) : Prop :=
  ∀ ⦃f : TimeGroup K → ℂ⦄, CylTest f → (∀ z, f z⁻¹ = f z) → f 1 = 0 →
    D f = ∫ z, f z ∂μ

variable (K)

/-- Vanishing of diffusion on the full group (conclusion in §21). -/
class NoDiffusion [Wave K] : Prop where
  law : HasNoDiffusion (L K) (omega K)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
