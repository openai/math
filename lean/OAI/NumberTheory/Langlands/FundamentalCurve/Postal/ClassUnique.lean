module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Postal
import OAI.NumberTheory.Langlands.GoodContact

/-! Characterizing class law via invariance. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Postal

open MeasureTheory.Langlands

open _root_.MeasureTheory Set
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    (f : K →ₜ* G)
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

omit [SecondCountableTopology K] in
theorem class_unique (x : G) (μ : Measure G) [IsProbabilityMeasure μ]
    (hi : ∀ k : KF K ι, μ.map (fun g => f k * g * (f k)⁻¹) = μ)
    (ha : ∀ᵐ g ∂μ, g ∈ classOf f ι x) :
    μ = classLaw f ι x := by
  let H := KF K ι
  let a (k : H) (g) := f k * g * (f k)⁻¹
  have hc : Measurable (Function.uncurry a) :=
    (show Continuous (fun p : H × G => a p.1 p.2) by unfold a; fun_prop).measurable
  have h1 k : Measurable (a k) := hc.comp (measurable_const.prodMk measurable_id)
  have h2 g : Measurable (a · g) := hc.comp (measurable_id.prodMk measurable_const)
  ext s hs
  let I := s.indicator (fun _ => (1:ℝ≥0∞))
  have hI : Measurable I := measurable_const.indicator hs
  have l k : ∫⁻ g, I (a k g) ∂μ = μ s := by
    rw [← lintegral_map hI (h1 k), show μ.map (a k) = μ from hi k]
    simp [I, lintegral_indicator hs]
  calc
    _ = ∫⁻ k, ∫⁻ g, I (a k g) ∂μ ∂haarProb H := by simp [l]
    _ = ∫⁻ g, ∫⁻ k, I (a k g) ∂haarProb H ∂μ :=
      lintegral_lintegral_swap (hI.comp hc).aemeasurable
    _ = ∫⁻ _ : G, classLaw f ι x s ∂μ := ?_
    _ = _ := by simp
  refine lintegral_congr_ae (ha.mono ?_)
  rintro g ⟨l,rfl⟩
  change ∫⁻ k, I (a k (a l x)) ∂haarProb H = _
  simp_rw [show ∀ k, a k (a l x) = a (k*l) x from fun k => by simp [a,mul_assoc]]
  let J (k) := I (a k x)
  rw [show (fun k => I (a (k*l) x)) = (fun k => J (k*l)) from rfl,
      lintegral_mul_right_eq_self J l]
  change ∫⁻ k, I (a k x) ∂haarProb H = _
  rw [← lintegral_map hI (h2 x)]
  rw [← mapOrZero_eq_map (h2 x).aemeasurable]
  change ∫⁻ g, I g ∂classLaw f ι x = _
  simp [I, lintegral_indicator hs]

theorem class_support (g) : (classLaw f ι g).support = classOf f ι g := by
  unfold classLaw classOf
  have hc : Continuous (fun k : KF K ι => f k * g * (f k)⁻¹) := by fun_prop
  rw [mapOrZero_eq_map hc.aemeasurable, GoodContact.support_map _ hc.isProperMap, Measure.support_eq_univ, image_univ]

end OAI.NumberTheory.Langlands.FundamentalCurve.Postal
