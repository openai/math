module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.DilationBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.ExpectedCost
import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.Charge

/-!
# Rescaling

Adapted from ExactCosts.Charge (and ExactCosts.Warm). Second-countability via
FieldComparison.Portion.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Concentration

open PeriodBounds ExactCosts MeasureTheory TopologicalSpace Arith
open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
attribute [local instance] Arith.primes_fact
open scoped BigOperators

variable {K : Type} [Field K] {B : ConicProfile K}
  {t u : ℝ} (ht : 0 < t) (hu : 0 < u)

section
variable [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K]

private abbrev scale (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice K t) : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice K u :=
  P.dilate (div_pos hu ht) (div_mul_cancel₀ _ ht.ne').symm

private theorem continuous_scale : Continuous (scale (K := K) ht hu) :=
  OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_dilate ..

private theorem translate_scale (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice K t) (z : Plane) :
    (scale ht hu P).translate z = scale ht hu (P.translate ((u/t)⁻¹ • z)) := by
  refine OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.ext fun L x => ?_
  simp [scale,OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.dilate_ρ,OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.translate_ρ, ← Layout.map_comp,
    Function.comp_def, smul_add]

private def finite [Countable K] (r : SpreadDescent K B t) : SpreadDescent K B u where
  law := r.law.map (scale ht hu)
  prob := (Measure.isProbabilityMeasure_map_iff (continuous_scale ht hu).measurable.aemeasurable).2 inferInstance
  invariant z := by
    conv => rhs; rw [← r.invariant ((u/t)⁻¹ • z)]
    rw [Measure.map_map (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_translate _).measurable
        (continuous_scale ht hu).measurable, Measure.map_map
        (continuous_scale ht hu).measurable (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_translate _).measurable]
    simp [Function.comp_def, translate_scale]
  upper := by
    rw [support_map _ (continuous_scale ht hu)]
    rintro _ ⟨P,hP,rfl⟩ X _ _ L x
    rw [scale, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.dilate_ρ, ← B.scale_cost ht hu _ _ (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_nonneg ..)]
    exact Real.rpow_le_rpow (P.nonneg ..) (r.upper P hP ..) (by positivity)

end

variable [NumberField K]

variable (p : Portion B t)

private def heat : Portion B u where
  law σ := (p.law σ).map (fun x => Warm.scale (v := none) x ht hu)
  prob σ := (Measure.isProbabilityMeasure_map_iff (Warm.continuous_scale (v := none) ht hu).measurable.aemeasurable).2 inferInstance
  kind σ := (p.kind σ).scale ht hu
  mirror σ := by rw [map_mirror_scale, p.mirror]
  finite c hc := by
    letI := c
    have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
    exact finite ht hu (p.finite c hc)

private theorem mean {X : Type} [Finite X] [Nonempty X] (v : RPlace)
    (L : Layout Plane X) (x : X → K) :
    (heat ht hu p).mean v L x =
      u/t * p.mean v (L.map ((u/t)⁻¹ • ·)) x := by
  cases v with
  | none =>
    rw [Portion.mean, Portion.mean, Finset.mul_expect]
    refine Finset.expect_congr rfl fun σ _ => ?_
    simp only [heat]
    rw [integral_map (Warm.continuous_scale (v := none) ht hu).measurable.aemeasurable
      (Thermal.continuous_log ..).aestronglyMeasurable]
    simp only [Warm.scale, Thermal.dilate_log, integral_const_mul]
  | some v =>
    rw [Portion.mean, Portion.mean, Finset.mul_expect]
    refine Finset.expect_congr rfl fun σ _ => ?_
    let := coldNorm v σ
    have : ((heat ht hu p).finiteAt v σ).law = (p.finiteAt v σ).law.map (scale ht hu) := rfl
    rw [this, integral_map (continuous_scale ht hu).measurable.aemeasurable
      (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_log ..).aestronglyMeasurable]
    simp only [scale, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.dilate_log, integral_const_mul]

private theorem pf (hp : p.PF) : (heat ht hu p).PF := by
  intro X _ _ L x hx
  have e (v) : (heat ht hu p).mean v L x - B.log L x =
      u/t * (p.mean v (L.map ((u/t)⁻¹ • ·)) x - B.log (L.map ((u/t)⁻¹ • ·)) x) := by
    rw [mean, B.log_smul _ (by positivity), mul_sub, mul_inv_cancel_left₀ (by positivity)]
  simp only [e,tsum_mul_left]
  exact ⟨(hp _ _ hx).1.mul_left _, mul_nonneg (by positivity) (hp _ _ hx).2⟩

public theorem portionScale : PortionScale := by
  intro K _ _ B t ht p hp u hu
  exact ⟨_, pf ht hu p hp⟩

public theorem reheat : DilationBounds := by
  intro K _ _ P t h
  let Q : Prices K := {
    bench := P.bench
    portion := fun u hu => heat (h u hu) hu (P.portion _ (h u hu))
    pf := fun u hu => pf _ _ _ (P.pf _ (h u hu))
  }
  exact ⟨Q, rfl, fun _ _ => ⟨fun _ => rfl, fun _ _ => rfl⟩⟩

end OAI.NumberTheory.Transcendence.VolumeComparison.Concentration
