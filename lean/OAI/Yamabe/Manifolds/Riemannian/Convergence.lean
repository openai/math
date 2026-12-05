module

public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Manifolds.DensityCompactSet
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Manifolds.Riemannian.Riemannian
import OAI.Yamabe.Manifolds.ChangeOfVariables.Substitution
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.BundleParametricSections

namespace OAI

/-!
# Compact-set integrals for varying metrics

Reduce to a fixed finite measure by multiplying by the relative density.
Allowed parameter spaces need not be first countable or locally compact.
-/

namespace Yamabe.Manifolds.Riemannian.IntegralLimits

open Set Filter Topology MeasureTheory
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X E
variable {T V : Type} [TopologicalSpace T]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Set X}

private theorem cont [Space T] {s : Set T} {g : T × X → Gram E} {f : T × X → V}
    (hg : ((tangentBundle X).pull Prod.snd).SmoothFiberMetricOn ⊤ g (s ×ˢ K))
    (hf : ContinuousOn f (s ×ˢ K))
    (hK : IsCompact K) :
    ContinuousOn (fun t => ∫ x in K, f (t, x) ∂(volumeMeasure (X := X) (g ∘ Prod.mk t))) s := by
  let m (t : T) : Riemannian X := g ∘ Prod.mk t
  have hm (t : T) (ht : t ∈ s) : (m t).SmoothMetricOn ⊤ K := fun x hx =>
    (hg (t, x) ⟨ht, hx⟩).comp (f := Prod.mk t) (smoothWithin_const.prodMk smoothWithin_id)
      (fun _ hy => ⟨ht, hy⟩)
  intro t ht
  have hrel : ContinuousOn (fun z : T × X => (m z.1).relativeDensity (m t) z.2) (s ×ˢ K) := by
    intro z hz
    have h := (hm t ht z.2 hz.2).comp (f := Prod.snd) smoothWithin_snd
      (show MapsTo Prod.snd (s ×ˢ K) K from fun _ hy => hy.2)
    exact ((hg z hz).rel h).continuousWithinAt
  have hfin : (m t).volumeMeasure K < ⊤ := (hm t ht).volumeMeasure_lt_top hK
  have hc := continuousOn_setIntegral_of_compact hK hfin.ne (hrel.smul hf)
  suffices ContinuousOn (fun u => ∫ x in K, f (u, x) ∂(m u).volumeMeasure) s from this t ht
  apply hc.congr
  intro u hu
  have hcov := cov_relativeDensity hK.measurableSet (hm t ht) (hm u hu)
  have h := hcov.integral_image (fun x => f (u, x))
  rw [image_id] at h
  exact h

variable {s : Set (Param T × X)}
  {g : Riemannian (Param T × X)} {f : Param T × X → V}

public theorem continuousAt_setIntegral
    (hs : IsOpen s)
    (hg : g.SmoothMetricOn ⊤ s)
    (hf : ContinuousOn f s)
    (hK : IsCompact K) {t : Param T} (ht : K ⊆ Prod.mk t ⁻¹' s) :
    ContinuousAt (fun u => ∫ x in K, f (u, x) ∂(Riemannian.volumeMeasure (X := X) (g ∘ Prod.mk u))) t := by
  have hsub₀ : {t} ×ˢ K ⊆ s := by
    rintro ⟨u, x⟩ ⟨hu : u = t, hx⟩
    subst u
    exact ht hx
  obtain ⟨U, _, hU, -, htu, hsub₁, hsub₂⟩ :=
    generalized_tube_lemma isCompact_singleton hK hs hsub₀
  have hsub : U ×ˢ K ⊆ s := fun _ hz => hsub₂ ⟨hz.1, hsub₁ hz.2⟩
  rw [SmoothMetricOn, tangentBundle_param] at hg
  exact (cont (hg.mono hsub) (hf.mono hsub) hK).continuousAt
    (hU.mem_nhds (htu rfl))

public theorem continuous_setIntegral
    (hg : g.SmoothMetric ⊤)
    (hf : ContinuousOn f (univ ×ˢ K))
    (hK : IsCompact K) :
    Continuous (fun u => ∫ x in K, f (u, x) ∂(Riemannian.volumeMeasure (X := X) (g ∘ Prod.mk u))) := by
  rw [SmoothMetric, tangentBundle_param] at hg
  exact continuousOn_univ.mp (cont hg.smoothFiberMetricOn hf hK)

public theorem continuous_integral
    [CompactSpace X] [Space T]
    {g : T → Riemannian X} {f : T → X → V}
    (hg : ((tangentBundle X).pull Prod.snd).SmoothFiberMetric ⊤ (fun (p : T × X) => g p.1 p.2))
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun t => ∫ x, f t x ∂(g t).volumeMeasure) := by
  have h := cont hg.smoothFiberMetricOn (hf.continuousOn (s := univ ×ˢ univ)) isCompact_univ
  simp only [continuousOn_univ, setIntegral_univ] at h
  exact h

end Yamabe.Manifolds.Riemannian.IntegralLimits

end OAI

namespace OAI

/-! # Compact-set integrals for varying metrics -/

public section

namespace Yamabe.Manifolds.Riemannian

open Set Filter Topology MeasureTheory
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X E
variable {T V : Type} [TopologicalSpace T]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {s : Set (Param T × X)} {K : Set X}
  {g : Riemannian (Param T × X)} {f : Param T × X → V}

/-- Continuity of a compact-set integral with respect to metric volume,
for continuously varying metric and integrand, locally about a parameter. -/
theorem continuousAt_setIntegral
    (hs : IsOpen s)
    (hg : g.SmoothMetricOn ⊤ s)
    (hf : ContinuousOn f s)
    (hK : IsCompact K) {t : Param T} (ht : K ⊆ Prod.mk t ⁻¹' s) :
    ContinuousAt (fun u => ∫ x in K, f (u, x) ∂(Riemannian.volumeMeasure (X := X) (g ∘ Prod.mk u))) t :=
  IntegralLimits.continuousAt_setIntegral hs hg hf hK ht

/-- Continuity of a compact-set integral with global metric.
Integrand continuity needed just on the product with K. -/
theorem continuous_setIntegral
    (hg : g.SmoothMetric ⊤)
    (hf : ContinuousOn f (univ ×ˢ K))
    (hK : IsCompact K) :
    Continuous (fun u => ∫ x in K, f (u, x) ∂(Riemannian.volumeMeasure (X := X) (g ∘ Prod.mk u))) :=
  IntegralLimits.continuous_setIntegral hg hf hK

/-- Global variant, with family expressed using the pulled-up tangent bundle. -/
theorem continuous_integral
    [CompactSpace X] [Space T]
    {g : T → Riemannian X} {f : T → X → V}
    (hg : ((tangentBundle X).pull Prod.snd).SmoothFiberMetric ⊤ (fun (p : T × X) => g p.1 p.2))
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun t => ∫ x, f t x ∂(g t).volumeMeasure) :=
  IntegralLimits.continuous_integral (g := g) (f := f) hg hf

end Yamabe.Manifolds.Riemannian

end

end OAI
