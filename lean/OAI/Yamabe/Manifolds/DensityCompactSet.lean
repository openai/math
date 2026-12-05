module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace OAI

/-! # Compact-set integrals -/

open Set Filter Topology MeasureTheory

namespace Yamabe.Manifolds

/-- Integrability using finiteness just on the compact set itself. -/
public theorem integrableOn_of_continuousOn_compact
    {X V : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup V] {μ : Measure X} {K : Set X} {f : X → V}
    (hf : ContinuousOn f K) (hK : IsCompact K) (hμ : μ K ≠ ⊤) :
    IntegrableOn f K μ := by
  have := isFiniteMeasure_restrict.mpr hμ
  have h := hf.integrableOn_compact (μ := μ.restrict K) hK
  rwa [IntegrableOn, Measure.restrict_restrict_of_subset (Subset.refl K)] at h

/-- Continuity of a compact-set integral under dependence on an arbitrary
topological parameter. -/
public theorem continuousOn_setIntegral_of_compact
    {T X V : Type*} [TopologicalSpace T] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure X} {s : Set T} {K : Set X} {f : T × X → V}
    (hK : IsCompact K) (hμ : μ K ≠ ⊤)
    (hf : ContinuousOn f (s ×ˢ K)) :
    ContinuousOn (fun t => ∫ x in K, f (t, x) ∂μ) s := by
  have hi (t : T) (ht : t ∈ s) : IntegrableOn (fun x => f (t, x)) K μ :=
    integrableOn_of_continuousOn_compact
      (hf.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun _ hx => ⟨ht, hx⟩))
      hK hμ
  intro t ht
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (μ.real K)
  rw [mul_comm] at hδε
  obtain ⟨v, hv, h⟩ := hK.mem_uniformity_of_prod (f := fun t x => f (t, x))
    hf ht (Metric.dist_mem_uniformity hδ)
  filter_upwards [hv, self_mem_nhdsWithin] with t' ht' hs'
  rw [dist_eq_norm, ← integral_sub (hi t' hs') (hi t ht)]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr hμ) ?_) hδε
  intro x hx
  rw [← dist_eq_norm]
  exact le_of_lt (h t' ht' x hx)

end Yamabe.Manifolds

end OAI
