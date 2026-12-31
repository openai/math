module

public import OAI.NumberTheory.Langlands.Jordan.Subdivision
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Quadrature on Jordan masks

Estimating an integral via nearly constant values on each piece of
a finite partition into Jordan masks. Used for exchange along a center.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Jordan

open Set MeasureTheory Filter Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} {E : Type*}

theorem parts_iUnion {Ω : Jordan μ} (p : Finpartition Ω) :
    (Ω : Set X) = ⋃ a ∈ p.parts, (a : Set X) := by
  ext x
  rw [mem_iUnion₂]
  exact ⟨fun h => by obtain ⟨a, ha, hx⟩ := (mem_part p h).exists; exact ⟨a,ha,hx⟩, fun ⟨_,ha,h⟩ => p.le ha h⟩

/-- A continuous function on the closure has small oscillation on the
closures of the parts. -/
theorem eventually_osc [OpensMeasurableSpace X] [LocallyCompactSpace X] [T2Space X]
    [SFinite μ] [PseudoMetricSpace E]
    {Ω : Jordan μ} {f : X → E} (hf : ContinuousOn f (closure (Ω : Set X)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Finpartition Ω in atBot, ∀ a ∈ p.parts,
      ∀ x ∈ closure (a : Set X), ∀ y ∈ closure (a : Set X), dist (f x) (f y) < ε := by
  let V (z : X) := (closure (Ω : Set X))ᶜ ∪ (f ⁻¹' Metric.ball (f z) (ε / 2))
  have hv : ∀ z ∈ closure (Ω : Set X), V z ∈ 𝓝 z := by
    intro z hz
    obtain ⟨s, hs, h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      ((hf z hz).preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ (half_pos hε)))
    exact mem_of_superset hs (fun x hx => or_iff_not_imp_left.mpr fun h' => h ⟨hx, not_not.mp h'⟩)
  filter_upwards [eventually_small Ω V hv] with p hp a ha x hx y hy
  obtain ⟨z, -, h⟩ := hp a ha
  have hd {w} (hw : w ∈ closure (a : Set X)) : dist (f w) (f z) < ε / 2 :=
    (h hw).resolve_left (not_not.mpr (closure_mono (p.le ha) hw))
  exact (dist_triangle_right ..).trans_lt ((add_lt_add (hd hx) (hd hy)).trans_eq
    (add_halves ε))

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {Ω : Jordan μ}

omit [NormedSpace ℝ E] in
/-- Integrability up to the closure. -/
theorem integrableOn [OpensMeasurableSpace X] [T2Space X] [IsFiniteMeasureOnCompacts μ]
    (hf : ContinuousOn f (closure (Ω : Set X))) :
    IntegrableOn f Ω μ :=
  (hf.integrableOn_compact Ω.isJordan.compact).mono_set subset_closure

theorem integral_split (p : Finpartition Ω) (hf : IntegrableOn f Ω μ) :
    ∫ x in Ω, f x ∂μ = ∑ a ∈ p.parts, ∫ x in a, f x ∂μ := by
  rw [parts_iUnion p]
  exact integral_biUnion_finset p.parts (fun a _ => a.measurableSet)
    (fun _ ha _ hb h => disjoint.mp (p.disjoint ha hb h))
    (fun _ ha => hf.mono_set (p.le ha))

theorem quadrature [IsFiniteMeasureOnCompacts μ] [CompleteSpace E]
    {p : Finpartition Ω} {v : Jordan μ → E} {ε : ℝ}
    (hf : IntegrableOn f Ω μ) (hv : ∀ a ∈ p.parts, ∀ x ∈ a, ‖f x - v a‖ ≤ ε) :
    ‖(∫ x in Ω, f x ∂μ) - ∑ a ∈ p.parts, μ.real a • v a‖ ≤ ε * μ.real Ω := by
  rw [integral_split p hf, ← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ a ∈ p.parts, ε * μ.real a := by
      apply Finset.sum_le_sum
      intro a ha
      rw [← setIntegral_const, ← integral_sub (hf.mono_set (p.le ha))
        (integrableOn_const a.finite)]
      exact norm_setIntegral_le_of_norm_le_const a.isJordan.measure_lt_top (hv a ha)
    _ = _ := by rw [← Finset.mul_sum, (maskAdd_real μ).sum_parts p]

end OAI.NumberTheory.Langlands.Jordan
