module

public import OAI.NumberTheory.Langlands.PhaseLaw
import OAI.MeasureTheory.Langlands.SineStability

/-!
# Stability and uniqueness of the phase measure
-/

public section

namespace OAI.NumberTheory.Langlands.PhaseLaw

open Analysis.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory Filter Topology

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {m n : ℝ} {z w : ℂ} {r s : ℝ → ℝ} {a b : ℝ}

lemma unique (h : PhaseLaw μ m z r) (g : PhaseLaw ν n w s) (eq : ∀ p, r p = s p) : μ = ν := by
  obtain ⟨a, b, hab⟩ := h.bounded
  obtain ⟨c, d, hcd⟩ := g.bounded
  exact ext_of_sineTransform (isCompact_Icc.union isCompact_Icc)
    (hab.mono fun _ hx => Or.inl hx) (hcd.mono fun _ hx => Or.inr hx)
    (fun p => by rw [h.test, g.test, eq])

lemma add (h : PhaseLaw μ m z r) (g : PhaseLaw ν n w s) :
    PhaseLaw (μ + ν) (m + n) (z + w) (fun p => r p + s p) where
  bounded := by
    obtain ⟨a, b, hab⟩ := h.bounded
    obtain ⟨c, d, hcd⟩ := g.bounded
    refine ⟨min a c, max b d, ?_⟩
    rw [ae_add_measure_iff]
    exact ⟨hab.mono fun _ hx => Set.Icc_subset_Icc (min_le_left ..) (le_max_left ..) hx,
      hcd.mono fun _ hx => Set.Icc_subset_Icc (min_le_right ..) (le_max_right ..) hx⟩
  mass := by
    rw [← h.mass, ← g.mass, Measure.real, Measure.add_apply]
    exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
  charge := by rw [integral_add_measure (integrable_ray μ) (integrable_ray ν), h.charge, g.charge]
  test p := by rw [sineTransform_add, h.test, g.test]

omit [IsFiniteMeasure μ] in
lemma shift (h : PhaseLaw μ m z r) (c : ℝ) :
    PhaseLaw (μ.map (· + c)) m (z * ray c) (fun p => r (p - c)) := by
  have hm : Measurable (fun x => x + c) := by fun_prop
  refine ⟨?_, ?_, ?_, fun p => ?_⟩
  · obtain ⟨a, b, hab⟩ := h.bounded
    refine ⟨a + c, b + c, ?_⟩
    refine (ae_map_iff hm.aemeasurable measurableSet_Icc).mpr ?_
    filter_upwards [hab] with x hx
    exact ⟨add_le_add_left hx.1 _, add_le_add_left hx.2 _⟩
  · rw [← h.mass, Measure.real, Measure.map_apply hm MeasurableSet.univ]; rfl
  · rw [integral_map hm.aemeasurable continuous_ray.aestronglyMeasurable]
    simp only [ray_add, integral_mul_const, h.charge]
  · rw [← h.test, sineTransform, sineTransform,
      integral_map hm.aemeasurable (show Continuous (fun x => sineHat (x-p)) by
        fun_prop).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x => congrArg sineHat (by ring))

variable {ι : Type*} {l : Filter ι} {ms : ι → FiniteMeasure ℝ} {m' : ι → ℝ} {z' : ι → ℂ}
  {r' : ι → ℝ → ℝ}

/-- Convergence of the numerical data constructs a phase law for the limit. -/
lemma limit [l.NeBot]
    (h : ∀ᶠ i in l, PhaseLaw (ms i) (m' i) (z' i) (r' i))
    (hb : ∀ᶠ i in l, ∀ᵐ x ∂(ms i).toMeasure, x ∈ Set.Icc a b)
    (hm : Tendsto m' l (𝓝 m)) (hz : Tendsto z' l (𝓝 z))
    (hr : ∀ p, Tendsto (fun i => r' i p) l (𝓝 (r p))) :
    PhaseLaw (limUnder l ms).toMeasure m z r ∧ Tendsto ms l (𝓝 (limUnder l ms)) ∧
    ∀ᵐ x ∂(limUnder l ms).toMeasure, x ∈ Set.Icc a b := by
  obtain ⟨π, hπ, ht, he⟩ := exists_tendsto_of_sineTransform isCompact_Icc hb (r := r)
    (fun p => (hr p).congr' (h.mono fun _ hi => (hi.test p).symm))
  rw [ht.limUnder_eq]
  refine ⟨⟨⟨_, _, hπ⟩, ?_, ?_, he⟩, ht, hπ⟩
  · exact tendsto_nhds_unique_of_eventuallyEq
      (((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto π).comp ht)
      hm (h.mono fun _ hi => hi.mass)
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht
        (.ofNormedAddCommGroup ray continuous_ray 1 fun x => (norm_ray x).le))
      hz (h.mono fun _ hi => hi.charge)

lemma tendsto {n : FiniteMeasure ℝ} (hn : PhaseLaw n m z r)
    (h : ∀ᶠ i in l, PhaseLaw (ms i) (m' i) (z' i) (r' i))
    (hb : ∀ᶠ i in l, ∀ᵐ x ∂(ms i).toMeasure, x ∈ Set.Icc a b)
    (hr : ∀ p, Tendsto (fun i => r' i p) l (𝓝 (r p))) :
    Tendsto ms l (𝓝 n) := by
  obtain ⟨_, _, hn'⟩ := hn.bounded
  refine tendsto_of_sineTransform (isCompact_Icc.union isCompact_Icc)
    (hb.mono fun _ hi => hi.mono fun _ hx => Or.inl hx)
    (hn'.mono fun _ hx => Or.inr hx) ?_
  intro p
  rw [hn.test]
  exact (hr p).congr' (h.mono fun _ hi => (hi.test p).symm)

end OAI.NumberTheory.Langlands.PhaseLaw
