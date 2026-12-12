module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceDensity

/-!
# Changing near the rim
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology
universe v

variable [CuspComparison.{v}]

private lemma shine_same {X : Type v} [MetricSpace X] {B : Form X} (hB : B.Local) (b g)
    {f k : ℂ → X} (hf : Thick f) {s : Set ℂ} (hs : IsOpen s) (e : EqOn k f s) :
    ∀ᵐ z ∂volume.restrict patch, z ∈ s → shine B b g k z = shine B b g f z := by
  rw [vol_patch, ← ae_restrict_iff' hs.measurableSet,
    Measure.restrict_restrict hs.measurableSet]
  have o := hs.inter (isOpen_interior (s := patch))
  filter_upwards [beta_germ hB o (hf.loc.mono inter_subset_right) (e.mono inter_subset_left),
    ae_restrict_mem o.measurableSet] with z hz hm
  rw [shine, shine, hz, dirichlet, dirichlet,
    CuspComparison.germ (e.eventuallyEq_of_mem (hs.mem_nhds hm.1))]

lemma can_change (b) {g} (hg : Good g) (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Set ℂ, frontier patch ⊆ u ∧ IsOpen u ∧
      ∀ {X : Type v} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
        {B : Form X} (_ : B.Local) {f k : ℂ → X} (_ : Thick f) (_ : LipschitzOnWith L k patch)
        (_ : ∀ z, z ∉ u → k =ᶠ[𝓝 z] f),
        B.faceJ b g k ≤ B.faceJ b g f + ε := by
  obtain ⟨c,hc⟩ := CuspComparison.bound.{v} hg L
  let C := max (2 * c) 1
  have pos : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨u,sub,hu,vol⟩ := Set.exists_isOpen_lt_of_lt (μ := volume) (frontier patch)
    (ENNReal.ofReal (ε/C)) (by rw [null_frontier_patch]; positivity)
  refine ⟨u,sub,hu,?_⟩
  intro X _ _ _ _ B hB f k hf hk e
  have tk : Thick k := ⟨_,hk⟩
  rw [← shine_face hB b hg tk, ← shine_face hB b hg hf, ← sub_le_iff_le_add',
    ← integral_sub (shine_integrable hB b hg tk) (shine_integrable hB b hg hf)]
  apply le_trans (b := ∫ z in patch, u.indicator (fun _ => C) z)
  · refine integral_mono_ae ((shine_integrable hB b hg tk).sub (shine_integrable hB b hg hf))
      ((integrableOn_const (hs := isCompact_patch.measure_lt_top.ne)).indicator hu.measurableSet) ?_
    have e' : EqOn k f (interior {z | k z = f z}) := fun z hz =>
      show z ∈ {z | k z = f z} from interior_subset hz
    filter_upwards [shine_same hB b g hf isOpen_interior e', hc hk, shine_range hB b hg hf,
      shine_range hB b hg tk] with z hz hcl hfl hkl
    by_cases h : z ∈ u
    · rw [indicator_of_mem h]
      exact (sub_le_self _ hfl.1).trans (hkl.2.trans
        ((mul_le_mul_of_nonneg_left hcl (by norm_num)).trans (le_max_left _ _)))
    · rw [indicator_of_notMem h,hz (mem_interior_iff_mem_nhds.mpr (e _ h)),sub_self]
  · rw [integral_indicator hu.measurableSet, Measure.restrict_restrict hu.measurableSet,
      setIntegral_const, smul_eq_mul, ← le_div_iff₀ pos]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono inter_subset_left).trans vol.le)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
