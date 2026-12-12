module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SurfaceMeasures
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PointwiseEnergy
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.MetricDifferential
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.LogAnnuli
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts
import Mathlib.Analysis.Calculus.LocalExtr.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyGluing

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal UpperHalfPlane Real

universe u

variable {X : Type u} [MetricSpace X] {B : Form X}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  [MeasurableSpace S] [BorelSpace S]

private lemma level {f : ℂ → X} {s : Set ℂ}
    (hs : IsOpen s) (hf : LocallyLipschitzOn s f) (p : X) :
    ∀ᵐ z ∂volume.restrict s, f z = p → dirichlet 1 f z = 0 := by
  let d z := dist (f z) p
  have hd : LocallyLipschitzOn s d := by
    intro z hz
    obtain ⟨K, U, hU, hl⟩ := hf hz
    refine ⟨K, U, hU, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq]
    exact (abs_dist_sub_le _ _ _).trans (hl.dist_le_mul _ hx _ hy)
  have hii : s =ᵐ[volume] interior s := by rw [hs.interior_eq]
  filter_upwards [MetricVelocity.ae_differentiableAt hii hd] with z hz he
  have hdz : d z = 0 := by simp [d, he]
  have hm : IsLocalMin d z := .of_forall fun _ ↦ hdz ▸ dist_nonneg
  have hq : HasQAt d (quad (qField d z)) z := by
    rw [qField_of_hasFDerivAt hz.hasFDerivAt]
    exact (HasMDAt.of_hasFDerivAt hz.hasFDerivAt).hasQAt.congr_q
      fun v ↦ (quad_adjoint_comp_self _ v).symm
  refine le_antisymm ((dirichlet_mono hq ?_).trans ?_) (dirichlet_nonneg _ _ _)
  · exact .of_forall fun y ↦ by rw [hdz, he, Real.dist_0_eq_abs]; exact le_abs_self _
  · rw [dirichlet_real_one hz, hm.fderiv_eq_zero]
    simp

lemma level_null {f : S → X} (hf : Lip f) (b : MeshCosts.Bills B) (p : X) :
    B.bill id f {x | f x = p} = 0 := by
  refine measure_null_of_locally_null _ fun x _ ↦ ?_
  obtain ⟨t, ht, rfl⟩ := Tile.exists_center x
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (t.open_source.mem_nhds ht)
  let P := closedBall 0 r ∩ (f ∘ t) ⁻¹' {p}
  have hP : IsClosed P :=
    ((hf t).continuousOn.mono hs).preimage_isClosed_of_isClosed
      isClosed_closedBall isClosed_singleton
  have hu : P ⊆ t.source := inter_subset_left.trans hs
  refine ⟨t '' P, ?_, ?_⟩
  · have hn : t '' closedBall 0 r ∈ 𝓝 (t 0) := by
      rw [← t.map_nhds_eq ht]
      exact image_mem_map (closedBall_mem_nhds _ hr)
    refine mem_of_superset (inter_mem_nhdsWithin _ hn) ?_
    rintro _ ⟨hp, ⟨z, hz, rfl⟩⟩
    exact ⟨z, ⟨hz, hp⟩, rfl⟩
  · refine ((b.hasPasteId hf).1 t P hu hP.measurableSet (t.injOn.mono hu)).trans ?_
    refine (lintegral_congr_ae (g := fun _ ↦ 0) ?_).trans (by simp)
    filter_upwards [ae_restrict_mem hP.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hu (b.range t.open_source (hf t)),
      ae_restrict_of_ae_restrict_of_subset hu (level t.open_source (hf t) p)]
      with z hz hb he
    exact ENNReal.ofReal_of_nonpos (hb.2.trans (by
      change 2 * dirichlet 1 _ _ ≤ _
      rw [he hz.2, mul_zero]))

/-! Integrate on open log annulus. -/

def ringSet (a b : ℝ) : Set ℂ := {z | ‖z‖ ∈ Ioo (Real.exp a) (Real.exp b)}

variable {a b : ℝ}

lemma ringOpen : IsOpen (ringSet a b) := isOpen_Ioo.preimage continuous_norm

lemma ringNe {z : ℂ} (hz : z ∈ ringSet a b) : z ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos _).trans hz.1)

open WeakCalculus

private lemma ringAe : ringSet a b =ᵐ[volume] band 0 a b := by
  have h : ∀ᵐ z : ℂ ∂volume, z ∉ sphere 0 (Real.exp b) := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using volume.addHaar_sphere (0 : ℂ) (Real.exp b)
  filter_upwards [h] with z hz
  simp [ringSet, band, lt_iff_le_and_ne, show ‖z‖ ≠ Real.exp b from by simpa using hz]

private def kernel (v : ℝ) (z : ℂ) : ℝ := (v / ‖z‖)^2 / 2

private lemma kernel_roll (v : ℝ) : rolled 0 (kernel v) = fun _ ↦ v^2 / 2 := by
  ext p
  rw [rolled, kernel, ← dist_zero_right, roll_dist]
  field_simp

private lemma kernel_mass (v : ℝ) (hab : a ≤ b) :
    (∫⁻ z in ringSet a b, ENNReal.ofReal (kernel v z)) =
      ENNReal.ofReal (v^2 * π * (b - a)) := by
  have hi : IntegrableOn (kernel v) (band 0 a b) := by
    rw [band_integrable, kernel_roll]
    exact integrableOn_const (by
      rw [strip, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne)
  rw [Measure.restrict_congr_set ringAe,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun z ↦
      show 0 ≤ kernel v z from by unfold kernel; positivity),
    band_integral, kernel_roll, setIntegral_const, smul_eq_mul, Measure.real,
    strip, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  congr 1
  ring

private lemma kernel_ae (bL : B.Local) {f : ℂ → X}
    (hf : LocallyLipschitzOn (ringSet a b) f) (v : ℝ)
    (hd : ∀ z ∈ ringSet a b, ∀ w ∈ ringSet a b,
      dist (f z) (f w) = |v| * |Real.log ‖z‖ - Real.log ‖w‖|) :
    B.cost f =ᵐ[volume.restrict (ringSet a b)] kernel v := by
  filter_upwards [ae_restrict_mem ringOpen.measurableSet, bL.le ringOpen hf] with z hz h
  let g (w : ℂ) := v * Real.log (dist w 0)
  have he : ∀ᶠ p in 𝓝 (z, z), dist (f p.1) (f p.2) = dist (g p.1) (g p.2) := by
    filter_upwards [prod_mem_nhds (ringOpen.mem_nhds hz) (ringOpen.mem_nhds hz)] with p hp
    rw [hd _ hp.1 _ hp.2]
    simp only [g, dist_zero_right, Real.dist_eq, ← mul_sub, abs_mul]
  have hn := norm_pos_iff.mpr (ringNe hz)
  have dg := (D_log_dist (ringNe hz)).const_mul v
  have gd : DifferentiableAt ℝ g z := dg.differentiableAt
  rw [mapJac_congr_dist he, mapJac_real gd] at h
  have e := abs_nonpos_iff.mp h
  rw [Form.cost, e, add_zero, dirichlet_congr_dist he]
  change dirichlet 1 g z = _
  rw [dirichlet_real_one gd, kernel, dg.fderiv]
  rw [norm_smul, norm_smul, innerSL_apply_norm, sub_zero, dist_zero_right, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  field_simp

lemma ring_mass (bL : B.Local) (bB : MeshCosts.Bills B) {f : S → X} (hf : Lip f)
    (t : Tile S) (hab : a ≤ b) (hs : ringSet a b ⊆ t.source) (v : ℝ)
    (hd : ∀ z ∈ ringSet a b, ∀ w ∈ ringSet a b,
      dist (f (t z)) (f (t w)) = |v| * |Real.log ‖z‖ - Real.log ‖w‖|) :
    B.bill id f (t '' ringSet a b) = ENNReal.ofReal (v^2 * π * (b - a)) := by
  refine ((bB.hasPasteId hf).1 t _ hs ringOpen.measurableSet
    (t.injOn.mono hs)).trans (Eq.trans ?_ (kernel_mass v hab))
  exact lintegral_congr_ae ((kernel_ae bL ((hf t).mono hs) v hd).mono
    fun _ h ↦ congrArg ENNReal.ofReal h)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyGluing
