module

public import OAI.MeasureTheory.Langlands.MapOrZero

public import OAI.NumberTheory.Langlands.TimeGroup.Beta
public import Mathlib.MeasureTheory.Group.Action

/-!
# Haar decomposition for TimeGroup

We use a simple measurable time tile `tile D` with fiber integral always 1.
This gives a direct definition of orbital probability measures and Fubini.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TimeGroup

open MeasureTheory.Langlands

open _root_.MeasureTheory Set _root_.Topology
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G]
  (D : ClosedSubgroup (TimeGroup G))

/-- Unit-mean time tile (normalized indicator of a period window). -/
def tile (z : TimeGroup G) : ℝ≥0∞ :=
  (Ico 0 (span D)).indicator (fun _ => (ENNReal.ofReal (span D))⁻¹) z.1.toAdd

variable [MeasurableSpace G]

@[fun_prop] lemma measurable_tile : Measurable (tile D) :=
  (measurable_const.indicator measurableSet_Ico).comp (preserving_toAdd.measurable.comp measurable_fst)

variable [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

lemma lintegral_tile : ∫⁻ z, tile D z ∂(kappa G) = 1 := by
  rw [kappa, lintegral_prod _ (measurable_tile D).aemeasurable]
  unfold tile
  simp only [lintegral_const, measure_univ, mul_one]
  change ∫⁻ x : ℝ, (Ico 0 (span D)).indicator _ x ∂volume = _
  rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico, sub_zero,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (TimeGroup.span_pos D)).ne' ENNReal.ofReal_ne_top]

/-- A probability distribution on the group. -/
def tiled : Measure (TimeGroup G) :=
  (kappa G).withDensity (tile D)

instance : IsProbabilityMeasure (tiled D) :=
  ⟨by simp [tiled, withDensity_apply, lintegral_tile]⟩

variable {D} {p : ℝ} [SecondCountableTopology G]

private lemma tile_mass (hp : HasPeriod D p) (x : ℝ) :
    beta D {d | x + tau D d ∈ Ico 0 (span D)} = ENNReal.ofReal (span D) := by
  obtain rfl|hp' := hp.nonneg.eq_or_lt
  · have he : {d | x + tau D d ∈ Ico 0 (span D)} =
          tau D ⁻¹' Ico (-x) (span D - x) := by
      ext d; simp only [mem_ofPred,mem_preimage,mem_Ico]
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    rw [he, ← Measure.map_apply (continuous_tau D).measurable measurableSet_Ico,
        hp.beta_time_zero, Real.volume_Ico]
    ring_nf
  · rw [hp.span_pos hp']
    obtain ⟨n,hn,hu⟩ := existsUnique_add_zsmul_mem_Ico hp' x 0
    simp only [zero_add,zsmul_eq_mul] at hn hu
    have he : {d | x + tau D d ∈ Ico 0 p} = tau D ⁻¹' {n*p} := by
      ext d; simp only [mem_ofPred,mem_preimage,mem_singleton_iff]
      constructor
      · have := hp.mem_grid d
        rw [grid_pos hp'] at this
        obtain ⟨m, hm⟩ := this
        rw [← hm]
        intro h
        rw [hu m h]
      · intro h; rw [h]; exact hn
    rw [he]
    exact hp.beta_time_singleton hp' (by rw [grid_pos hp']; exact mem_range_self n)

lemma HasPeriod.fiber_tile (hp : HasPeriod D p) (x : TimeGroup G) :
    ∫⁻ d : D, tile D (x * d) ∂beta D = 1 := by
  have hm : MeasurableSet {d | x.1.toAdd + tau D d ∈ Ico 0 (span D)} :=
    measurableSet_Ico.preimage (measurable_const.add (continuous_tau D).measurable)
  change ∫⁻ d, ({d | x.1.toAdd + tau D d ∈ Ico 0 (span D)}).indicator
          (fun _ => (ENNReal.ofReal (span D))⁻¹) d ∂beta D = _
  rw [lintegral_indicator hm, setLIntegral_const, tile_mass hp,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (TimeGroup.span_pos D)).ne' ENNReal.ofReal_ne_top]

lemma HasPeriod.tiled_average (hp : HasPeriod D p) {f : TimeGroup G → ℝ≥0∞}
    (hf : Measurable f) (a : TimeGroup G) :
    ∫⁻ y, ∫⁻ d : D, f (y * a * d) ∂beta D ∂tiled D = ∫⁻ y, f y ∂kappa G := by
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))]
  have he (d : D) : ∫⁻ y, f (y * a * d) ∂tiled D =
      ∫⁻ y, f y * tile D (a⁻¹ * y * (d⁻¹ : D)) ∂kappa G := by
    rw [tiled, lintegral_withDensity_eq_lintegral_mul _ (measurable_tile D) (by fun_prop),
        ← lintegral_mul_right_eq_self _ ((d : TimeGroup G)⁻¹ * a⁻¹)]
    apply lintegral_congr; intro y
    rw [Pi.mul_apply, mul_comm, mul_assoc y, mul_assoc y]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
    have : tile D (y * ((d : TimeGroup G)⁻¹ * a⁻¹)) = tile D (a⁻¹ * (y * (d⁻¹ : D))) := by
      simp [tile, add_comm, add_left_comm]
    rw [this]
  simp_rw [he]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))]
  apply lintegral_congr; intro y
  rw [lintegral_const_mul _ (by fun_prop),
      lintegral_inv_eq_self (fun d : D => tile D (a⁻¹ * y * d)), hp.fiber_tile, mul_one]

variable {X : Type*} [MeasurableSpace X] [MulAction (TimeGroup G) X]
  [MeasurableSMul₂ (TimeGroup G) X]

/-- Canonical orbital probability law through x (if D fixes x and has a period). -/
def orbitProb (D : ClosedSubgroup (TimeGroup G)) (x : X) : Measure X :=
  mapOrZero (· • x) (tiled D)

omit [SecondCountableTopology G] in
theorem orbitProb_eq_map (D : ClosedSubgroup (TimeGroup G)) (x : X) :
    orbitProb D x = (tiled D).map (· • x) :=
  mapOrZero_eq_map (by fun_prop)

omit [SecondCountableTopology G] in
instance (x : X) : IsProbabilityMeasure (orbitProb D x) := by
  rw [orbitProb_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

lemma HasPeriod.orbit_integral (hp : HasPeriod D p) (x : X)
    {M : X → ℝ≥0∞} (hM : Measurable M)
    {f : TimeGroup G → ℝ≥0∞} (hf : Measurable f)
    (he : ∀ z : TimeGroup G, M (z • x) = ∫⁻ d : D, f (z * d) ∂beta D) :
    ∫⁻ y, M y ∂orbitProb D x = ∫⁻ z, f z ∂kappa G := by
  rw [orbitProb_eq_map, lintegral_map hM (by fun_prop)]
  simp_rw [he]
  simpa only [mul_one] using hp.tiled_average hf 1

omit [MeasurableSpace X] [MeasurableSMul₂ (TimeGroup G) X] in
lemma HasPeriod.fiber_tilt (hp : HasPeriod D p) {x : X}
    (hx : ∀ d : D, (d : TimeGroup G) • x = x)
    (M : X → ℝ≥0∞) (z : TimeGroup G) :
    M (z • x) = ∫⁻ d : D, tile D (z*d) * M ((z*d) • x) ∂beta D := by
  simp_rw [mul_smul, hx]
  rw [lintegral_mul_const _ (by fun_prop), hp.fiber_tile, one_mul]

lemma HasPeriod.orbit_invariant (hp : HasPeriod D p) {x : X}
    (hx : ∀ d : D, (d : TimeGroup G) • x = x) :
    SMulInvariantMeasure (TimeGroup G) X (orbitProb D x) := by
  apply ((smulInvariantMeasure_tfae (TimeGroup G) (orbitProb D x)).out 1 6).mpr
  intro g
  rw [Measure.ext_iff_lintegral]
  intro M hM
  rw [lintegral_map hM (by fun_prop)]
  let f (z : TimeGroup G) := tile D z * M (z • x)
  have hf : Measurable f := by unfold f; fun_prop
  rw [hp.orbit_integral x hM hf (hp.fiber_tilt hx M),
      ← lintegral_mul_left_eq_self f g]
  apply hp.orbit_integral x (by fun_prop) (hf.comp (measurable_const_mul g))
  intro z
  simp only [← mul_smul, ← mul_assoc, Function.comp_apply]
  exact hp.fiber_tilt hx M _

lemma HasPeriod.orbit_disintegration (hp : HasPeriod D p) (x : X)
    {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure (TimeGroup G) X μ]
    (hae : ∀ᵐ y ∂μ, ∃ z : TimeGroup G, z • x = y)
    {M : X → ℝ≥0∞} (hM : Measurable M)
    {f : TimeGroup G → ℝ≥0∞} (hf : Measurable f)
    (he : ∀ z : TimeGroup G, M (z • x) = ∫⁻ d : D, f (z * d) ∂beta D) :
    ∫⁻ y, M y ∂μ = ∫⁻ z, f z ∂kappa G := by
  have aver (z : TimeGroup G) : ∫⁻ y, M (z • y) ∂μ = ∫⁻ y, M y ∂μ :=
    (measurePreserving_smul z μ).lintegral_comp hM
  calc
    _ = ∫⁻ z, ∫⁻ y, M (z • y) ∂μ ∂tiled D := by simp [aver]
    _ = ∫⁻ _ : X, ∫⁻ z, f z ∂kappa G ∂μ := by
      rw [lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))]
      apply lintegral_congr_ae
      filter_upwards [hae]
      rintro _ ⟨z,rfl⟩
      simp_rw [← mul_smul, he]
      exact hp.tiled_average hf z
    _ = _ := by simp

lemma HasPeriod.eq_orbitProb (hp : HasPeriod D p) {x : X}
    (hx : ∀ d : D, (d : TimeGroup G) • x = x)
    {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure (TimeGroup G) X μ]
    (hae : ∀ᵐ y ∂μ, ∃ z : TimeGroup G, z • x = y) :
    μ = orbitProb D x := by
  rw [Measure.ext_iff_lintegral]; intro M hM
  have hf : Measurable (fun z => tile D z * M (z • x)) := by fun_prop
  rw [hp.orbit_integral x hM hf (hp.fiber_tilt hx M),
      hp.orbit_disintegration x hae hM hf (hp.fiber_tilt hx M)]

end OAI.NumberTheory.Langlands.TimeGroup
