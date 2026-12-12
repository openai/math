module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.DirichletInequalities
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ChartMinimality
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ChartContraction

/-!
# Symmetric comparison

For *Arithmetic estimates* §C.9.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

theorem ScalarPrimitive.of_prerequisites [Tune] [Fresh] [MeshCosts.Tablet.{0}] [MeshCosts.Wash.{0}] :
    ScalarPrimitive :=
  porcelain (fun hu hf => (Tune.diff hu hf).mono fun _ h => Tune.area h)

section Charts

variable [Tune] [MeshCosts.CuspComparison.{0}]

omit [Tune] in
theorem flat_charge {U K : Set ℂ} (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    {f : ℂ → ℝ} (hf : LocallyLipschitzOn U f) :
    IntegrableOn (dirichlet 1 f) K :=
  (MeshCosts.CuspComparison.flat hu hf).integrableOn_compact_subset hs hk

universe u

variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    [ChartMinimality.{u}] [ScalarPrimitive] [Echo.{u}] [MeshCosts.CuspComparison.{u}]
    [MeshCosts.Wash.{u}] [MeshCosts.Wash.{0}]
    {U K : Set ℂ}

theorem duetto (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U) :
    ChartPairBounds X U K where
  pair := pair_chart hu hk hs
  cut hB hC f g hf hg θ hl t h hz := by
    have ht := tilt_local hl h
    refine (pair_chart hu hk hs hB hC hf hg ht hz).trans ?_
    have hd := gap_local hf hg
    exact twist_energy hu hk (Measure.restrict_mono hs le_rfl) hd hl
      (fun z hz => by rw [signed, h z hz])
      (hd.continuousOn.mono hs) (flat_charge hu hk hs hd) (flat_charge hu hk hs hl)
      (flat_charge hu hk hs (signed_local hf hg ht))
  minimal := minimal_chart hu hk hs

theorem ChartContraction.of_prerequisites : ChartContraction.{u} where
  contract hu hk hs _ _ hB hC _ _ hf hg _ ht hz hc := by
    refine (pair_chart hu hk hs hB hC hf hg ht hz).trans (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ?_) (by norm_num))
    have hd := gap_local hf hg
    have hr := signed_local hf hg ht
    exact integral_mono_ae (flat_charge hu hk hs hr) (flat_charge hu hk hs hd)
      (ae_restrict_of_ae_restrict_of_subset hs (Tune.contract hu hr hd hc))

end Charts

universe u

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    [MeshCosts.Wash.{0}]

theorem power_spec {f : S → ℝ} (hf : Lip f) :
    HasPaste (dirichlet 1) id f (power f) ∧ IsLocallyFiniteMeasure (power f) := by
  have h := (MeshCosts.Wash.bills blank_local).hasPasteId hf
  rwa [blank_bill, blank_cost] at h

def powerDye {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    (f : S → ℝ) : Dye S :=
  fun c z => ENNReal.ofReal (dirichlet 1 (f ∘ c) z)

lemma power_tints {f : S → ℝ} (hf : Lip f) :
    (powerDye f).LocalMeasureDensity id (power f) :=
  fun c s hm hs hi => (power_spec hf).1 c s hs hm hi

omit [MeasurableSpace S] [BorelSpace S] [IsSurface S] in
lemma power_meas {f : S → ℝ} (hf : Lip f) : (powerDye f).Meas := by
  intro c
  have h := (MeshCosts.Wash.bills blank_local).measurable c.open_source (hf c)
  rw [blank_cost] at h
  exact h.ennreal_ofReal

omit [MeshCosts.Wash.{0}] [BorelSpace S] [IsSurface S] in
private lemma tints_add {D E : Dye S} {μ ν : Measure S}
    (h : D.LocalMeasureDensity id μ) (k : E.LocalMeasureDensity id ν) (hd : D.Meas) :
    Dye.LocalMeasureDensity (fun c z => D c z + E c z) id (μ + ν) := by
  intro c s hm hs hi
  rw [Measure.add_apply, h c hm hs hi, k c hm hs hi]
  exact (lintegral_add_left' ((hd c).mono_measure (Measure.restrict_mono hs le_rfl)) _).symm

variable [Tune] {d r θ : S → ℝ}

lemma contract_power (hd : Lip d) (hr : Lip r)
    (hc : ∀ x y, dist (r x) (r y) ≤ dist (d x) (d y)) :
    power r ≤ power d := by
  refine (power_tints hr).mono (power_tints hd)
    (Homeomorph.refl S).isLocalHomeomorph Function.surjective_id fun c => ?_
  filter_upwards [Tune.contract c.open_source (hr c) (hd c)
    (fun _ _ _ _ => hc _ _)] with z h
  exact ENNReal.ofReal_le_ofReal h

lemma twist_power (hd : Lip d) (ht : Lip θ) (hr : Lip r)
    (he : ∀ x, r x = (1 - 2 * Real.sin (θ x) ^ 2) * d x) :
    power r ≤ power d + (power θ).withDensity (fun x => ENNReal.ofReal (d x ^ 2 * 4)) := by
  have l : IsLocalHomeomorph (id : S → S) := (Homeomorph.refl S).isLocalHomeomorph
  refine (power_tints hr).mono (tints_add (power_tints hd)
    ((power_tints ht).withDensity l (power_meas ht)
      (((hd.continuous.pow 2).mul continuous_const).measurable.ennreal_ofReal.aemeasurable))
    (power_meas hd)) l Function.surjective_id ?_
  intro c
  filter_upwards [twist_ae c.open_source (hd c) (ht c) (r := r ∘ c) (fun _ _ => he _) 1]
    with z h
  refine (ENNReal.ofReal_le_ofReal h).trans ((ENNReal.ofReal_add_le ..).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), mul_comm]
  rfl

variable [CompactSpace S]

omit [Tune] in
theorem weighted_power (hd : Lip d) (ht : Lip θ) (a : ℝ) :
    Integrable (fun x => d x ^ 2 * a) (power θ) := by
  have := (power_spec ht).2
  exact ((hd.continuous.pow 2).mul continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma twist_total (hd : Lip d) (ht : Lip θ) (hr : Lip r)
    (he : ∀ x, r x = (1 - 2 * Real.sin (θ x) ^ 2) * d x) :
    ((power r).real univ - (power d).real univ) / 2 ≤ ∫ x, d x ^ 2 * 2 ∂power θ := by
  have := (power_spec hd).2
  have h := twist_power hd ht hr he univ
  rw [Measure.add_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (weighted_power hd ht 4)
      (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (by norm_num))] at h
  have q := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => by positivity)), integral_mul_const] at q
  rw [Measure.real, Measure.real, integral_mul_const]
  linarith only [q]

variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    [ChartMinimality.{u}] [ScalarPrimitive]

omit [Tune] [MeshCosts.Wash.{0}] in
theorem pair_power {f g : S → X} (hf : Lip f) (hg : Lip g) {t : S → I} (ht : Lip t) :
    due (meet f g t) + due (meet g f t) - due f - due g ≤
      ((power (signed f g t)).real univ - (power (gap f g)).real univ) / 2 := by
  rw [← due_real (signed_lip hf hg ht), ← due_real (gap_lip hf hg)]
  exact le_trans (le_of_eq (by abel)) (ChartMinimality.pair hf hg ht)

theorem duo [MeshCosts.Wash.{u}] [MeshCosts.Tablet.{u}] : Duo S X where
  finite hf := (priced.{u} hf).finite
  pair := pair_power
  cut hf hg θ hl t h :=
    let ht := tilt_lip hl h
    (pair_power hf hg ht).trans
      (twist_total (gap_lip hf hg) hl (signed_lip hf hg ht) fun x => by rw [signed, h x])
  minimal hf hg h := by
    rw [← due_real (gap_lip hf hg)]
    exact ChartMinimality.minimal hf hg h
  contract hf hg _ ht hc := by
    have hd := gap_lip hf hg
    have := (power_spec hd).2
    have h := pair_power hf hg ht
    rw [Measure.real, Measure.real] at h
    have k := ENNReal.toReal_mono (measure_ne_top _ _)
      (contract_power hd (signed_lip hf hg ht) hc univ)
    linarith only [h, k]

theorem PairedData.of_prerequisites [MeshCosts.Wash.{u}] [MeshCosts.Tablet.{u}]
    [MeshCosts.CuspComparison.{u}] [MeshCosts.CuspComparison.{0}] [Echo.{u}] : PairedData.{u} where
  closed := duo
  chart := duetto

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
