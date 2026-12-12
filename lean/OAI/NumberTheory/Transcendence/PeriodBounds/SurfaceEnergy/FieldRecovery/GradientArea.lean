module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.GradientDensity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SymmetricComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Area
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PullbackTensor

/-!
# Squared gradient and area

Using SurfaceMetric dye calculus, FieldRecovery.Refrain, and RN calculus.
-/
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]

public lemma dye_ac {D : Dye S} {μ : Measure S} (h : D.LocalMeasureDensity id μ) (g : ConformalMetric S) :
    μ ≪ g.area := by
  have l : IsLocalHomeomorph (id : S → S) := (Homeomorph.refl S).isLocalHomeomorph
  refine (Measure.absolutelyContinuous_of_le ?_).trans
    (withDensity_absolutelyContinuous g.area (fun _ => ⊤))
  refine h.mono (g.tints_area.withDensity l g.dye_meas aemeasurable_const)
    l Function.surjective_id fun c => ?_
  filter_upwards [ae_restrict_mem c.open_source.measurableSet] with z hz
  change _ ≤ ENNReal.ofReal (g.stretch c z ^ 2) * ⊤
  rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos (g.pos c hz) _)).ne']
  exact le_top

lemma dye_rn {D : Dye S} {μ : Measure S} [SigmaFinite μ]
    (hm : D.Meas) (h : D.LocalMeasureDensity id μ) (g : ConformalMetric S) (c : Tile S) :
    D c =ᵐ[volume.restrict c.source] fun z => g.dye c z * μ.rnDeriv g.area (c z) := by
  have l : IsLocalHomeomorph (id : S → S) := (Homeomorph.refl S).isLocalHomeomorph
  have mr := μ.measurable_rnDeriv g.area
  have h' := g.tints_area.withDensity l g.dye_meas mr.aemeasurable
  rw [μ.withDensity_rnDeriv_eq g.area (dye_ac h g)] at h'
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    (hm c) ((g.dye_meas c).mul (mr.comp_aemeasurable
      (c.continuousOn.aemeasurable c.open_source.measurableSet))) ?_
  intro s hs _
  rw [Measure.restrict_restrict hs]
  have m := hs.inter c.open_source.measurableSet
  have i := c.injOn.mono (inter_subset_right (s := s))
  exact (h c m inter_subset_right i).symm.trans (h' c m inter_subset_right i)

public theorem Wheel.of_prerequisites [MeshCosts.Wash.{0}] : Wheel where
  smooth := by
    intro T _ _ _ _ _ _ g θ ht
    have := (power_spec ht).2
    refine ⟨fun x => ((power θ).rnDeriv g.area x).toReal * 2,
      ((power θ).measurable_rnDeriv _).ennreal_toReal.mul_const _, ?_, ?_⟩
    · intro c
      filter_upwards [dye_rn (power_meas ht) (power_tints ht) g c,
        MetricVelocity.ae_differentiableAt (by rw [c.open_source.interior_eq]) (ht c),
        ae_restrict_mem c.open_source.measurableSet] with z he hd hz
      refine ⟨hd,?_⟩
      have h := congrArg ENNReal.toReal he
      unfold powerDye ConformalMetric.dye at h
      rw [dirichlet_real_one hd, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (sq_nonneg _)] at h
      rw [div_pow, eq_div_iff (pow_pos (g.pos c hz) _).ne']
      linarith only [h]
    · intro r hr
      rw [show (fun x => r x ^ 2 * (((power θ).rnDeriv g.area x).toReal * 2)) =
            fun x => ((power θ).rnDeriv g.area x).toReal * (r x ^ 2 * 2)
          from funext fun _ => mul_left_comm ..]
      have ac := dye_ac (power_tints ht) g
      exact ⟨(integrable_toReal_rnDeriv_mul_iff ac).mpr (weighted_power hr ht 2),
        (integral_toReal_rnDeriv_mul ac).symm⟩

  coordinates := by
    intro D v hv G h hg hp
    have m : AEMeasurable (fun z => (G z).det) (volume.restrict D) :=
      (ContinuousLinearMap.continuous_det.comp_continuousOn hg).aemeasurable h
    have q : ∀ᵐ z ∂volume.restrict D, ENNReal.ofReal (G z).det < ⊤ :=
      Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    have e : v =ᵐ[volume.restrict D]
        fun z => (ENNReal.ofReal (G z).det).toReal • (v z / (G z).det) := by
      filter_upwards [ae_restrict_mem h] with z hz
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hp z hz).le, mul_div_cancel₀ _ (hp z hz).ne']
    refine ⟨(integrable_withDensity_iff_integrable_smul₀' m.ennreal_ofReal q).mpr
      (hv.integrable.congr e), (integral_congr_ae e).trans
      (integral_withDensity_eq_integral_toReal_smul₀ m.ennreal_ofReal q _).symm⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
