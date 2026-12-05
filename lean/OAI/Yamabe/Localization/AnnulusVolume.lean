module

public import OAI.Yamabe.Localization.AnnulusJacobian
import OAI.Yamabe.Localization.HolonomyTransfer
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.TorusFlat
import OAI.Yamabe.Manifolds.FiniteProducts
import Mathlib.Analysis.Calculus.TangentCone.Pi

namespace OAI

/-!
# Volume comparison in a corridor; conclusion

The map from the product cylinder is injective and the coframe pulls back the metric
volume density. Thus weighting an energy by `jac` on the cylinder costs no more
than the total energy. Implemented by factoring through an angular fundamental box.

Discharges the geometric input of `Engine`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Localization.Holonomy.Transfer
open Filter Set MeasureTheory
open Manifolds
open scoped Yamabe.NormedInstances

private abbrev AnnulusModel := ℝ × (Fin 3 → ℝ)
private abbrev basis := TorusAnnulus.basis.toContinuousLinearMap

private lemma unitFrame : Density.UnitFrame volume basis :=
  ⟨TorusAnnulus.basis.bijective, Density.splitCons_preserving _⟩

venue X E4
variable {o : Orientation X} {b : HybridGeometry X} {R : ℝ} {c : TorusAnnulus X}

private lemma continuous_det : Continuous TorusAnnulus.det :=
  ContinuousLinearMap.continuous_det.comp
    (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private lemma continuous_jac (hc : c.Valid o b R) : ContinuousOn c.jacobian c.domain := by
  have ht : SmoothOn ⊤ c.coframe c.domain := by
    intro x hx
    have hv := (hc.solder x hx).1
    rw [tangentBundle_flat] at hv
    exact hv
  exact (continuous_det.comp_continuousOn ht.continuousOn).abs

open scoped RealInnerProductSpace in
private lemma den_unit :
    (Gram.std E4).density E4.equiv.symm.toContinuousLinearMap = 1 := by
  apply Gram.density_of_orthonormal
  have h (i) : Density.col E4.equiv.symm.toContinuousLinearMap i = E4.basis i := by
    ext j
    change (Pi.single i 1 : Fin 4 → ℝ) j = _
    simp [Pi.single_apply]
  intro i j
  rw [h, h]
  change ⟪E4.basis i, E4.basis j⟫ = _
  simp [eq_comm]

private lemma den_pull (L : AnnulusModel →L[ℝ] E4) :
    ((Gram.std E4).pull L).density basis = |TorusAnnulus.det L| := by
  have he : L ∘L basis = E4.equiv.symm.toContinuousLinearMap ∘L
      (E4.equiv.toContinuousLinearMap ∘L L ∘L basis) :=
    ContinuousLinearMap.ext fun _ => (E4.equiv.symm_apply_apply _).symm
  rw [Gram.density_pull, he, Gram.density_comp, den_unit, mul_one]
  rfl

private def polar : AnnulusModel → ℝ × Tor3 := fun p => (p.1, torusQuotient p.2)

private lemma smooth_polar : Smooth ⊤ polar :=
  smooth_fst.prodMk (smooth_torusQuotient.comp smooth_snd)

private lemma diff_polar (x) : Manifolds.diff polar x = ContinuousLinearMap.id ℝ AnnulusModel := by
  change Manifolds.diff (fun p => (p.1, (torusQuotient ∘ Prod.snd) p)) x = _
  rw [diff_prodMk smoothAt_fst (smooth_torusQuotient.comp smooth_snd _), diff_prod1,
    diff_comp (smooth_torusQuotient _) smoothAt_snd, diff_prod2, diff_torusQuotient]
  rfl

private def box (c : TorusAnnulus X) : Set AnnulusModel :=
    Icc c.innerRadius c.outerRadius ×ˢ periodBox 0

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private lemma ud_box (hc : c.Valid o b R) : UniqueDiffOnLeaves (box c) := by
  apply (uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_Icc (by linarith [hc.innerRadius_pos, hc.innerRadius_le]))).prod
  rw [uniqueDiffOnLeaves_selfModel, periodBox_eq]
  exact UniqueDiffOn.pi fun _ _ => uniqueDiffOn_Ioc _ _

section

omit [TopologicalSpace X] [Space X] [Model X E4] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]

private lemma mapsTo : MapsTo polar (box c) c.domain :=
  fun _ hx => ⟨hx.1, mem_univ _⟩

private lemma injOn : InjOn polar (box c) := fun _ hx _ hy h =>
  Prod.ext (congrArg (fun p : ℝ × Tor3 => p.1) h) (injOn_torusQuotient 0 hx.2 hy.2 (congrArg Prod.snd h))

private lemma preserving (c : TorusAnnulus X) :
    MeasurePreserving polar (volume.restrict (box c)) (volume.restrict c.domain) := by
  rw [box, TorusAnnulus.domain, Measure.volume_eq_prod, Measure.volume_eq_prod,
    ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
  exact (MeasurePreserving.id _).prod (measurePreserving_torusQuotient 0)

private lemma integral_polar {f : ℝ × Tor3 → ℝ} (hf : ContinuousOn f c.domain) :
    (∫ x in c.domain, f x) = ∫ x in box c, f (polar x) := by
  have h := preserving c
  rw [← h.map_eq]
  exact integral_map h.measurable.aemeasurable (by
    rw [h.map_eq]
    exact hf.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ))

end

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private lemma weight (hc : c.Valid o b R) {x} (hx : x ∈ box c) :
    (b.g (c.parametrization (polar x))).density (diffWithin (c.parametrization ∘ polar) (box c) x ∘L basis)
      = c.jacobian (polar x) := by
  have hs := smooth_polar.of_le (show 1 ≤ (⊤ : ℕ∞) from le_top) x
  have hu := ud_box hc
  rw [diffWithin_comp hx hu (hc.so.of_le le_top _ (mapsTo hx)) hs.smoothWithin mapsTo,
    diffWithin_eq_diff hx hu hs, diff_polar, ContinuousLinearMap.comp_id, ← Gram.density_pull]
  change (Riemannian.pullWithin c.parametrization c.domain b.g (polar x)).density basis = _
  rw [hc.metric (mapsTo hx)]
  exact den_pull _

private lemma volume_le
    (hc : c.Valid o b R) (hb : b.g.SmoothMetric ⊤)
    (D : X → ℝ) (cd : Continuous D) (nd : ∀ x, 0 ≤ D x) (hd : Integrable D b.g.volumeMeasure) :
    (∫ x in c.domain, c.jacobian x * D (c.parametrization x)) ≤ ∫ x, D x ∂b.g.volumeMeasure := by
  have ro {s} : b.g.SmoothMetricOn ⊤ s := fun x _ =>
    ⟨SmoothWithin.mono (hb x).1 (subset_univ _), (hb x).2.filter_mono
      (nhdsWithin_mono _ (insert_subset_insert (subset_univ _)))⟩
  have h := Riemannian.cov_unitFrame Rn.finrank (ud_box hc)
    (measurableSet_Icc.prod (measurableSet_periodBox 0))
    ((hc.so.comp smooth_polar.smoothOn mapsTo).of_le le_top) (hc.inj.comp injOn mapsTo) unitFrame ro
  have h' := h.congr_weight (w' := fun x => c.jacobian (polar x)) fun _ hx => weight hc hx
  rw [integral_polar (f := fun x => c.jacobian x * D (c.parametrization x))
    ((continuous_jac hc).mul (cd.comp_continuousOn hc.so.continuousOn))]
  apply le_trans (h'.integral_image D).symm.le
  exact setIntegral_le_integral hd (Eventually.of_forall nd)

public theorem annulus_small (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R in atTop, SmallOnAnnulus L η R := by
  apply small_of_volume _ L hη
  intro X _ _ _ _ _ _ _ _ _ _ o b R c hc hb
  exact ⟨continuous_jac hc, volume_le hc hb⟩

end Yamabe.Localization.Holonomy.Transfer

end
end OAI

namespace OAI

namespace Yamabe.Localization.Holonomy
open Filter

/-- Short holonomies transfer to the end of the corridor. -/
public theorem TorusAnnulus.small (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R in atTop, SmallOnAnnulus L η R :=
  Transfer.annulus_small L hη

end Yamabe.Localization.Holonomy

end OAI
