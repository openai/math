module

public import OAI.Yamabe.Localization.EnergySpliceDef
import OAI.Yamabe.Localization.SplicedInequalities
import OAI.Yamabe.Manifolds.LaplacianMusical
import OAI.Yamabe.Manifolds.LaplacianProduct
import OAI.Yamabe.Manifolds.LaplacianRegularity
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Space.Local
public import OAI.Yamabe.Localization.BootstrapConstants
import OAI.Yamabe.Localization.DensityRegularity
import OAI.Yamabe.Localization.CutoffProperties
import OAI.Yamabe.Monopole.NormalTubeProjection
import OAI.Yamabe.Monopole.OrbitGauge
import OAI.Yamabe.Monopole.OrbitDistances
import Mathlib.Tactic.Positivity
public import OAI.Yamabe.Localization.DetectionBounds
import OAI.Yamabe.Localization.ChargeBootstrap
import OAI.Yamabe.Localization.EnergyPieces
import OAI.Yamabe.Localization.ChernWeilTerms
import OAI.Yamabe.Localization.MaximumBounds
import OAI.Yamabe.Localization.SignOrbit

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Energy

open Manifolds
open scoped Yamabe.NormedInstances

private theorem grad_rule : Splice.GradientRule := by
  intro X E _ _ _ _ _ _ _ _ _ _ _ _ _ g χ f hg hχ hf Z
  have hY : (tangentBundle X).SmoothSection ⊤ (gradient g f) := Smooth.gradient hg hf
  have hZ : (tangentBundle X).SmoothSection ⊤ Z := hY.smul hχ
  refine ⟨hZ.of_le le_top, (hZ.divergence (n := ⊤) hg).continuous, fun x => ?_⟩
  rw [← divergence_gradient ((hg x).of_le le_top) ((hf x).of_le le_top), add_comm]
  exact divergence_smul ((hχ x).of_le le_top) ((hY x).of_le le_top)

/-- Uniform integrated splice inequalities for a single piece. -/
public theorem exists_splice_bounds {A C : ℝ} (hA : 1 ≤ A) (hC : A ≤ C)
    (M : ℝ) : ∃ ρ > 0, ∃ L ≥ 1, SpliceBounds A C M ρ L :=
  Splice.apply_rule grad_rule hA hC M

end Yamabe.Localization.Energy

end OAI

namespace OAI

/-!
# What the guard detects

A coarse bound from maximum control. A free point for small guard,
via tube projection.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.Localization.Energy.Bootstrap

open Manifolds Monopole Clutching
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Yamabe.NormedInstances

open CalibratedOrbit

private def Free (v : Spinor) : Prop :=
  ∀ g : SpinGaugeGroup, SpinGaugeGroup.rot g = 1 → SpinGaugeGroup.pos g v = v → g = 1

private theorem pos_mul (g h : SpinGaugeGroup) (v : Spinor) :
    SpinGaugeGroup.pos (g * h) v = SpinGaugeGroup.pos g (SpinGaugeGroup.pos h v) := by
  rw [map_mul]
  rfl

private theorem free_of_pos {v : Spinor} (h : SpinGaugeGroup)
    (hf : Free (SpinGaugeGroup.pos h v)) : Free v := by
  intro g hr he
  have hg : h * g * h⁻¹ = 1 := by
    apply hf
    · rw [map_mul, map_mul, map_inv, hr, mul_one, mul_inv_cancel]
    · rw [← pos_mul, inv_mul_cancel_right, pos_mul, he]
  have : h * g = h * 1 := by
    calc
      _ = h * g * h⁻¹ * h := by rw [inv_mul_cancel_right]
      _ = _ := by rw [hg, one_mul, mul_one]
  exact mul_left_cancel this

private theorem exists_radius :
    ∃ r > 0, ∀ v : Spinor, v.distRegularOrbit < r → Free v := by
  obtain ⟨r, hr, ht⟩ := CalibratedOrbit.exists_tube
  refine ⟨r, hr, fun v hv g hr he => ?_⟩
  have h := (ht regularOrbit v hv).1
  rw [SpinGaugeGroup.pos_of_rot_eq_one hr] at he
  have hg : SpinGaugeGroup.vert g = 1 := by
    apply reg_orbit_gauge_injective h.mem
    change Spinor.gauge _ (regularOrbit.nearestPoint v) = Spinor.gauge _ (regularOrbit.nearestPoint v)
    rw [map_one]
    symm
    apply h.nearestPoint_eq
    have dist_fix (w) : dist v (Spinor.gauge (SpinGaugeGroup.vert g) w) = dist v w := by
      calc
        _ = dist (Spinor.gauge (SpinGaugeGroup.vert g) v) (Spinor.gauge (SpinGaugeGroup.vert g) w) := by rw [he]
        _ = _ := by rw [dist_eq_norm, ← map_sub, Spinor.norm_gauge, dist_eq_norm]
    refine ⟨regularOrbit.gauge_mem _ h.mem, fun w hw => ?_⟩
    rw [dist_fix]
    exact h.near.2 w hw
  rw [← SpinGaugeGroup.gauge_vert_of_rot_eq_one hr, hg, map_one]

venues X E
variable [CompactSpace X]

variable {A C ε e t : ℝ}
variable {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
variable {d r : X → ℝ}

private theorem free_of_guard (h : EstimateHypotheses b o q B z A C t)
    {r : ℝ} (hr : 0 < r)
    (hf : ∀ v : Spinor, v.distRegularOrbit < r → Free v)
    (hm : volumeTarget / 2 ≤ ∫ x, b.energyCutoff x ∂b.g.volumeMeasure)
    (hg : regularOrbitIntegral b q z < volumeTarget / 2 * r ^ 2) :
    FreePoint z := by
  by_contra hn
  have hx (x : X) : r ≤ (b.kahlerData x).distRegularOrbit (q.solderForm x) (z.v x) := by
    by_contra! hd
    apply hn
    exact ⟨x, free_of_pos ((b.kahlerData x).lift (q.solderForm x))⁻¹ (hf _ hd)⟩
  have R := h.regular
  rw [← h.associatedEquation.metric] at hm
  apply hg.not_ge
  calc
    _ ≤ (∫ x, b.energyCutoff x ∂q.metric.volumeMeasure) * r ^ 2 :=
      mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    _ = (∫ x, b.energyCutoff x * r ^ 2 ∂q.metric.volumeMeasure) := (integral_mul_const _ _).symm
    _ ≤ _ := integral_mono ((R.integrable R.chi).mul_const _) (R.integrable R.regularOrbitDensity)
      (fun x => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (hx x) _) (b.energyCutoff_nonneg x))

private theorem coarse {L : ℝ} (h : EstimateHypotheses b o q B z A C t)
    (hb : Bounded q B z L)
    (hm : (∫ x, b.energyCutoff x ∂b.g.volumeMeasure) ≤ volumeTarget + 1) :
    regularOrbitIntegral b q z ≤ (volumeTarget + 1) * (L + 1) ^ 2 := by
  have R := h.regular
  rw [← h.associatedEquation.metric] at hm
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  rw [← integral_mul_const]
  exact integral_mono (R.integrable R.regularOrbitDensity) ((R.integrable R.chi).mul_const _)
    (fun x => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (TwistedAlmostKahler.distRegularOrbit_nonneg _ _ _)
          ((TwistedAlmostKahler.distRegularOrbit_le _ _ _).trans (add_le_add (hb.spin x) le_rfl)) _) (b.energyCutoff_nonneg x))

public theorem eventually_detect : ∀ᶠ η in 𝓝 (0 : ℝ), Detect η := by
  obtain ⟨r, hr, hf⟩ := exists_radius
  have hpos : 0 < volumeTarget / 2 * r ^ 2 := by unfold volumeTarget; positivity
  filter_upwards [gt_mem_nhds hpos] with η hη
  exact fun h hm hg => free_of_guard h hr hf hm (hg.trans_lt hη)

public theorem exists_clamp (L : ℝ) : ∃ H ≥ 1, ClampBound L H := by
  refine ⟨max 1 ((volumeTarget + 1) * (L + 1) ^ 2), le_max_left _ _, ?_⟩
  exact fun h hb hm => (coarse h hb hm).trans (le_max_right _ _)

end Yamabe.Localization.Energy.Bootstrap

end
end OAI

namespace OAI

/-!
# Assembly of the localization energy estimate
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.Localization.Energy.Bootstrap

open Manifolds Monopole Clutching
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Yamabe.NormedInstances

variable {A C : ℝ}

private theorem exists_setup (hA : 1 ≤ A) (hC : A ≤ C) : Nonempty (BootstrapConstants A C) := by
  obtain ⟨L, hL, hpre⟩ := exists_apriori hA hC
  obtain ⟨ρ, hρ, P, hP, hsplice⟩ := exists_splice_bounds hA hC L
  obtain ⟨Q, hQ, horbit⟩ := exists_orbit_bounds hA hC L hρ
  obtain ⟨H, hH, hclamp⟩ := exists_clamp L
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc (0 : ℝ) 1 ∧ Detect η ∧ IntegralTerms.BootstrapEstimate P Q H η :=
    (eventually_mem_nhdsWithin.and
      ((ge_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)).and
        ((eventually_detect.and (IntegralTerms.eventually_works hP hQ hH)).filter_mono
          nhdsWithin_le_nhds)
  obtain ⟨η, ⟨hη, hη'⟩, hd, hw⟩ := hev.exists
  exact ⟨⟨L, ρ, P, Q, H, η, hA, hC, hL, hQ, hη, hη', hpre, hsplice, horbit,
    hclamp, hd, hw⟩⟩

variable (s : BootstrapConstants A C)

section

venues X E
variable [CompactSpace X]

variable {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
variable {d r : X → ℝ}
variable {ε e t : ℝ}

private theorem contribution
    (h : EstimateHypotheses b o q B z A C t)
    (hm : b.CutoffControl (HybridGeometry.torsionTolerance A) C d r) :
    (entry b o q B z d r s.ρ).Contribution s t :=
  ⟨spliced s h hm, balance h⟩

/-! ### Closed -/

section

variable [Boundaryless X]

private theorem closed_pass {w : ℝ}
    (hs : Energy.Small s.η ε e t)
    (hm : b.CutoffEstimates (HybridGeometry.torsionTolerance A) C ε e d r)
    (h : EstimateHypotheses b o q B z A C t)
    (hc : charge o B.adjointGaugeBundle ≤ target)
    (hw : 0 ≤ w)
    (hw' : w ≤ ε)
    (hcaps : (entry b o q B z d r s.ρ).MassAndErrorBounds s.η w)
    (hg : regularOrbitIntegral b q z ≤ ε ∨ r = 0 ∧ Real.exp (-t) ≤ s.η * w) :
    EnergyBounds b q B z s.L w ∧
      (chargeLattice (charge o B.adjointGaugeBundle) → charge o B.adjointGaugeBundle = target) := by
  let a := entry b o q B z d r s.ρ
  have hz : a.heat = 0 := heat_zero h
  have hguard : a.clamp ≤ ε ∨
      (a.transition = 0 ∧ Real.exp (-t) ≤ s.η * w ∧ a.clamp ≤ s.H ∧ a.heat ≤ 0) := by
    rcases hg with hg | ⟨rfl, ht⟩
    · exact .inl hg
    · exact .inr ⟨transitionIntegral_zero, ht, clamp s h hs hm, hz.le⟩
  have hsurp : ∀ i, 0 ≤ a.surplus i := surplus_nonneg h hc
  have hf : a.heat ≤ s.η * ∑ i, a.surplus i :=
    hz.le.trans (mul_nonneg s.pos.le (Finset.sum_nonneg fun i _ => hsurp i))
  obtain ⟨tiny, hsum⟩ := ChargeTerms.bootstrap (contribution s h hm.toCutoffControl) hs
    (orbits s h hs hm) hw hw' hcaps hguard hsurp hf
  exact ⟨energyBounds s h tiny, fun hgrid =>
    eq_target h hc hgrid (hsum.trans (hw'.trans (hs.scale.2.trans s.le)))⟩

private theorem closed_est
    (hs : Energy.Small s.η ε e t)
    (hstrong : b.GeometricEstimates (HybridGeometry.torsionTolerance A) C ε e)
    (h : EstimateHypotheses b o q B z A C t)
    (hc : charge o B.adjointGaugeBundle ≤ target)
    (hg : regularOrbitIntegral b q z ≤ ε ∨
      (b.VanishingTransitionMarker (HybridGeometry.torsionTolerance A) C ε e ∧ Real.exp (-t) ≤ s.η * ε)) :
    EnergyBounds b q B z s.L ε ∧ FreePoint z ∧
    (chargeLattice (charge o B.adjointGaugeBundle) → charge o B.adjointGaugeBundle = target) ∧
    (b.FullyCalibrated (HybridGeometry.torsionTolerance A) C ε e →
      q.nabla B z.A z.v = 0 ∧ ∀ x, (b.kahlerData x).distRegularOrbit (q.solderForm x) (z.v x) = 0) := by
  have hε := hs.scale.1.le
  obtain ⟨hf, he⟩ : EnergyBounds b q B z s.L ε ∧
      (chargeLattice (charge o B.adjointGaugeBundle) → charge o B.adjointGaugeBundle = target) := by
    rcases hg with hg | ⟨⟨d, hm⟩, ht⟩
    · obtain ⟨d, r, hm⟩ := hstrong
      exact closed_pass s hs hm h hc hε le_rfl (caps s hs hm) (.inl hg)
    · exact closed_pass s hs hm h hc hε le_rfl (caps s hs hm) (.inr ⟨rfl, ht⟩)
  refine ⟨hf, free s h hs hstrong hf, he, ?_⟩
  intro hex
  obtain ⟨r, hm⟩ := hex.strong_zero
  have hg' := hf.clamp.trans (half_le_self hε)
  exact rigid s h hex (closed_pass s hs hm h hc le_rfl hε (caps_zero s hex) (.inl hg')).1

end

/-! ### Two pieces -/

venues Y F
variable [CompactSpace Y]

private theorem pair_est
    {o' : Orientation Y} {q' : Equation Y} {B' : Bundle Y SpinGaugeGroup} {z' : Configuration Y}
    (hs : Energy.Small s.η ε e t)
    (hstrong : b.GeometricEstimates (HybridGeometry.torsionTolerance A) C ε e)
    (h : EstimateHypotheses b o q B z A C t)
    (haux : AuxiliaryHypotheses o' q' B' z')
    (hg : regularOrbitIntegral b q z ≤ ε)
    (hsurp : ∀ i, 0 ≤ surplus o B z o' B' z' i)
    (hheat : heatFlux q z + heatFlux q' z' ≤ s.η * ∑ i, surplus o B z o' B' z' i) :
    EnergyBounds b q B z s.L ε ∧ FreePoint z ∧
    EnergyBounds (HybridGeometry.ordinary q'.metric) q' B' z' s.L ε ∧
    (∑ i, surplus o B z o' B' z' i) ≤ ε := by
  obtain ⟨d, r, hm⟩ := hstrong
  obtain ⟨h', hm', hclean⟩ := aux_piece s (t := t) haux
  obtain ⟨tiny, tiny', total⟩ := ChargeTerms.pair
    (contribution s h hm.toCutoffControl) (contribution s h' hm') hs
    (orbits s h hs hm) (caps s hs hm) hclean hg hsurp hheat
  have hf := energyBounds s h tiny
  exact ⟨hf, free s h hs ⟨_, _, hm⟩ hf, energyBounds s h' tiny', total⟩

end

/-! ### The energy estimate -/

private theorem effective : EstimateConstants A C s.L s.η where
  A_one := s.hA
  A_le := s.hC
  L_one := s.hL
  eta_pos := s.pos
  eta_le := s.le
  closed := closed_est s
  pair := pair_est s

public theorem estimate (hA : 1 ≤ A) (hC : A ≤ C) :
    ∃ L ≥ 1, ∃ η > 0, EstimateConstants A C L η := by
  obtain ⟨s⟩ := exists_setup hA hC
  exact ⟨s.L, s.hL, s.η, s.pos, effective s⟩

end Yamabe.Localization.Energy.Bootstrap

end
end OAI

namespace OAI

/-!
# Energy estimate theorem

At fixed coarse geometry bounds A then C, choose the output bound L
and smallness threshold η. See `EstimateConstants`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Energy

public theorem estimate {A C : ℝ} (hA : 1 ≤ A) (hC : A ≤ C) :
    ∃ L ≥ 1, ∃ η > 0, EstimateConstants A C L η :=
  Bootstrap.estimate hA hC

end Yamabe.Localization.Energy

end OAI
