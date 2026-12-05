module

public import OAI.Yamabe.Surgery.Drilling.AssemblyPatch
public import OAI.Yamabe.Localization.GeometricInequalities
import OAI.Yamabe.Surgery.Drilling.AssemblyFlat
import OAI.Yamabe.Surgery.Drilling.TaperCost
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Algebra
import OAI.Yamabe.Localization.GeometricInequalitiesBasic
import OAI.Yamabe.Localization.CutoffProperties
import OAI.Yamabe.Manifolds.ChangeOfVariables.Substitution
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Manifolds.Riemannian.ScalarCurvature
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.Gram.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace OAI

/-!
# Patching costs

Bound the patched activation gradient and control scalar curvature
on the drill disk, proving HybridGeometry.Bound. For terminal calibration on the
undrilled reference, transfer the global inequalities to the drilled
variant (with a small increase in slack).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Surgery.Drilling.Assembly

open Set Filter Topology
open Manifolds
open scoped Yamabe.NormedInstances
open _root_.OAI.Yamabe.Localization MeasureTheory

/-!
## Moving scalar curvature and integrals through the cap chart
-/

namespace DrillingDomain

venue X E4

/-- Chart equals the given model metrically. -/
private structure Models (k : DrillingDomain X) (g : Riemannian X)
    (h : Riemannian AmbientCapPoint) : Prop where
  metric : g.SmoothMetric ⊤
  pull : ∀ w ∈ disk 10, Riemannian.pull k.c g w = h w

namespace Models

variable {k : DrillingDomain X} {g : Riemannian X} {h : Riemannian AmbientCapPoint} (m : k.Models g h)
include m

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private theorem scalar {w : AmbientCapPoint} (hw : w ∈ disk 10) :
    g.scalar (k.c w) = h.scalar w := by
  have he : Riemannian.pull k.c g =ᶠ[𝓝 w] h := by
    filter_upwards [(disk_open 10).mem_nhds hw] using m.pull
  rw [← Riemannian.scalar_congr he]
  exact (Riemannian.scalar_pull ((k.localDiffeomorphismAt hw).smoothAt.of_le le_top) (k.diff_inv hw)
    ((m.metric _).of_le le_top)).symm

private theorem integral_model (f : X → ℝ) :
    ∫ x in k.zone 8, f x ∂g.volumeMeasure = ∫ w in disk 8, f (k.c w) ∂h.volumeMeasure := by
  have cov : ChangeOfVariables h.volumeMeasure g.volumeMeasure k.c (disk 8) (fun _ => 1) := by
    have sub : disk 8 ⊆ disk 10 := disk_mono (by norm_num)
    have hc : SmoothOn 1 k.c (disk 8) :=
      fun _ hw => ((k.localDiffeomorphismAt (sub hw)).smoothAt.of_le le_top).smoothWithin
    refine Riemannian.cov_isometry TorusCap.DiskBundle.std.toLinearEquiv.finrank_eq
      (uniqueDiffOnLeaves_of_isOpen (disk_open _)) (disk_open _).measurableSet hc (k.injective.mono sub) ?_
    intro w hw
    rw [Riemannian.pullWithin, diffWithin_of_mem _ ((disk_open 8).mem_nhds hw)]
    exact (m.pull w (sub hw)).symm
  rw [zone, cov.integral_image]
  simp only [one_smul]

private theorem volume : g.volumeMeasure.real (k.zone 8) = h.volumeMeasure.real (disk 8) := by
  simpa using m.integral_model (fun _ => 1)

private theorem negative_scalar_energy :
    ∫ x in k.zone 8, (max 0 (-g.scalar x)) ^ 2 ∂g.volumeMeasure =
      ∫ w in disk 8, (max 0 (-h.scalar w)) ^ 2 ∂h.volumeMeasure := by
  rw [m.integral_model]
  apply setIntegral_congr_fun (disk_open _).measurableSet
  intro w hw
  dsimp only
  rw [m.scalar (disk_mono (by norm_num) hw)]

end Models
end DrillingDomain

/-!
## Cost of activation

Derivative bound using the flat horizontal block of the metric in the
activation annulus.
-/

namespace DrillingDomain

venue X E4

private def rad (t : ℝ) (z : ℂ) : ℝ := 1 - act t * bump z

private theorem slope (t : ℝ) (z v : ℂ) :
    |diff (rad t) z v| ≤ |fderiv ℝ bump z v| := by
  have hd := (bump_cd.differentiable (by simp) z).hasFDerivAt
  have hd' : HasFDerivAt (rad t) (-(act t • fderiv ℝ bump z)) z :=
    (hd.const_mul _).const_sub _
  rw [diff_selfModel, hd'.fderiv, neg_apply, abs_neg,
    smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (act_mem t).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (act_mem t).2

omit [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized
    X] in
private theorem sigma_der (k : DrillingDomain X) (t : ℝ) {w : AmbientCapPoint} (hw : w ∈ disk 10)
    (v : ℂ × ℝ × ℝ) :
    |diff (k.sigma t) (k.c w) (diff k.c w v)| ≤ |fderiv ℝ bump w.1 v.1| := by
  have e : (k.sigma t ∘ k.c) =ᶠ[𝓝 w] (rad t ∘ Prod.fst) := by
    filter_upwards [(disk_open _).mem_nhds hw] with y hy using k.sigma_c t hy
  have sm : Smooth 1 (rad t) :=
    (smooth_const.sub (smooth_const.mul (Smooth.of_contDiff bump_cd))).of_le le_top
  rw [← ContinuousLinearMap.comp_apply,
    ← diff_comp (((k.sigma_smooth t).of_le le_top).smoothAt) ((k.localDiffeomorphismAt hw).smoothAt.of_le le_top),
    diff_congr e, diff_comp sm.smoothAt smoothAt_fst, diff_prod1]
  exact slope _ _ _

/-- Universal gradient cost. It suffices that on the relevant
annulus the prescribed frame dominate the horizontal difference. -/
private theorem gradientCost (M : ℝ) (hM : 0 ≤ M) :
    ∃ C₀ : ℝ, ∀ C, C₀ ≤ C →
      ∀ (X : MeasuredManifold.{0} E4) (k : DrillingDomain X) (t : ℝ) (g : Riemannian X) (θ : Solder AmbientCapPoint E4),
        (∀ w ∈ disk 10, Riemannian.pull k.c g w = θ.metric w) →
        (∀ (w : AmbientCapPoint), 7 ≤ ‖w.1‖ → ∀ v : ℂ × ℝ × ℝ,
          ∃ a : ℝ, ‖v.1 + a • (Complex.I * w.1)‖ ≤ M * ‖θ w v‖) →
        ∀ x, IsGram (g x) → ∀ u,
          diff (k.sigma t) x u ^ 2 ≤ C ^ 2 * g x u u := by
  obtain ⟨L, hL, bound⟩ := bump_bound
  refine ⟨L*M, ?_⟩
  intro C hC X k t g θ pull hor x hg u
  rcases k.cover x with hx | hx
  · obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := k.diff_surjective hw u
    have geq : g (k.c w) (diff k.c w v) (diff k.c w v) = ‖θ w v‖ ^ 2 := by
      rw [← Gram.pull_apply]
      change Riemannian.pull k.c g w v v = _
      rw [pull w hw, Solder.metric, Gram.pull_apply, Gram.std_apply, real_inner_self_eq_norm_sq]
    rw [geq, ← mul_pow, ← sq_abs (diff (k.sigma t) _ _)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    refine (k.sigma_der t hw v).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _)))
    rcases le_or_gt 7 ‖w.1‖ with large | small
    · obtain ⟨a, ha⟩ := hor w large v
      rw [mul_assoc]
      exact (bound w.1 (le_of_lt hw) v.1 a).trans (mul_le_mul_of_nonneg_left ha hL)
    · have e : bump =ᶠ[𝓝 w.1] (fun _ => (1:ℝ)) := by
        filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds small)]
          with z hz using bump_one (le_of_lt hz)
      rw [e.fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_apply, abs_zero]
      exact mul_nonneg (mul_nonneg hL hM) (norm_nonneg _)
  · have e : k.sigma t =ᶠ[𝓝 x] (fun _ => (1:ℝ)) :=
      hx.mono fun _ => k.sigma_out t
    rw [diff_congr e, diff_const, zero_apply, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (hg.nonneg u)

open TorusCap

/-- Horizontal bound in radial flat coordinates, independent of
the vertical frame. -/
private theorem horizontal :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : AmbientCapPoint) (d : DiskBundle.Radial),
      d.mer = 2 * Real.pi * DiskBundle.radius w → d.vol = 1 →
      ∀ v : ℂ × ℝ × ℝ, ∃ a : ℝ,
        ‖v.1 + a • (Complex.I * w.1)‖ ≤ M * ‖d.coframeMap w v‖ := by
  let A := ContinuousLinearMap.fst ℝ ℂ (ℝ × ℝ) ∘L DiskBundle.std.symm.toContinuousLinearMap
  refine ⟨‖A‖, norm_nonneg _, ?_⟩
  intro w d hm hv v
  refine ⟨Real.pi * v.2.1, ?_⟩
  have e : A (d.coframeMap w v) = v.1 + (Real.pi * v.2.1) • (Complex.I * w.1) := by
    change (DiskBundle.std.symm _).1 = _
    rw [coordinate_identities.solder_flat d w hm hv, DiskBundle.std.symm_apply_apply]
    dsimp only
    rw [Complex.real_smul, Complex.ofReal_mul]
    ac_rfl
  rw [← e]
  exact A.le_opNorm _

end DrillingDomain

/-!
## Paying the costs
-/

open Energy (volumeTarget)
open DrillingDomain (disk)

namespace PatchData.Valid

venue X E4
variable {k : PatchData X} {o : Orientation X} (v : k.Valid o)
include v

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private theorem before (t : ℝ) :
    k.Models (k.geometry t).g (Solder.metric (Taper.flat k.scale)) where
  metric := (v.good.good t).g
  pull _ hw := v.initial t hw

omit [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized
    X] in
private theorem after (t : ℝ) :
    k.Models (k.out t).g (k.f t).metric where
  metric := (v.regularFamily_out.good t).g
  pull _ hw := k.pull_patch k.g k.f t hw

omit [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] in
private theorem activation (t : ℝ) :
    TransitionBounds (k.geometry t) (k.out t) (k.zone 8) o where
  old_regular := v.good.good t
  new_regular := v.regularFamily_out.good t
  range := k.sigma_mem t
  ref := v.pure t
  ak := rfl
  same _ := v.patchable.same_pos t
  region := (k.zone_open (by norm_num)).measurableSet
  outside _ := k.sigma_out t

end PatchData.Valid

/-- VanishingTransitionMarker-survival estimate. -/
private theorem flat_budget {e : ℝ} (he : 0 < e) :
    ∀ᶠ R : ℝ in atTop,
      ∀ (X : MeasuredManifold.{0} E4) [CompactSpace X]
          (k : PatchData X) (o : Orientation X), k.scale = R → k.Valid o →
        ∀ t ν C, 1 ≤ C → (k.geometry t).g.volumeMeasure.real univ = volumeTarget →
          (k.geometry t).VanishingTransitionMarker ν C (Real.exp (-1.01 * R)) (e/2) →
          (k.out t).VanishingTransitionMarker ν C (Real.exp (-1.01 * R)) e := by
  obtain ⟨V, _, hV⟩ := Taper.volume_flat
  obtain ⟨K, _, hK⟩ := Taper.cost_bound
  have pos : 0 < volumeTarget := by unfold volumeTarget; positivity
  filter_upwards [
    exp_absorb (by norm_num : (0:ℝ) < 2) (half_pos pos) V,
    exp_absorb (by norm_num : (1.01:ℝ) < 2) (half_pos he) (V+K)
  ] with R sm1 sm2
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one] at sm1
  rw [add_mul] at sm2
  intro X _ k o hk v t ν C hC vol
  subst R
  have vs := hV k.scale v.one_le
  have ks := hK k.scale v.one_le (yaw t)
  apply (v.activation t).flat hC he.le (Real.exp_pos _) vol
  · rw [(v.before t).volume]
    exact vs.trans sm1
  · rw [(v.before t).volume, (v.after t).negative_scalar_energy]
    exact (add_le_add vs ks).trans sm2

public theorem costs (B C₀ : ℝ) (hB : 1 ≤ B) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, B ≤ C ∧ C₀ ≤ C ∧
    ∀ e : ℝ, 0 < e → ∀ᶠ R in atTop,
      ∀ (X : MeasuredManifold.{0} E4) [CompactSpace X]
          (k : PatchData X) (o : Orientation X), k.scale = R → k.Valid o →
        ∀ t : ℝ, (k.geometry t).Bound B C₀ →
          (k.out t).Bound B C ∧
          ((k.geometry t).g.volumeMeasure.real univ = volumeTarget →
            ∀ ν : ℝ, (k.geometry t).VanishingTransitionMarker ν C₀ (Real.exp (-1.01 * R)) (e/2) →
                (k.out t).VanishingTransitionMarker ν C (Real.exp (-1.01 * R)) e) := by
  obtain ⟨S, _, scalar⟩ := Taper.scalar_bound
  obtain ⟨M, hM, hor⟩ := DrillingDomain.horizontal
  obtain ⟨G, gradient⟩ := DrillingDomain.gradientCost M hM
  let C := max (max B C₀) (max S G)
  have bc : max B C₀ ≤ C := le_max_left ..
  have sg : max S G ≤ C := le_max_right ..
  obtain ⟨ble, cle⟩ := max_le_iff.mp bc
  obtain ⟨sle, gle⟩ := max_le_iff.mp sg
  refine ⟨C, ble, cle, fun e he => ?_⟩
  filter_upwards [flat_budget he] with R flat
  intro X _ k o hk v t hb
  refine ⟨?_, fun vol ν h => flat X k o hk v t ν C (hB.trans ble) vol
    (h.mono cle le_rfl (Real.exp_pos _).le)⟩

  have grad := gradient C gle X k.toDrillingDomain t (k.out t).g (k.f t) (v.after t).pull (by
    intro w hw u
    have base : k.f t w = Taper.flat k.scale w :=
      Taper.solder_start v.one_le (.inr ((by norm_num : (6:ℝ) ≤ 7).trans hw))
    rw [base]
    exact hor w (Taper.flatProfile k.scale _) rfl rfl u)

  intro x
  refine {
    σ := k.sigma_mem t x
    dσ := grad x ((v.after t).metric x).isGram
    scalar := ?_
    almostKahler := ?_ }

  · intro h
    have hx : x ∈ k.zone 8 := by
      by_contra h'
      exact h.ne (k.sigma_out t h')
    obtain ⟨w, hw, rfl⟩ := hx
    rw [(v.after t).scalar (DrillingDomain.disk_mono (by norm_num) hw)]
    exact (neg_le_neg sle).trans (scalar k.scale v.one_le _ _ (le_of_lt (DrillingDomain.disk_mono (by norm_num) hw)))
  · intro h
    rw [(v.activation t).same x h, (v.activation t).ak]
    have weak := hb.mono (lt_of_lt_of_le zero_lt_one hB)
      (lt_of_lt_of_le zero_lt_one hC₀) le_rfl cle
    exact (weak x).almostKahler (by rw [v.pure]; exact zero_lt_one)

end Yamabe.Surgery.Drilling.Assembly

end

end OAI
