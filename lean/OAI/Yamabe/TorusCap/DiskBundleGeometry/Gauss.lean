module
public import OAI.Yamabe.TorusCap.DiskBundle.GaussData
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Omega
import OAI.Yamabe.TorusCap.DiskBundleGeometry.PolarJet
import OAI.Yamabe.TorusCap.DiskBundleGeometry.CoframeIdentities
import OAI.Yamabe.TorusCap.DiskBundleGeometry.RadialIdentities
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Algebra
import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
import OAI.Yamabe.Manifolds.Solder.SolderConnection
import OAI.Yamabe.Monopole.SpinFull
import OAI.Yamabe.Monopole.SpinInfinitesimal
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Form.Linearity
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Lie.Bracket
import OAI.Yamabe.Manifolds.Bundle.AlternatingBundle
import OAI.Yamabe.Manifolds.BundleTangentFrame
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.TorusFlat
import OAI.Yamabe.Manifolds.Solder.Curvature
import OAI.Yamabe.Manifolds.Gram.Basic
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

/-!
Use polar parametrization on the punctured region for LC and curvature,
and extend continuously to the axis.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.TorusCap.DiskBundleGeometry

open DiskBundle Manifolds Monopole Filter Set
open scoped Real Topology Yamabe.NormedInstances

open PolarJet

public lemma dr_gen01 : OrthogonalAction.actionDerivative SO4 E4 gen01 = firstPlaneGenerator := by
  refine ContinuousLinearMap.ext fun v => E4.quat.injective ?_
  exact (SO4.quat_gl_dLie gen01 v).trans (by
    ext <;> simp [gen01, firstPlaneGenerator_apply] <;> ring)

private lemma raw_ca
    {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Connection X SO4} {x : X} {n}
    (hTB : tangentBundle X = 1) :
    (1 : Bundle X SO4).SmoothConnectionAt n A x ↔ SmoothAt n A x := by
  change (1 : Bundle X SO4).SmoothConnectionWithin n A univ x ↔ _
  rw [Bundle.smoothConnectionWithin_one_iff, hTB]
  rfl

private lemma lc_theta (p) {z : PolarVec} (hz : 0 < z.1) :
    Solder.leviCivita (1 : Bundle PolarVec SO4) (theta p) z = gamma p z := by
  have h : (1 : Bundle PolarVec SO4).SmoothSolderWithin 1 (theta p) univ z :=
    (coframe_identities.good_ambient p _).solder_pullWithin (mem_univ z) uniqueDiffOnLeaves_univ (smooth_chart z)
      (.of_forall (fun _ => mem_univ _)) (chart_inv hz)
  have hd : SmoothAt 1 (theta p) z := by
    have t := h.smoothSectionWithin
    rw [tangentBundle_self, Bundle.push_one] at t
    exact t
  refine h.leviCivitaWithin_eq_normed SO4.full (mem_univ z) uniqueDiffOnLeaves_univ (fun u v => ?_)
  rw [fderivWithin_univ]
  exact torsion dr_gen01 p hz (hd.contDiffAt.differentiableAt (by simp)) u v

public lemma lc_ambient (p) : Solder.leviCivita (1 : Bundle _ SO4) (ambient p) = alphaAmbient p := by
  have hs : Smooth 0 (Solder.leviCivita (1 : Bundle _ SO4) (ambient p)) :=
    fun w => (raw_ca (tangentBundle_flat _)).mp
      ((coframe_identities.good_ambient p w).smoothConnectionAt_leviCivita 0 SO4.full Bundle.regularWithin_one)
  refine Continuous.ext_on dense_pos hs.continuous
    ((smooth_alphaAmbient (n := 0) p).continuous) (fun w hw => ?_)
  obtain ⟨z, hz, rfl⟩ := exists_chart hw
  have h := (Solder.leviCivita_pull SO4.full (smooth_chart z) (chart_inv hz)
    Bundle.regularWithin_one (coframe_identities.good_ambient p _)).symm.trans (lc_theta p hz)
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := (chart_inv hz).surjective v
  exact ContinuousLinearMap.ext_iff.mp h u

private lemma smoothConnection_alphaAmbient (p) {n} : (1 : Bundle _ SO4).SmoothConnection n (alphaAmbient p) :=
  fun w => (raw_ca (tangentBundle_flat _)).mpr (smooth_alphaAmbient p w)

private lemma curvature_gamma (p) {z : PolarVec} (hz : 0 < z.1) (u v) :
    (1 : Bundle _ SO4).curvature (gamma p) z ![u,v] =
      (-gauss p z.1 * area01 (theta p z u) (theta p z v)) • gen01 := by
  have hb : Lie.ad SO4 (gamma p z u) (gamma p z v) = 0 := by
    obtain ⟨a, ha⟩ := gamma_line p hz u
    obtain ⟨b, hb⟩ := gamma_line p hz v
    rw [ha, hb, map_smul, map_smul, smul_apply, Lie.ad_self, smul_zero, smul_zero]
  have hs : (1 : Bundle _ SO4).SmoothConnectionWithin 1 (gamma p) univ z :=
    (smoothConnection_alphaAmbient p _).pullWithin (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (smooth_chart z)
      (mapsTo_univ _ _) Bundle.regularWithin_one
  rw [Bundle.curvature, Bundle.one_curvatureWithin_apply, hb, add_zero,
    exteriorDerivativeWithin_of1_apply (mem_univ _) uniqueDiffOnLeaves_univ (Bundle.smoothConnectionWithin_one_iff.mp hs), tangentBundle_self]
  simp only [diffWithin_selfModel, fderivWithin_univ]
  exact dgamma_skew p hz u v

private lemma continuous_curvature (p) :
    Continuous ((1 : Bundle _ SO4).curvature (alphaAmbient p)) := by
  suffices Smooth 0 ((1 : Bundle _ SO4).curvature (alphaAmbient p)) from this.continuous
  intro w
  have h := (smoothConnection_alphaAmbient p w).curvatureWithin 0 (mem_univ w) uniqueDiffOnLeaves_univ Bundle.regularWithin_one
  rw [Bundle.forms, tangentBundle_flat, Bundle.ad, Bundle.push_one, Bundle.alternatingTensors_one_one] at h
  exact h

private lemma pull_curvature
    {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X 2]
    {f : X → ℂ × CoreTorus} (hf : Smooth 2 f) (p x u v) :
    (1 : Bundle _ SO4).curvature (Connection.pull f (alphaAmbient p)) x ![u,v] =
      (1 : Bundle _ SO4).curvature (alphaAmbient p) (f x) ![diff f x u, diff f x v] := by
  have h := Bundle.curvature_pull hf Bundle.regular_one (smoothConnection_alphaAmbient p)
  rw [Bundle.pull_one] at h
  rw [h]
  change (1 : Bundle _ SO4).curvature (alphaAmbient p) (f x) (diff f x ∘ ![u,v]) = _
  refine congrArg _ (funext (fun i => ?_))
  fin_cases i <;> rfl

public lemma curvature_ambient (p w u v) :
    (1 : Bundle _ SO4).curvature (alphaAmbient p) w ![u,v] =
      (-gauss p (radius w) * area01 (ambient p w u) (ambient p w v)) • gen01 := by
  have h (s) (j) : Continuous (fun x => ambient p x s j) :=
    (PiLp.continuous_apply _ _ _).comp
      ((radial_identities.sm_ambient (n := 0) p).continuous.clm_apply continuous_const)
  have hc : Continuous (fun x =>
      (-gauss p (radius x) * area01 (ambient p x u) (ambient p x v)) • gen01) :=
    ((((coordinate_identities.continuous_gauss p).comp tube_identities.continuous_rd).neg).mul
      (((h u 0).mul (h v 1)).sub ((h u 1).mul (h v 0)))).smul continuous_const
  have hd : Continuous (fun x => (1 : Bundle _ SO4).curvature (alphaAmbient p) x ![u,v]) :=
    (continuous_curvature p).eval continuous_const
  refine congrFun (Continuous.ext_on dense_pos hd hc (fun x hx => ?_)) w
  obtain ⟨z, hz, rfl⟩ := exists_chart hx
  obtain ⟨s, rfl⟩ := (chart_inv hz).surjective u
  obtain ⟨t, rfl⟩ := (chart_inv hz).surjective v
  rw [← pull_curvature smooth_chart, rd_chart hz]
  exact curvature_gamma p hz s t

private lemma pull_alpha (p) : Connection.pull val (alphaAmbient p) = alpha p := by
  funext w
  change alphaAmbient p (val w) ∘L diff val w = alpha p w
  rw [diff_val]
  rfl

public lemma lc (p) : Solder.leviCivita (1 : Bundle DiskBundle SO4) (coframe p) = alpha p := by
  funext w
  have hi : (diff val w).IsInvertible := by
    rw [diff_val]
    exact ⟨.refl _ _, rfl⟩
  rw [← coframe_identities.pull_val, ← pull_alpha, ← lc_ambient]
  exact Solder.leviCivita_pull SO4.full (smooth_val w) hi Bundle.regularWithin_one (coframe_identities.good_ambient p _)

public lemma curvature (p w u v) :
    (1 : Bundle DiskBundle SO4).curvature (alpha p) w ![u,v] =
      (-gauss p (radius (val w)) * area01 (coframe p w u) (coframe p w v)) • gen01 := by
  rw [← pull_alpha, pull_curvature smooth_val, curvature_ambient, diff_val]
  rfl

end Yamabe.TorusCap.DiskBundleGeometry

end
end OAI

namespace OAI

/-!
Finish the cigar Gauss packet: contracting its curvature gives scalar curvature twice K.
-/

set_option autoImplicit false
noncomputable section
namespace Yamabe.TorusCap.DiskBundleGeometry
open DiskBundle Manifolds Filter Set
open scoped Real Topology

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Monopole

private lemma trace01 (k : ℝ) :
    ∑ i, ∑ j, Gram.std E4
      ((-k * area01 (E4.basis i) (E4.basis j)) • firstPlaneGenerator (E4.basis j)) (E4.basis i)
      = 2 * k := by
  simp [Fin.sum_univ_four, firstPlaneGenerator_apply, area01]
  ring

private lemma scalar01
    {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
    {θ : Solder X E4} {x : X} {A : Connection X SO4} {k : ℝ}
    (h : (1 : Bundle X SO4).SmoothSolderAt 2 θ x)
    (hL : θ.leviCivita (1 : Bundle X SO4) = A)
    (hF : ∀ u v, (1 : Bundle X SO4).curvature A x ![u,v] =
      (-k * area01 (θ x u) (θ x v)) • gen01) :
    θ.metric.scalar x = 2 * k := by
  refine (h.scalarWithin SO4.full (mem_univ x) uniqueDiffOnLeaves_univ Bundle.regularWithin_one E4.basis).trans ?_
  unfold Solder.leviCivita at hL
  unfold Bundle.curvature at hF
  simp only [hL, hF, h.isInvertible.self_apply_inverse, map_smul, smul_apply, dr_gen01]
  simpa only [map_smul, smul_apply] using trace01 k

public theorem curvature_identities : GaussianCurvatureIdentities where
  dr_gen01 := dr_gen01
  sm_omega01 := smooth_omega01
  omega01_radial := omega01_radial
  alpha_tube := alpha_tube
  lc := lc
  lc_ambient := lc_ambient
  curvature := curvature
  curvature_ambient := curvature_ambient
  scalar p w := scalar01 (coframe_identities.good p w) (lc p) (curvature p w)
  scalar_ambient p w := scalar01 (coframe_identities.good_ambient p w) (lc_ambient p) (curvature_ambient p w)

end Yamabe.TorusCap.DiskBundleGeometry

end
end OAI

namespace OAI

namespace Yamabe.TorusCap

public theorem curvature_identities : GaussianCurvatureIdentities :=
    DiskBundleGeometry.curvature_identities

end Yamabe.TorusCap

end OAI
