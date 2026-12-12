module

public import OAI.Yamabe.TorusCap.DiskBundle.SpinVertical
public import OAI.Yamabe.TorusCap.DiskBundle.SpinCover
public import OAI.Yamabe.Localization.Holonomy
import OAI.Yamabe.Manifolds.Bundle.TransportLaws
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.TorusCap.DiskBundle.Space
import OAI.Yamabe.Manifolds.Lie.LogDerivative
import OAI.Yamabe.Manifolds.Bundle.TransportVariation
public import OAI.Yamabe.TorusCap.DiskBundle.SpinHolonomy
import OAI.Yamabe.TorusCap.DiskBundle.SpinFlatReference
import OAI.Yamabe.TorusCap.BoundaryHolonomyLoopIdentities
import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
import OAI.Yamabe.Manifolds.Tube.Basic
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity

/-!
# Descend gauges constructed on the universal cover

We factor out a key analytic input: developing a flat
connection upstairs; see Variation.
-/

namespace OAI

public section
noncomputable section

namespace Yamabe.TorusCap.DiskBundle.SpinBundle

open Manifolds Monopole Localization.Holonomy Set
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

section

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gauge g takes A to B (trivial bundle). -/
structure IsIso (A B : Connection X GaugeGroup) (g : X → GaugeGroup) : Prop where
  sm : Smooth ⊤ g
  gauge : Bundle.gauge 1 1 g A = B

namespace IsIso

variable {A B C : Connection X GaugeGroup} {f g : X → GaugeGroup} [RegularModel X 1]

omit [RegularModel X 1] in
theorem hSm (h : IsIso A B f) : Bundle.SmoothBundleMap 1 1 1 f := by
  simpa using h.sm.of_le (show (1 : ℕ∞) ≤ ⊤ from le_top)

theorem trans (h : IsIso A B f) (h' : IsIso B C g) : IsIso A C (g * f) := by
  refine ⟨h'.sm.gmul h.sm, ?_⟩
  rw [← Bundle.gauge_gauge Bundle.regular_one Bundle.regular_one Bundle.regular_one h.hSm h'.hSm,
    h.gauge, h'.gauge]

theorem symm (h : IsIso A B f) : IsIso B A f⁻¹ := by
  refine ⟨h.sm.ginv, ?_⟩
  rw [← h.gauge]
  exact Bundle.gauge_inv_gauge Bundle.regular_one Bundle.regular_one h.hSm A

open scoped LieCharts in
omit [RegularModel X 1] in
theorem const (k : GaugeGroup) : IsIso 0 0 (fun _ : X => k) := by
  refine ⟨smooth_const, ?_⟩
  funext x
  have hzero : Lie.logDerivativeWithin (fun _ : X => k)⁻¹ univ x = 0 :=
    diffWithin_const (c := k⁻¹) ..
  rw [Bundle.gauge, Bundle.one_gaugeWithin, hzero]
  simp

theorem path (h : IsIso A B f) (hA : (1 : Bundle X GaugeGroup).SmoothConnection ⊤ A)
    {γ : ℝ → X} (hγ : Smooth ⊤ γ) :
    holonomy B γ = f (γ 1) * holonomy A γ * (f (γ 0))⁻¹ := by
  rw [← h.gauge]
  exact Bundle.parallelTransport_gauge Bundle.regular_one Bundle.regular_one hA h.hSm (hγ.of_le le_top).smoothOn

end IsIso
end

structure IsFlat (A : Connection DiskBundle GaugeGroup) : Prop where
  connection_smooth : (1 : Bundle DiskBundle GaugeGroup).SmoothConnection ⊤ A
  curvature : (1 : Bundle DiskBundle GaugeGroup).curvature A = 0

/-- Can trivialize a smooth flat connection upstairs with identity at basepoint. -/
@[expose] def Develop : Prop :=
  ∀ {A : Connection DiskBundle GaugeGroup} (_ : IsFlat A) (u : Disk),
    ∃ g, IsIso (Connection.pull coverProjection A) 0 g ∧ g (base u) = 1

theorem isFlat_of_config {c : Configuration DiskBundle}
    (hc : (1 : Bundle DiskBundle SpinGaugeGroup).SmoothConfig ⊤ c)
    (hflat : (1 : Bundle DiskBundle SpinGaugeGroup).adjointGaugeBundle.curvature c.A = 0) : IsFlat c.A := by
  have hadj : (1 : Bundle DiskBundle AdjointGaugeGroup).SmoothConnectionOn ⊤ c.A univ := by
    rw [← nadj]
    exact fun x _ => (hc x).1
  have hco := (co_gau uniqueDiffOnLeaves_univ ⊤).mpr hadj
  have hA : (1 : Bundle DiskBundle GaugeGroup).SmoothConnection ⊤ c.A := fun x => hco x trivial
  refine ⟨hA, ?_⟩
  have he := Bundle.curvature_push AdjointGaugeGroup.proj Bundle.regular_one (hA.of_le le_top)
  rw [nadj] at hflat
  rw [Bundle.push_one, proj_push, hflat, AdjointGaugeGroup.dLie_proj] at he
  exact he.symm

private theorem pull_injective {A B : Connection DiskBundle GaugeGroup}
    (h : Connection.pull coverProjection A = Connection.pull coverProjection B) : A = B := by
  funext x
  obtain ⟨f, hf, hf'⟩ := localLift x
  have move (C : Connection DiskBundle GaugeGroup) : C x = Connection.pull f (Connection.pull coverProjection C) x := by
    have eq := Connection.pullWithin_comp (mem_univ x) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ
      (smooth_coverProjection.of_le le_top).smoothWithin (hf.of_le le_top) (mapsTo_univ ..) C
    rw [hf', Connection.pullWithin_id (mem_univ x) uniqueDiffOnLeaves_univ] at eq
    exact eq
  rw [move A, move B, h]

/-- Check gauge transformation upstairs. -/
private theorem unpull {A B : Connection DiskBundle GaugeGroup} {g : DiskBundle → GaugeGroup}
    (h : IsIso (Connection.pull coverProjection A) (Connection.pull coverProjection B) (g ∘ coverProjection)) : IsIso A B g := by
  have sg := smooth_descend g h.sm
  have hg : Bundle.SmoothBundleMap 1 1 1 g := by
    simpa using sg.of_le (show (1 : ℕ∞) ≤ ⊤ from le_top)
  refine ⟨sg, pull_injective ?_⟩
  rw [← Bundle.gauge_pull (smooth_coverProjection.of_le le_top) hg]
  exact h.gauge

/-- Transport via a trivialization upstairs. -/
private theorem universalCover_path {A : Connection DiskBundle GaugeGroup}
    {g : UniversalCover → GaugeGroup} (h : IsIso (Connection.pull coverProjection A) 0 g)
    {γ : ℝ → UniversalCover} (hγ : Smooth ⊤ γ) :
    holonomy A (coverProjection ∘ γ) = (g (γ 1))⁻¹ * g (γ 0) := by
  rw [← holonomy_pull (smooth_coverProjection.of_le le_top) (hγ.of_le le_top).smoothOn,
    h.symm.path (fun _ => Bundle.smoothConnectionWithin_one_zero) hγ,
    show holonomy 0 γ = 1 from Bundle.parallelTransportAlong_zero ..]
  simp

namespace Develop

/-- Conjugating both generating holonomies gives a gauge. -/
theorem descent (hd : Develop) {A B : Connection DiskBundle GaugeGroup} (hA : IsFlat A)
    (hB : IsFlat B)
    (u : Disk) (k : GaugeGroup)
    (ha : k * holonomy A (pathA u) * k⁻¹ = holonomy B (pathA u))
    (hb : k * holonomy A (pathB u) * k⁻¹ = holonomy B (pathB u)) :
    ∃ g, IsIso A B g ∧ g (coverProjection (base u)) = k := by
  obtain ⟨a, hia, ea⟩ := hd hA u
  obtain ⟨b, hib, eb⟩ := hd hB u
  -- Upstairs: trivialize both as above;
  -- in these trivializations use constant gauge k. Descend via monodromy.
  let f : UniversalCover → GaugeGroup := b⁻¹ * ((fun _ => k) * a)
  have hi : IsIso (Connection.pull coverProjection A) (Connection.pull coverProjection B) f :=
    (hia.trans (.const _)).trans hib.symm
  have e : f (base u) = k := by simp [f, ea, eb]
  obtain ⟨g, hg⟩ := descend_of_monodromy (holonomy A) (holonomy B) u k ha hb f e (by
    intro γ hγ
    rw [universalCover_path hib hγ, universalCover_path hia hγ]
    simp only [f, Pi.mul_apply, Pi.inv_apply]
    group)
  exact ⟨g, unpull (hg.symm ▸ hi), (congrFun hg _).trans e⟩

/-- Meridian holonomy in global frame is trivial since meridian lifts to a loop. -/
theorem mer_holonomy (hd : Develop) {A : Connection DiskBundle GaugeGroup} (hA : IsFlat A) (p : Slope)
    (hs : Smooth ⊤ (mer p)) : holonomy A (mer p) = 1 := by
  obtain ⟨g, hg, -⟩ := hd hA edge
  have sl : Smooth ⊤ (merLift p) := hs.fst.prodMk smooth_const
  rw [← coverProjection_merLift, universalCover_path hg sl, merLift_one, inv_mul_cancel]

end Develop

end Yamabe.TorusCap.DiskBundle.SpinBundle

end

end

end OAI

namespace OAI

/-!
# Developing a flat connection upstairs

Transport along ray paths gives a trivialization: by the variation
formula at zero curvature, inverse transport gauges the endpoint
pullback (by the covering map) to the start pullback (zero).
-/

public section
noncomputable section

namespace Yamabe.TorusCap.DiskBundle.SpinBundle

open Manifolds Monopole Localization.Holonomy Set
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

theorem develop : Develop := by
  intro A hA u
  let γ (x : UniversalCover) := coverProjection ∘ ray u x
  have hγ : Smooth ⊤ (Function.uncurry γ) := smooth_coverProjection.comp (smooth_uncurry_ray u)
  have e0 : (fun x => γ x 0) = fun _ => coverProjection (base u) := by
    simp [γ, ray_zero]
  have e1 : (fun x => γ x 1) = coverProjection := by
    simp [γ, ray_one]
  have n0 : Connection.pullWithin (fun x => γ x 0) univ A = 0 := by
    rw [e0]
    funext x
    simp [Connection.pullWithin_apply, diffWithin_const]
  have co := hA.connection_smooth.smoothConnectionOn uniqueDiffOnLeaves_univ Bundle.regular_one
  refine ⟨(fun x => holonomy A (γ x))⁻¹, ⟨?_, ?_⟩, ?_⟩
  · apply Smooth.ginv
    simpa using co.smoothBundleMapOn_parallelTransport (S := univ) uniqueDiffOnLeaves_univ Bundle.regularOn_one
      (hγ.of_le le_top).smoothOn (mapsTo_univ ..)
  · funext x
    refine ContinuousLinearMap.ext fun v => ?_
    have e := (co.of_le le_top).parallelTransport_variation_zero uniqueDiffOnLeaves_univ Bundle.regularOn_one
      (hγ.of_le le_top).smoothOn (mapsTo_univ ..) uniqueDiffOnLeaves_univ (mem_univ x) v (by
        intro t ht
        rw [← Bundle.curvature, hA.curvature]
        rfl)
    rw [n0, e1] at e
    exact e
  · have he : γ (base u) = fun _ => coverProjection (base u) := by
      funext t; simp [γ, ray_base]
    rw [Pi.inv_apply, he]
    exact inv_eq_one.mpr (Bundle.parallelTransportAlong_const _ rfl A ..)

end Yamabe.TorusCap.DiskBundle.SpinBundle

end

end

end OAI

namespace OAI

/-! Classification by meridian and longitude holonomy of flat connections on the torus cap. -/

public section
noncomputable section

namespace Yamabe.TorusCap.DiskBundle.SpinBundle

open Yamabe.Manifolds Yamabe.Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Localization.Holonomy

variable {p : Slope} {t : TorusAngles} {c : Configuration DiskBundle}

private theorem flat_referenceConfiguration (t : TorusAngles) : IsFlat (referenceConfiguration t).A :=
  isFlat_of_config (xSm_referenceConfiguration t) (curvature_referenceConfiguration t)

private theorem seam_holonomy {γ : ℝ → Tor3} (hγ : Smooth ⊤ γ) (c : Configuration DiskBundle) :
    holonomy (Configuration.pull (tube p).centralSlice c).A γ = holonomy c.A ((tube p).centralSlice ∘ γ) :=
  holonomy_pull ((tube_identities.good p).smooth_centralSlice.of_le le_top) (hγ.of_le le_top).smoothOn _

variable (hc : (1 : Bundle DiskBundle SpinGaugeGroup).SmoothConfig ⊤ c)
variable (hflat : (1 : Bundle DiskBundle SpinGaugeGroup).adjointGaugeBundle.curvature c.A = 0)
include hc hflat

theorem _root_.OAI.Yamabe.TorusCap.DiskBundle.meridionalHolonomy
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z) :
    holonomy (Bundle.act 1 1 (fun y : Tor3 => (collar p t (y 1))⁻¹) (Configuration.pull (tube p).centralSlice c)).A
      (yLoop ![(p.multiplicity : ℤ), -1, (p.index : ℤ)] 0) = GaugeGroup.z := by
  let v := ![(p.multiplicity : ℤ), -1, (p.index : ℤ)]
  have sm := (tube_identities.good p).smooth_centralSlice
  have hm := develop.mer_holonomy (isFlat_of_config hc hflat) p (sm.comp (smooth_yLoop v 0))
  have hm' : holonomy (Configuration.pull (tube p).centralSlice c).A (yLoop v 0) = 1 :=
    (seam_holonomy (smooth_yLoop _ _) c).trans hm
  have hc' : (1 : Bundle Tor3 SpinGaugeGroup).SmoothConfig 0 (Configuration.pull (tube p).centralSlice c) :=
    (hc.of_le le_top).pull (sm.of_le le_top) Bundle.regular_one
  -- The meridian holonomy was trivial in global frame. Now apply spin correction.
  obtain ⟨k, hk⟩ := holonomy_collar ht hc' 0
  rw [hk v, hm', mul_one, mul_inv_cancel, mul_one]
  exact (zpow_neg_one _).trans GaugeGroup.inv_z

theorem _root_.OAI.Yamabe.TorusCap.DiskBundle.exists_gauge (hv : c.v = 0) (k : GaugeGroup)
    (ha : k * holonomy c.A (core ∘ CoreTorus.loopA) * k⁻¹ = DiagonalTorus.gauge t.diag)
    (hb : holonomy c.A (core ∘ CoreTorus.loopB) = 1) :
    ∃ u : DiskBundle → SpinGaugeGroup, Smooth ⊤ u ∧ (∀ x, SpinGaugeGroup.rot (u x) = 1) ∧
      u (core 0) = SpinGaugeGroup.gauge k ∧ Bundle.act 1 1 u c = referenceConfiguration t := by
  obtain ⟨f, hi, e⟩ := develop.descent (isFlat_of_config hc hflat)
    (flat_referenceConfiguration t) origin k
    (by rw [pathA_origin, ha, holonomy_referenceConfiguration_loopA])
    (by rw [pathB_origin, hb, holonomy_referenceConfiguration_loopB, mul_one, mul_inv_cancel])
  rw [base_origin] at e
  exact ⟨SpinGaugeGroup.gauge ∘ f, SpinGaugeGroup.gauge.smooth.comp hi.sm, fun _ => SpinGaugeGroup.rot_gauge _,
    congrArg SpinGaugeGroup.gauge e, act_vertical (hi.sm.of_le le_top) hi.gauge hv (referenceConfiguration_v _)⟩

theorem _root_.OAI.Yamabe.TorusCap.DiskBundle.exists_gauge_rel (hv : c.v = 0)
    (hbd : Configuration.pull (tube p).centralSlice c = Configuration.pull (tube p).centralSlice (referenceConfiguration t)) :
    ∃ u : DiskBundle → SpinGaugeGroup, Smooth ⊤ u ∧ (∀ x, SpinGaugeGroup.rot (u x) = 1) ∧
      (∀ y, u ((tube p).centralSlice y) = 1) ∧ Bundle.act 1 1 u c = referenceConfiguration t := by
  -- Agreement along the seam gives equal transports on seam paths;
  -- in particular for the two loops we need for descent.
  have eq {γ : ℝ → Tor3} (hγ : Smooth ⊤ γ) :
      holonomy c.A ((tube p).centralSlice ∘ γ) = holonomy (referenceConfiguration t).A ((tube p).centralSlice ∘ γ) := by
    rw [← seam_holonomy hγ, ← seam_holonomy hγ, hbd]
  have hf := isFlat_of_config hc hflat
  obtain ⟨f, hi, e⟩ := develop.descent hf (flat_referenceConfiguration t) edge 1
    (by rw [pathA_edge p, one_mul, inv_one, mul_one, eq (smooth_yLoop _ _)])
    (by rw [pathB_edge p, one_mul, inv_one, mul_one, eq (smooth_yLoop _ _)])
  rw [base_edge p] at e
  refine ⟨SpinGaugeGroup.gauge ∘ f, SpinGaugeGroup.gauge.smooth.comp hi.sm, fun _ => SpinGaugeGroup.rot_gauge _, ?_,
    act_vertical (hi.sm.of_le le_top) hi.gauge hv (referenceConfiguration_v _)⟩
  intro y
  -- f is trivial along seam by transport from seam basepoint.
  obtain ⟨γ, hγ, e0, e1⟩ := smooth_toZero y
  have h := hi.path hf.connection_smooth ((tube_identities.good p).smooth_centralSlice.comp hγ)
  rw [← eq hγ, Function.comp_apply, Function.comp_apply, e0, e1, e, inv_one, mul_one] at h
  have fy := mul_right_cancel (h.symm.trans (one_mul _).symm)
  rw [Function.comp_apply, fy, map_one]

end Yamabe.TorusCap.DiskBundle.SpinBundle

end

end

end OAI
