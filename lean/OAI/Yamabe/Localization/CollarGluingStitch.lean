module

public import OAI.Yamabe.Manifolds.PartitionOfUnity
public import OAI.Yamabe.Manifolds.Lie.Exponential
public import OAI.Yamabe.Manifolds.Bundle.LocalFrames
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Boundary
public import OAI.Yamabe.Monopole.Pullback
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Gauge.TransportRegularity
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Monopole.ConfigurationPullback

namespace OAI

/-!
# Cutting off a gauge near a set where it's the identity

In the gauge smoothing argument we are in a trivialization near the boundary.
We extend an initially local Dirichlet gauge to a global one with a cutoff
in exponential coordinates within the trivialization. It matters that we
preserve both low regularity (through the boundary) and high regularity
(away from the boundary).
-/

set_option autoImplicit false

namespace Yamabe.Localization.Seam.Patch.SobolevRegularity

open Manifolds Set Filter Topology

variable {X G H : Type} [TopologicalSpace X] [Space X]
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [Group H] [TopologicalSpace H] [Space H] [LieGroup H]

private theorem haInFrame {P : Bundle X G} {x : X} {n : ℕ∞} {f u : X → G}
    (hf : P.SmoothFrameAt n f x) :
    P.SmoothBundleMapAt P n u x ↔ SmoothAt n (fun y => (f y)⁻¹ * u y * f y) x := by
  change SmoothAt n (fun y => (P.frame x y)⁻¹ * f y) x at hf
  change SmoothAt n (fun y => (P.frame x y)⁻¹ * u y * P.frame x y) x ↔ _
  constructor
  · intro hu
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using
      (hf.ginv.gmul hu).gmul hf
  · intro hu
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using
      (hf.gmul hu).gmul hf.ginv

private theorem sa_smulLie {x : X} {n : ℕ∞} {a : X → ℝ} {b : X → Lie G}
    (ha : SmoothAt n a x) (hb : SmoothAt n b x) :
    SmoothAt n (fun y => a y • b y) x := by
  have h : SmoothAt n (fun p : ℝ × Lie G => p.1 • p.2) (a x, b x) :=
    SmoothAt.of_contDiff contDiff_smul
  exact h.comp_of_eq (ha.prodMk hb) rfl

public theorem extendGauge [HasSmoothBumps ⊤ X] [LindelofSpace X]
    (ρ : G →G H) {K V : Set X}
    (hK : IsClosed K) (hV : IsOpen V) (hKV : K ⊆ V)
    {P : Bundle X G} {f u : X → G}
    (hf : ∀ x ∈ V, P.SmoothFrameAt ⊤ f x)
    (hu : ∀ x ∈ V, P.SmoothBundleMapAt P 1 u x)
    (hr : ∀ x ∈ V, ρ (u x) = 1)
    (huK : ∀ x ∈ K, u x = 1) :
    ∃ v, P.SmoothBundleMap P 1 v ∧ (∀ x, ρ (v x) = 1) ∧
      (∀ x ∈ K, v =ᶠ[𝓝 x] u) ∧
      (∀ x, (x ∈ V → P.SmoothBundleMapAt P ⊤ u x) → P.SmoothBundleMapAt P ⊤ v x) := by
  have hf' {n : ℕ∞} {x : X} (hx : x ∈ V) : P.SmoothFrameAt n f x :=
    SmoothWithin.of_le (hf x hx) le_top
  let w (x : X) := (f x)⁻¹ * u x * f x
  let l (x : X) := Lie.log G (w x)
  let s := {x ∈ V | SmoothAt ⊤ (Lie.log G) (w x) ∧
    Lie.exp G (l x) = w x ∧ ρ.dLie (l x) = 0}
  have hs : ∀ x ∈ K, s ∈ 𝓝 x := by
    intro x hx
    have hv := hKV hx
    have ht : Tendsto w (𝓝 x) (𝓝 1) := by
      have e : w x = 1 := by simp [w, huK x hx]
      rw [← e]
      have hw : SmoothAt 1 w x := (haInFrame (hf' hv)).mp (hu x hv)
      exact hw.continuousAt
    show ∀ᶠ y in 𝓝 x, y ∈ s
    filter_upwards [hV.mem_nhds hv,
      ht.eventually (Lie.smoothAt_log G).eventually,
      ht.eventually (Lie.exp_log_ee G), ht.eventually ρ.map_log_ee]
      with y hy hylog hyexp hyρ
    refine ⟨hy, hylog, hyexp, hyρ.trans ?_⟩
    have h : ρ (w y) = 1 := by simp [w, hr y hy]
    rw [h, Lie.log_one]
  obtain ⟨a, ha, hsupp, hnear, -⟩ := cutoff ⊤ hK hs
  let d (x : X) := Lie.exp G (a x • l x)
  let v (x : X) := f x * d x * (f x)⁻¹
  have off {x : X} (hx : x ∉ s) : ∀ᶠ y in 𝓝 x, v y = 1 := by
    have hx' : x ∉ tsupport a := fun h => hx (hsupp h)
    have : ∀ᶠ y in 𝓝 x, a y = 0 := notMem_tsupport_iff_eventuallyEq.mp hx'
    filter_upwards [this] with y hy
    simp [v, d, hy]
  have hv {x : X} {n : ℕ∞}
      (hu' : x ∈ V → P.SmoothBundleMapAt P n u x) : P.SmoothBundleMapAt P n v x := by
    by_cases hx : x ∈ s
    · have hw : SmoothAt n w x := (haInFrame (hf' hx.1)).mp (hu' hx.1)
      have hl : SmoothAt n l x := (hx.2.1.of_le le_top).comp hw
      have hd : SmoothAt n d x :=
        ((Lie.smooth_exp G _).of_le le_top).comp (sa_smulLie ((ha x).of_le le_top) hl)
      apply (haInFrame (hf' hx.1)).mpr
      simpa [v, mul_assoc] using hd
    · change SmoothAt n (fun y => (P.frame x y)⁻¹ * v y * P.frame x y) x
      apply SmoothAt.congr_of_eventuallyEq (show SmoothAt n (fun _ : X => (1 : G)) x from smoothAt_const)
      filter_upwards [off hx] with y hy
      simp [hy]
  refine ⟨v, fun x => hv (hu x), ?_, ?_, fun _ => hv⟩
  · intro x
    by_cases hx : x ∈ s
    · have hd : ρ (d x) = 1 := by
        simp [d, ρ.map_exp, hx.2.2.2]
      simp [v, hd]
    · rw [(off hx).self_of_nhds, map_one]
  · intro x hx
    filter_upwards [hs x hx, hnear x hx] with y hy hy'
    have hd : d y = w y := by
      change a y = 1 at hy'
      simpa [d, hy'] using hy.2.2.1
    simp [v, hd, w, mul_assoc]

end Yamabe.Localization.Seam.Patch.SobolevRegularity

end OAI

namespace OAI

/-!
# Stitching interior and collar gauges

First-derivative lemma for `smooth_pair`. Assume a configuration becomes
smooth after gauging near the boundary, and after a global gauge becomes
smooth inside. Both gauges are C¹ and fix the boundary.

Then we can stitch to a global C¹ gauge after which it's smooth everywhere.
-/

set_option autoImplicit false
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Seam.Patch.SobolevRegularity
open Manifolds Monopole Set Filter Topology

venues X E
variable [HasBoundaryCharts X ⊤] {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)]
  {K V : Set X} {u v : X → SpinGaugeGroup} {z : Configuration X}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [HasBoundaryCharts X ⊤] in
/-- On an open set we use ordinary (not Within) gauge action. -/
private theorem compose_on (hv : B.Gauge B 1 v) (hu : B.GaugeOn B 1 u V)
    (hV : IsOpen V) (z : Configuration X) {x : X} (hx : x ∈ V) :
    B.act B u (B.act B v z) x = B.act B (u * v) z x := by
  have b : B.RegularAt 1 x :=
    ((Fact.out : B.Regular ⊤) x).of_le le_top
  exact (Bundle.actWithin_mul (mem_univ _) uniqueDiffOnLeaves_univ b b b
    (hv.smoothBundleMap x) ((hu.smoothBundleMapOn x hx).smoothBundleMapAt (hV.mem_nhds hx)) z).symm

omit [MeasurableSpace X] [BorelSpace X] in
/-- On the interior in the collar, the transition between our gauges
is smooth by regularity of transporters. -/
private theorem overlap (hV : IsOpen V)
    (hu : B.GaugeOn B 1 u V)
    (hu_z : B.SmoothConfigOn ⊤ (B.act B u z) V)
    (hv : B.Gauge B 1 v) {x : X}
    (hv_z : B.SmoothConfigAt ⊤ (B.act B v z) x)
    (hx : x ∈ V) :
    B.SmoothBundleMapAt B ⊤ (u * v⁻¹) x := by
  have hw : B.GaugeOn B 1 (u * v⁻¹) V := hu.mul hv.inv.gaugeOn
  have hx' := hV.mem_nhds hx
  apply Gauge.smooth_transportAt hv_z ((hu_z x hx).smoothConfigAt hx')
    ((hw.smoothBundleMapOn x hx).smoothBundleMapAt hx')
  · filter_upwards [hx'] with y hy using hw.rotationBundle y hy
  filter_upwards [hx'] with y hy
  rw [compose_on hv hw hV z hy, inv_mul_cancel_right]

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [HasBoundaryCharts X ⊤] [Fact (B.Regular ⊤)] in
private theorem smooth_congr (hu_z : B.SmoothConfigOn ⊤ (B.act B u z) V)
    {x : X} (hx : V ∈ 𝓝 x) (e : v =ᶠ[𝓝 x] u) :
    B.SmoothConfigAt ⊤ (B.act B v z) x := by
  apply ((hu_z x (mem_of_mem_nhds hx)).smoothConfigAt hx).congr_of_eventuallyEq
  filter_upwards [eventually_eventually_nhds.mpr e] with y hy
  exact Bundle.actWithin_congr (mem_univ _) (by rwa [nhdsWithin_univ]) rfl

omit [MeasurableSpace X] [BorelSpace X] in
/-- Stitch gauges, cutting off their transition within a collar frame.

K is the boundary (or any closed set, given smoothness off K).
-/
public theorem stitch
    (hK : IsClosed K) (hV : IsOpen V) (hKV : K ⊆ V)
    {f : X → SpinGaugeGroup} (hf : ∀ x ∈ V, B.SmoothFrameAt ⊤ f x)
    (hu : B.GaugeOn B 1 u V)
    (hu_dir : ∀ x ∈ K, u x = 1)
    (hu_z : B.SmoothConfigOn ⊤ (B.act B u z) V)
    (hv : B.Gauge B 1 v)
    (hv_dir : ∀ x ∈ K, v x = 1)
    (hv_z : ∀ x, x ∉ K → B.SmoothConfigAt ⊤ (B.act B v z) x) :
    ∃ g, B.Gauge B 1 g ∧ (∀ x ∈ K, g x = 1) ∧
      B.SmoothConfig ⊤ (B.act B g z) := by
  -- Extend the transition.
  have hw : B.GaugeOn B 1 (u * v⁻¹) V := hu.mul hv.inv.gaugeOn
  have hw_dir (x) (hx : x ∈ K) : (u * v⁻¹) x = 1 := by
    rw [Pi.mul_apply, Pi.inv_apply, hu_dir x hx, hv_dir x hx, mul_inv_cancel]
  obtain ⟨w, hw₁, hw_rot, hw_eq, hw_sm⟩ := extendGauge SpinGaugeGroup.rot hK hV hKV hf
    (fun x hx => (hw.smoothBundleMapOn x hx).smoothBundleMapAt (hV.mem_nhds hx)) hw.rotationBundle hw_dir
  have hw : B.Gauge B 1 w := ⟨hw₁, hw_rot⟩
  -- w * v agrees with u near K.
  have e (x) (hx : x ∈ K) : w * v =ᶠ[𝓝 x] u := by
    filter_upwards [hw_eq x hx] with y hy
    rw [Pi.mul_apply, hy, Pi.mul_apply, Pi.inv_apply, inv_mul_cancel_right]
  refine ⟨w * v, hw.mul hv, ?_, ?_⟩
  · intro x hx
    exact (e x hx).self_of_nhds.trans (hu_dir x hx)
  -- Smoothness follows in gauge w * v.
  intro x
  by_cases hx : x ∈ K
  · exact smooth_congr hu_z (hV.mem_nhds (hKV hx)) (e x hx)
  · have h := hw_sm x (overlap hV hu hu_z hv (hv_z x hx))
    have hb : B.Regular ⊤ := Fact.out
    have hb₁ : B.Regular 1 := hb.of_le le_top
    rw [Bundle.act_mul hb₁ hb₁ hb₁ hv.smoothBundleMap hw₁ z]
    exact (hv_z x hx).act ((hb x).of_le le_top) ((hb x).of_le le_top)
      (h.of_le le_top)

end Yamabe.Localization.Seam.Patch.SobolevRegularity

end OAI
