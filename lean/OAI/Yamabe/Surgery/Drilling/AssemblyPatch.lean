module

public import OAI.Yamabe.Surgery.Drilling.TubularDomain
public import OAI.Yamabe.Surgery.Drilling.TaperData
public import OAI.Yamabe.Surgery.Drilling.Reference
public import OAI.Yamabe.Localization.GeometricBounds
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.IsGram.Isometry
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.Riemannian.SmoothFamilies
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Surgery.Drilling.TaperSmooth
import OAI.Yamabe.Surgery.Drilling.TaperProfileIdentities

namespace OAI

/-!
# Basic patching

Validity of the drilled family.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Surgery.Drilling.Assembly

open Set Filter Topology
open Manifolds
open scoped Yamabe.NormedInstances
open _root_.OAI.Yamabe.Localization

/-!
## Exceptional-corner patching

The old manifold has a path of fully calibrated geometries, with a cap
chart on which the metric stays fixed (initial flat disk and short torus).
Here we modify this path:
* After t = 1/4, **activate** ordinary equations inside a disk,
  smoothly varying the activation coefficient from 0 to 1.
* After t = 1/2, **taper** that disk up to an extended unit cigar;
  this gives the surgery locus in the final geometry.

This section: raw constructions and hypotheses.
We work in cap coordinates on radius 10 (with the surgery at radius 1),
activation inside radius 8, tapering inside radius 6.
-/

@[expose] public section

venue X E4

open DrillingDomain (disk)

section
variable (X)

/-- The reference path, cap chart and scale parameter. -/
structure PatchData extends DrillingDomain X where
  scale : ℝ
  geometry : ℝ → HybridGeometry X

end

namespace PatchData
open Classical
variable (k : PatchData X)

/-- For patching, only the metric has to match in cap coordinates;
later holonomy estimates use the more detailed calibrated chart. -/
structure Valid (o : Orientation X) : Prop where
  one_le : 1 ≤ k.scale
  good : HybridGeometry.RegularFamily o k.geometry
  pure : ∀ t x, (k.geometry t).σ x = 1
  initial : ∀ t, EqOn (Riemannian.pull k.c (k.geometry t).g)
    (Solder.metric (Taper.flat k.scale)) (disk 10)

def g (t : ℝ) : Riemannian X := (k.geometry t).g

def f (t : ℝ) : Solder AmbientCapPoint E4 := Taper.solder k.scale (yaw t)

/-- Drilled path: retain twisted almost Kähler in the raw data (used only where σ>0,
hence where the metric still agrees with the reference). -/
def out (t : ℝ) : HybridGeometry X where
  g := k.patch k.g k.f t
  kahlerData := (k.geometry t).kahlerData
  σ := k.sigma t

end PatchData
end

/-!
## Smoothness of metric patch and tangent transports

Still at the level of `DrillingDomain`, for general local models.
-/

namespace DrillingDomain.Patchable

private theorem freeze {X F : Type} [TopologicalSpace X] [Space X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : VectorBundle X F) (f : ℝ × X → F) (t : ℝ) (x : X)
    (hf : (P.pull Prod.snd).SmoothSectionAt ⊤ f (1,x)) :
    (P.pull Prod.snd).SmoothSectionAt ⊤ (fun q => f (1,q.2)) (t,x) := by
  exact Bundle.SmoothSectionAt.pull (p := fun q : ℝ × X => (1, q.2)) (y := (t,x)) hf (smoothAt_const.prodMk smoothAt_snd)

venue X E4

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private theorem rf_congr {g h : ℝ → Riemannian X} {t : ℝ} {x : X}
    (hg : Riemannian.MetricFamilyAt ⊤ g t x)
    (he : (fun q : ℝ × X => h q.1 q.2) =ᶠ[𝓝 (t,x)] (fun q => g q.1 q.2)) :
    Riemannian.MetricFamilyAt ⊤ h t x := by
  exact hg.congr_of_eventuallyEq_insert (he.filter_mono nhdsWithin_le_nhds)

variable {k : DrillingDomain X} {g : ℝ → Riemannian X} {θ : ℝ → Solder AmbientCapPoint E4}
variable (p : k.Patchable g θ) {x : X}
include p

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private theorem frame_smooth (t : ℝ) (hx : x ∈ k.zone 10) :
    Solder.RegularFamilyAt 1 ⊤ (k.frame θ) t x := by
  have h := p.frame t (k.back x)
  have b := k.back_localDiffeomorphismAt hx
  exact h.pull (b.smoothAt.of_le le_top) (k.diff_back_inv hx)

omit [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized
    X] in
public theorem smooth :
    Riemannian.MetricFamily ⊤ (k.patch g θ) := by
  intro t x
  rcases k.cover x with hx | hx
  · have h : Riemannian.MetricFamilyAt ⊤ (fun s => (k.frame θ s).metric) t x := by
      exact Solder.RegularFamilyWithin.metric_one (p.frame_smooth t hx)
    refine rf_congr h ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((k.zone_open le_rfl).mem_nhds hx)] with q hq
    exact k.patch_in _ _ _ hq
  · exact rf_congr (p.g_smooth t x) (p.same_nhds t hx)

omit [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized
    X] in
private theorem patch_isGram (t : ℝ) (x : X) : IsGram (k.patch g θ t x) := by
  have h := (p.smooth t x).2
  exact h.self_of_nhdsWithin (mem_insert ..)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
public theorem frame_inv (t : ℝ) (hx : x ∈ k.zone 10) :
    (k.frame θ t x).IsInvertible := by
  have h := (p.frame_smooth t hx).2
  exact h.self_of_nhdsWithin (mem_insert ..)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private theorem frame_iso (t : ℝ) (hx : x ∈ k.zone 10) :
    IsGramIso (k.patch g θ t x) (Gram.std E4) (k.frame θ t x) := by
  refine ⟨p.frame_inv t hx, fun u v => ?_⟩
  rw [k.patch_in _ _ _ hx]
  exact (Gram.pull_apply ..).symm

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private theorem viaFrame_smooth (t : ℝ) (hx : x ∈ k.zone 10) :
    (((tangentBundle X).hom (tangentBundle X)).pull Prod.snd).SmoothSectionAt ⊤
      (fun q : ℝ × X => k.viaFrame θ q.1 q.2) (t,x) := by
  have hf (s : ℝ) : (((tangentBundle X).hom 1).pull Prod.snd).SmoothSectionAt ⊤
      (fun q => k.frame θ q.1 q.2) (s,x) := (p.frame_smooth s hx).1
  have h := freeze _ _ t x (hf 1)
  rw [← Bundle.hom_pull] at hf h ⊢
  exact (h.clm_inverse (p.frame_inv 1 hx)).clm_comp (hf t)

omit [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized
    X] in
private theorem viaGram_smooth (t : ℝ) (x : X) :
    (((tangentBundle X).hom (tangentBundle X)).pull Prod.snd).SmoothSectionAt ⊤
      (fun q : ℝ × X => k.viaGram g θ q.1 q.2) (t,x) := by
  have h := p.smooth t x
  have h1 := p.smooth 1 x
  rw [← Bundle.hom_pull]
  exact h.transport (h1.comp (φ := fun _ => 1) (q := t) smoothAt_const)

omit [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized
    X] in
private theorem viaGram_iso (t : ℝ) (x : X) :
    IsGramIso (k.patch g θ t x) (k.patch g θ 1 x) (k.viaGram g θ t x) := by
  exact (p.patch_isGram t x).transport (p.patch_isGram 1 x)

omit [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized
    X] in
private theorem viaGram_id (t : ℝ) (he : k.patch g θ t x = k.patch g θ 1 x) :
    k.viaGram g θ t x = ContinuousLinearMap.id ℝ E4 := by
  rw [viaGram, he]
  exact (p.patch_isGram 1 x).transport_self

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private theorem viaFrame_id (t : ℝ) (hx : x ∈ k.zone 10)
    (he : k.frame θ t x = k.frame θ 1 x) :
    k.viaFrame θ t x = ContinuousLinearMap.id ℝ E4 := by
  rw [viaFrame, he]
  exact (p.frame_inv 1 hx).inverse_comp_self

section

omit [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized
    X]

public theorem send_iso (t : ℝ) (x : X) :
    IsGramIso (k.patch g θ t x) (k.patch g θ 1 x) (k.send g θ t x) := by
  classical
  by_cases hx : x ∈ k.zone 10
  · rw [k.send_in _ _ _ hx]
    exact (p.frame_iso 1 hx).inverse.comp (p.frame_iso t hx)
  · rw [send, piecewise_eq_of_notMem _ _ _ hx]
    exact p.viaGram_iso t x

public theorem send_one (x : X) :
    k.send g θ 1 x = ContinuousLinearMap.id ℝ E4 := by
  classical
  by_cases hx : x ∈ k.zone 10
  · rw [k.send_in _ _ _ hx]
    exact p.viaFrame_id 1 hx rfl
  · rw [send, piecewise_eq_of_notMem _ _ _ hx]
    exact p.viaGram_id 1 rfl

private theorem send_out (t : ℝ) (hx : x ∉ k.zone 6) :
    k.send g θ t x = k.viaGram g θ t x := by
  classical
  by_cases h : x ∈ k.zone 10
  · have hf := p.frame_fixed t h hx
    rw [k.send_in _ _ _ h, p.viaFrame_id t h hf, p.viaGram_id t]
    rw [k.patch_in _ _ _ h, k.patch_in _ _ _ h]
    unfold Solder.metric
    rw [hf]
  · exact piecewise_eq_of_notMem _ _ _ h

public theorem send_smooth :
    (((tangentBundle X).hom (tangentBundle X)).pull Prod.snd).SmoothSection ⊤
      (fun q : ℝ × X => k.send g θ q.1 q.2) := by
  rintro ⟨t, x⟩
  rcases k.cover x with hx | hx
  · refine (p.viaFrame_smooth t hx).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((k.zone_open le_rfl).mem_nhds hx)] with q hq
    exact k.send_in _ _ _ hq
  · refine (p.viaGram_smooth t x).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually hx] with q hq
    exact p.send_out _ (fun h => hq (k.zone_mono (by norm_num) h))

end

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
public theorem frame_send (t : ℝ) (hx : x ∈ k.zone 10) :
    k.frame θ 1 x ∘L k.send g θ t x = k.frame θ t x := by
  rw [k.send_in _ _ _ hx, viaFrame, ← ContinuousLinearMap.comp_assoc,
      (p.frame_inv 1 hx).self_comp_inverse]
  rfl

end DrillingDomain.Patchable

/-!
## Validity of the patch
-/

open DrillingDomain

venue X E4

namespace PatchData.Valid
variable {k : PatchData X} {o : Orientation X} (v : k.Valid o)
omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private theorem base_ext {b b' : HybridGeometry X} (hg : b.g = b'.g)
    (ha : b.kahlerData = b'.kahlerData)
    (hs : b.σ = b'.σ) : b = b' := by cases b; cases b'; congr

include v

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
public theorem patchable : k.Patchable k.g k.f := by
  have fixed (t : ℝ) (w : AmbientCapPoint) (h : yaw t ≤ 0 ∨ 6 ≤ ‖w.1‖) :
      k.f t w = Taper.flat k.scale w :=
    Taper.solder_start v.one_le h
  exact {
    g_smooth := fun t x => (v.good t x).g
    frame := by
      intro t w
      have h := Taper.solder_fam v.one_le (yaw t) w
      exact Solder.RegularFamilyWithin.comp h (yaw_smooth t)
    agrees := by
      intro t w hw h
      exact (v.initial t hw).trans (by unfold Solder.metric; rw [fixed t w h])
    fixed := fun t w hw => (fixed t w (.inr hw)).trans (fixed _ _ (.inr hw)).symm }

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
public theorem augmented (t : ℝ) :
    Augmented k.c (act t) (yaw t) (Taper.solder k.scale (yaw t)) (k.geometry t) (k.out t) where
  act_mem := act_mem t
  ready := act_ready t
  inside _ := k.sigma_inner t
  outside _ := k.sigma_out t
  ak := rfl
  same _ hx := v.patchable.same t (.inr hx)
  same_of_le h := funext fun _ => v.patchable.same t (.inl h)
  pull _ hw := k.pull_patch k.g k.f t hw

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
public theorem early {t : ℝ} (ht : t ≤ 1/4) :
    k.out t = k.geometry t := by
  have hy : yaw t ≤ 0 := yaw_nonpos (ht.trans (by norm_num))
  apply base_ext
  · exact (v.augmented t).same_of_le hy
  · rfl
  · funext x
    change k.sigma t x = _
    rw [v.pure, sigma, act_zero ht, zero_mul, sub_zero]

omit [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized
    X] in
public theorem regularFamily_out : HybridGeometry.RegularFamily o k.out := by
  intro t x
  refine ⟨v.patchable.smooth t x, k.sigma_joint _, fun hx => ?_⟩
  obtain ⟨θ, α, h⟩ := (v.good t x).almostKahler (by rw [v.pure]; exact zero_lt_one)
  refine ⟨θ, α, h.theta, h.alpha, h.q, ?_⟩
  filter_upwards [v.patchable.same_nhds_pos t hx, h.local_match] with q he hq
  exact { hq with metric := he.trans hq.metric }

end PatchData.Valid

end Yamabe.Surgery.Drilling.Assembly

end

end OAI
