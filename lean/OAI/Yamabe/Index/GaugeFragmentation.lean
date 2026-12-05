module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import OAI.Yamabe.Index.ChangeOfFrame
public import OAI.Yamabe.Manifolds.SmoothBumps
import OAI.Yamabe.Manifolds.SmoothGroupHom.CoveringHom
import OAI.Yamabe.Manifolds.Lie.GermExtension

namespace OAI

/-!
# Gauge fragmentation

Reduce positivity under sign characters from arbitrary gauges to gauges
in punctured frames given by lifted gauge-group elements trivial near the
puncture.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Index.GaugeSign
open Manifolds Monopole
open scoped Quaternion Yamabe.NormedInstances

public noncomputable section

open Filter Topology

variable {X : Type} [TopologicalSpace X] [Space X] {B : Bundle X SpinGaugeGroup}

@[expose] def Positive (B : Bundle X SpinGaugeGroup) (u : X → SpinGaugeGroup) : Prop :=
  ∃ hu : B.Gauge B ⊤ u, ∀ χ : SymbolAutomorphisms B →* ℤˣ, χ (gaugeAutomorphism hu) = 1

lemma Positive.mul {u v} (hu : Positive B u) (hv : Positive B v) :
    Positive B (u * v) := by
  obtain ⟨hu, hu'⟩ := hu
  obtain ⟨hv, hv'⟩ := hv
  refine ⟨hu.mul hv, fun χ => ?_⟩
  rw [gaugeAutomorphism_mul hu hv, map_mul, hu', hv', one_mul]

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

private lemma lift_based {z : X} {g : X → GaugeGroup} (hg : Smooth ⊤ g) (he : g =ᶠ[𝓝 z] 1) :
    ∃ t : X → CoveringGaugeGroup, Smooth ⊤ t ∧ t =ᶠ[𝓝 z] 1 ∧ GaugeGroup.proj ∘ t = g := by
  have hp : GaugeGroup.proj.IsCover := .of_smoothCover GaugeGroup.proj_smoothCover
  have gz : GaugeGroup.proj 1 = g z := (map_one _).trans he.self_of_nhds.symm
  obtain ⟨t, ht, hz, hl⟩ : ∃ t : X → CoveringGaugeGroup, Smooth ⊤ t ∧ t z = 1 ∧ ∀ x, GaugeGroup.proj (t x) = g x :=
    ⟨_, hp.lift_ok hg gz⟩
  refine ⟨t, ht, ?_, funext hl⟩
  obtain ⟨s, -, hi, -⟩ := hp.loc
  have ht' : Tendsto t (𝓝 z) (𝓝 1) := hz ▸ (ht z).continuousAt
  filter_upwards [he, ht'.eventually hi] with y hy hi'
  rw [← hi', hl, hy]
  simpa only [Pi.one_apply, map_one] using hi.self_of_nhds

variable [HasSmoothBumps ⊤ X] [T1Space X] [Nontrivial X]

lemma positive_all (hfr : ∀ x : X, ∃ f, B.SmoothFrameOn ⊤ f {x}ᶜ)
    (h : ∀ (z : X) (f : X → SpinGaugeGroup) (t : X → CoveringGaugeGroup), B.SmoothFrameOn ⊤ f {z}ᶜ →
      Smooth ⊤ t → t =ᶠ[𝓝 z] 1 → Positive B (twist f (GaugeGroup.proj ∘ t)))
    {u} (hu : B.Gauge B ⊤ u) :
    Positive B u := by
  have hz (z : X) {v} (hv : B.Gauge B ⊤ v) (he : v =ᶠ[𝓝 z] 1) : Positive B v := by
    obtain ⟨f, hf⟩ := hfr z
    obtain ⟨t, ht, he', hl⟩ := lift_based (smooth_untwist hf hv he) (untwist_ev f he)
    rw [← twist_untwist f hv, ← hl]
    exact h z f t hf ht he'
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  obtain ⟨f, hf⟩ := hfr b
  have hs := compl_singleton_mem_nhds hab
  obtain ⟨g, hg, hga, hgb⟩ := Lie.extend_germ GaugeGroup (smoothAt_untwist (hf.smoothFrameAt hs) hu) hs
  have he : g =ᶠ[𝓝 b] 1 :=
    notMem_mulTSupport_iff_eventuallyEq.mp (fun hb => hgb hb rfl)
  let v := twist f g
  have hv : B.Gauge B ⊤ v := gauge_twist hf hg he
  have ha : v =ᶠ[𝓝 a] u := by
    rw [← twist_untwist f hu]
    filter_upwards [hga] with x hx
    rw [show v = twist f g from rfl, twist_apply, twist_apply, hx]
  have hw : B.Gauge B ⊤ (v⁻¹ * u) := hv.inv.mul hu
  rw [← mul_inv_cancel_left v u]
  refine (hz b hv (twist_ev f he)).mul (hz a hw ?_)
  filter_upwards [ha] with x hx
  simp [hx]

end
end Yamabe.Index.GaugeSign

end OAI
