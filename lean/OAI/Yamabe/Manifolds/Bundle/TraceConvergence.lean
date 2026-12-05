module

public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Bundle.SmoothConvergence
public import OAI.Yamabe.TorusCap.Boundary.CollarCutDefinitions
public import OAI.Yamabe.TorusCap.BoundaryFieldTrace
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.TorusFlat
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Boundary.TraceComposition
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.Bundle.CollarConvergence

namespace OAI

/-! Traces of smoothly converging configurations -/

public section

set_option autoImplicit false

namespace Yamabe.Manifolds.Bundle

open Monopole Filter Set Topology TorusCap TorusCap.Boundary.Collar

open Yamabe.Boundary Yamabe.Gauge

venues X E
variable {I : Type} {l : Filter I}
variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup}
  {V : Set X} {z : I → Configuration X} {z₀ : Configuration X}
variable {w : I → Configuration Cyl} {w₀ : Configuration Cyl} {s : Set Cyl}

theorem ConfigConvergesOn.trace_cyl (h : (1 : Bundle Cyl SpinGaugeGroup).ConfigConvergesOn l ⊤ w w₀ s)
    (_hs : UniqueDiffOnLeaves s) (hseam : ∀ y, (0,y) ∈ s) :
    ∃ (v : I → TangentialTrace) (v₀ : TangentialTrace), Tendsto v l (𝓝 v₀) ∧
      ⇑v₀ = (fun y => (pack (w₀ (0,y))).tan) ∧
      ∀ᶠ i in l, ⇑(v i) = (fun y => (pack (w i (0,y))).tan) := by
  let f (p : FilterLimit l) (y : Tor3) := BoundaryFiber.tanL (pack (FilterLimit.extend w w₀ p (0,y)))
  have hp : TraceFamilyWithin ⊤ (gaugeOrder+1) f univ .limitPoint := by
    apply TraceFamilyWithin.of_joint
    intro y
    have hxw : (1 : Bundle (FilterLimit l × Cyl) SpinGaugeGroup).SmoothConfigWithin ⊤ (FilterLimit.extend₂ w w₀)
        (Prod.snd ⁻¹' s) (.limitPoint,(0,y)) := h _ (hseam y)
    have hw := (smoothConfigWithin_one_iff (tangentBundle_flat _)).mp hxw
    let r (p : FilterLimit l × Tor3) := (p.1,(0 : ℝ),p.2)
    have hr : SmoothWithin ⊤ r (insert .limitPoint univ ×ˢ univ) (.limitPoint,y) :=
      smoothWithin_fst.prodMk (smoothWithin_const.prodMk smoothWithin_snd)
    have hh := hw.comp_of_eq hr (fun _ _ => hseam _) rfl
    exact without_expected_type
      ((hh.clm pack.toContinuousLinearMap).clm BoundaryFiber.tanL).of_le le_top
  obtain ⟨a, ha, he⟩ := hp
  have ht := FilterLimit.continuousAt_limitPoint.mp
    ((ha.smoothAt univ_mem).clm TangentialTrace.coeTrace.symm.toContinuousLinearMap).continuousAt
  rw [insert_eq_of_mem (mem_univ _), nhdsWithin_univ, FilterLimit.eventually_limitPoint] at he
  refine ⟨fun i => TangentialTrace.coeTrace.symm (a (.at i)), TangentialTrace.coeTrace.symm (a .limitPoint), ht, ?_, ?_⟩
  · funext y
    rw [TangentialTrace.coeTrace_symm_apply, he.1]
    simp [f]
  · filter_upwards [he.2] with i hi
    funext y
    rw [TangentialTrace.coeTrace_symm_apply, hi]
    simp [f]

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] in
theorem ConfigConvergesOn.trace (h : B.bundle.ConfigConvergesOn l ⊤ z z₀ V)
    (ht : t.Regular) (hB : B.Compatible t) (hV : IsOpen V) (hseam : t.seam ⊆ V) :
    ∃ (v : I → TangentialTrace) (v₀ : TangentialTrace), Tendsto v l (𝓝 v₀) ∧
      ⇑v₀ = configurationPointwiseTrace t B z₀ ∧ ∀ᶠ i in l, ⇑(v i) = configurationPointwiseTrace t B (z i) := by
  have hu : UniqueDiffOnLeaves (t.domain ∩ t.embedding ⁻¹' V) := t.uniqueDiffOnLeaves_domain.mono_of_mem fun x hx =>
    ⟨hx.1, inter_mem self_mem_nhdsWithin
      ((ht.smoothOn x hx.1).continuousWithinAt.tendsto (hV.mem_nhds hx.2))⟩
  have hc := h.cutConfig ht hB (uniqueDiffOnLeaves_of_isOpen hV) hu inter_subset_left (fun _ hx => hx.2)
  exact without_expected_type ConfigConvergesOn.trace_cyl hc hu (fun y => ⟨t.centralSlice_domain y, hseam ⟨y,rfl⟩⟩)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] in
theorem ConfigConvergesOn.tendsto_trace (h : B.bundle.ConfigConvergesOn l ⊤ z z₀ V)
    (ht : t.Regular) (hB : B.Compatible t) (hV : IsOpen V) (hseam : t.seam ⊆ V)
    {v : I → TangentialTrace} {v₀ : TangentialTrace}
    (hv : ∀ᶠ i in l, ⇑(v i) = configurationPointwiseTrace t B (z i))
    (hv₀ : ⇑v₀ = configurationPointwiseTrace t B z₀) :
    Tendsto v l (𝓝 v₀) := by
  obtain ⟨u,u₀,hu,hu₀,heu⟩ := ConfigConvergesOn.trace h ht hB hV hseam
  rw [show v₀ = u₀ from TangentialTrace.ext (congrFun (hv₀.trans hu₀.symm))]
  refine hu.congr' ?_
  filter_upwards [heu,hv] with i hi hi'
  exact TangentialTrace.ext (congrFun (hi.trans hi'.symm))

end Yamabe.Manifolds.Bundle

end
end OAI
