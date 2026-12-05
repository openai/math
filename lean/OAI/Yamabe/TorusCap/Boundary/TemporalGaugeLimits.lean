module

public import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeRegular
public import OAI.Yamabe.Manifolds.Bundle.SmoothConvergence
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeWave
import OAI.Yamabe.Monopole.ConfigurationJoin
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.TransportDependence
import OAI.Yamabe.Manifolds.ParameterDomains
import OAI.Yamabe.Manifolds.FiniteProducts

namespace OAI

/-!
# Continuity of temporal size

First we work over an arbitrary parameter space. Parallel transport
depends smoothly on the parameter (i.e., continuously into C⁶ in
space), and size depends continuously on the parameter.
Then apply that result locally in clouds.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

noncomputable section

namespace Yamabe.TorusCap.Boundary.TemporalGauge.Construction

open Manifolds Monopole Collar Set Filter Topology

open Function Bundle

variable {side : Side}

section Family

variable {P : Type} [TopologicalSpace P]

private theorem diff_mk (p : Param P) {x : Cyl} (hx : x ∈ slab side) :
    diffWithin (Prod.mk p) (slab side) x = .id ℝ _ :=
  diffWithin_id hx (ud_slab _)

private theorem cfg_mk (p : Param P) {x : Cyl} (hx : x ∈ slab side)
    (z : Configuration (Param P × Cyl)) :
    Configuration.pullW (Prod.mk p) z (slab side) x = z (p,x) := by
  rw [Configuration.pullW_apply, diff_mk p hx]
  rfl

local notation "S" => Set.prod (univ : Set (Param P)) (slab side)
local notation "B0" => (1 : Bundle (Param P × Cyl) SpinGaugeGroup)

variable {z : Param P → Configuration Cyl}

private theorem ho_uncurry_tempGauge (hz : (B0).SmoothConfigOn 6 (uncurry z) S) :
    (B0).SmoothBundleMapOn B0 6 (uncurry (fun p => tempGauge (z p))) S := by
  have hu : UniqueDiffOnLeaves S := (ud_slab _).param_prod _
  let A := joinConn 0 (Configuration.A (uncurry z : Configuration (Param P × Cyl)))
  have hA : (B0).SmoothConnectionOn 6 A S := by
    refine (smoothConnectionOn_joinConn_iff hu regularOn_one).mpr ⟨?_, hz.A⟩
    rw [rotationBundle_one]
    exact fun _ _ => smoothConnectionWithin_one_zero
  let γ (q : Param P × Cyl) (s : ℝ) := (q.1, line q.2 s)
  have hγ : Smooth (6+1) (uncurry γ) :=
    smooth_id.fst.fst.prodMk (smooth_uncurry_line.comp (smooth_id.fst.snd.prodMk smooth_id.snd))
  have hm : MapsTo (uncurry γ) (S ×ˢ Icc 0 1) S :=
    fun _ h => ⟨h.1.1, mapsTo_line h.1.2 h.2⟩
  have h : (B0).SmoothBundleMapOn B0 6 (fun q => ((B0).parallelTransport A (γ q))⁻¹) S :=
    (hA.smoothBundleMapOn_parallelTransport hu regularOn_one hγ.smoothOn hm).inv
  apply h.congr
  rintro ⟨p,x⟩ ⟨_,hx⟩
  apply congrArg Inv.inv
  change _ = (B0).parallelTransport A (Prod.mk p ∘ line x)
  rw [← parallelTransport_pullWithin (j := Prod.mk p) (ud_slab _) (smoothOn_const.prodMk smoothOn_id)
    (smooth_line _).smoothOn (mapsTo_line hx)]
  apply parallelTransport_congr (fun _ _ => rfl)
  intro t ht
  rw [Connection.pullWithin_apply, diff_mk p (mapsTo_line hx ht)]
  rfl

private theorem xo_uncurry_temp (hz : (B0).SmoothConfigOn 6 (uncurry z) S) :
    (B0).SmoothConfigOn 5 (uncurry (fun p => temp side (z p))) S := by
  have hu : UniqueDiffOnLeaves S := (ud_slab _).param_prod _
  have hg := ho_uncurry_tempGauge hz
  apply ((hz.of_le (by decide : (5 : ℕ∞) ≤ 6)).actWithin hu regularOn_one regularOn_one hg).congr
  rintro ⟨p,x⟩ ⟨hp,hx⟩
  have hm : MapsTo (Prod.mk p) (slab side) S := fun _ h => ⟨hp,h⟩
  rw [← cfg_mk p hx ((B0).actWithin _ _ _ _),
    pullWithin_actWithin (f := Prod.mk p) hx (ud_slab _) hu (smoothWithin_const.prodMk smoothWithin_id) hm
      ((hg _ (hm hx)).of_le (by decide))]
  exact actWithin_congr hx EventuallyEq.rfl (cfg_mk p hx (uncurry z)).symm

private theorem continuous_size {θ : Param P → TorusAngles}
    (hθ : Continuous θ)
    (hz : SmoothOn 6 (uncurry z) S) :
    Continuous (fun p => size side (θ p) (z p)) := by
  have hreg (p : Param P) : P0.SmoothConfigOn 6 (z p) (slab side) :=
    xo_iff_smoothOn.mpr <| hz.comp (smoothOn_const.prodMk smoothOn_id)
      (fun _ hx => ⟨mem_univ _,hx⟩)
  simp_rw [size_eq (hreg _)]
  apply continuous_amplitude (smooth_from_param hθ)
  have hz' : (B0).SmoothConfigOn 6 (uncurry z) S :=
    fun q hq => xwParam_iff.mpr (hz q hq)
  exact fun q hq => xwParam_iff.mp (xo_uncurry_temp hz' q hq)

private theorem continuousAt_size {θ : Param P → TorusAngles} {a : Param P}
    (hθ : Continuous θ)
    (hz : ∀ x ∈ slab side, SmoothWithin 6 (uncurry z) (Prod.snd ⁻¹' slab side) (a,x)) :
    ContinuousAt (fun p => size side (θ p) (z p)) a := by
  let R (p : Param P) (x : Cyl) :=
    x ∈ slab side → SmoothWithin 6 (uncurry z) (Prod.snd ⁻¹' slab side) (p,x)
  have h : ∀ᶠ p in 𝓝 a, ∀ x ∈ slab side, R p x :=
    (isCompactness_slab side).eventually_forall_of_forall_eventually
      (fun x hx => eventually_nhdsWithin_iff.mp (hz x hx).eventually)
  let V : Set (Param P) := {p | ∀ x ∈ slab side, R p x}
  have hV : V ∈ 𝓝 a := h
  let j : Param V → Param P := fun p => p.val.val
  have hj : Continuous j := continuous_subtype_val.comp Param.continuous_val
  have h' : Continuous (fun p : V => size side (θ p) (z p)) := by
    refine (continuous_size (z := z ∘ j) (hθ.comp hj) ?_).comp Param.continuous_mk
    rintro ⟨p,x⟩ ⟨_,hx⟩
    exact (p.val.property x hx hx).comp (f := fun q : Param V × Cyl => (j q.1, q.2))
      (s := univ ×ˢ slab side) (x := (p,x))
      (((smooth_from_param hj).comp smooth_id.fst).prodMk smooth_id.snd).smoothWithin
      (fun _ hy => hy.2)
  exact (continuousOn_iff_continuous_domRestrict.mpr h').continuousAt hV

end Family

public theorem tendsto_size {I : Type} {l : Filter I} {θ : I → TorusAngles} {θ₀ : TorusAngles}
    {z : I → Configuration Cyl} {z₀ : Configuration Cyl}
    (hθ : Tendsto θ l (𝓝 θ₀))
    (hz : P0.ConfigConvergesOn l 6 z z₀ (slab side)) :
    Tendsto (fun i => size side (θ i) (z i)) l (𝓝 (size side θ₀ z₀)) := by
  have h : ContinuousAt (fun p : FilterLimit l =>
      size side (FilterLimit.extend θ θ₀ p) (FilterLimit.extend z z₀ p)) .limitPoint :=
    continuousAt_size (FilterLimit.continuous_extend.mpr hθ)
      (fun x hx => xwParam_iff.mp (hz x hx))
  simpa only [FilterLimit.extend_at, FilterLimit.extend_limitPoint] using FilterLimit.continuousAt_limitPoint.mp h

end Yamabe.TorusCap.Boundary.TemporalGauge.Construction

end

end OAI
