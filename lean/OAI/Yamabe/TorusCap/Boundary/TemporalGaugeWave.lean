module

public import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeData
import OAI.Yamabe.TorusCap.BoundaryTemporalGaugeSliceData
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.ProductModel
import Mathlib.Topology.Order.Compact

namespace OAI

/-!
# Regularity and bounds for wave amplitudes

We measure the size of a wave by pure tangential covariant derivatives.
This includes the undifferentiated wave. The measurement depends
continuously on C⁵ families (and would even on C⁴ families).
The cylinder applications below will use the wave after temporal gauge.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

noncomputable section

namespace Yamabe.TorusCap.Boundary.TemporalGauge.Construction

open Manifolds Monopole Collar Set Filter Topology

variable {n : ℕ∞} {side : Side}

/-! ## Iterated tangential derivatives -/

public theorem covIter_succ (θ : TorusAngles) (i : Fin 3) (k : ℕ) (v : Tor3 → TangentialFiber) :
    covIter θ i (k+1) v = nablaTangentialFiber θ i (covIter θ i k v) :=
  Function.iterate_succ_apply' ..

section

variable {P : Type} [TopologicalSpace P] [Space P]

private theorem smoothOn_covIter {θ : P → TorusAngles} {v : P → Tor3 → TangentialFiber} {s : Set P}
    (i : Fin 3) {k : ℕ}
    (hθ : SmoothOn (n+k) θ s)
    (hv : SmoothOn (n+k) (Function.uncurry v) (s ×ˢ univ)) :
    SmoothOn n (fun p => covIter (θ p.1) i k (v p.1) p.2) (s ×ˢ univ) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.cast_zero, add_zero] at hv
    exact hv
  | succ k ih =>
    rw [Nat.cast_succ, add_comm (k : ℕ∞) 1, ← add_assoc] at hθ hv
    have h := ih hθ hv
    have ht : SmoothOn n (fun p : P × Tor3 => (flatReference (θ p.1)).connection i) (s ×ˢ univ) := by
      have h' : SmoothOn n θ s := hθ.of_le (le_self_add.trans le_self_add)
      simp_rw [← TangentialFiber.connectionComponent_apply]
      exact ((h'.comp smoothOn_id.fst (fun _ hp => hp.1)).clm flatReference).clm (TangentialFiber.connectionComponent i)
    simp_rw [covIter_succ]
    exact (smoothOn_sliceDerivative h i).add ((ht.clm TangentialFiber.adjoint).clm_apply (h.of_le le_self_add))

private theorem smoothOn_test {θ : P → TorusAngles} {z : P → Configuration Cyl}
    (hθ : Smooth 5 θ)
    (hz : SmoothOn 5 (Function.uncurry z) (univ ×ˢ slab side))
    (i : Fin 3) {k : ℕ} (hk : k ≤ 4) :
    SmoothOn 1 (fun p : P × Cyl =>
      covIter (θ p.1) i k (wave (θ p.1) (z p.1) p.2.1) p.2.2)
      (univ ×ˢ slab side) := by
  let s : Set (P × ℝ) := univ ×ˢ times side
  let θ' : P × ℝ → TorusAngles := fun x => θ x.1
  have ht : Smooth 5 θ' := hθ.comp smooth_id.fst
  let v (x : P × ℝ) := wave (θ x.1) (z x.1) x.2
  have hv : SmoothOn 5 (Function.uncurry v) (s ×ˢ univ) := by
    have hx : SmoothOn 5 (fun q : (P × ℝ) × Tor3 =>
        z q.1.1 (q.1.2,q.2)) (s ×ˢ univ) :=
      hz.comp (smoothOn_id.fst.fst.prodMk (smoothOn_id.fst.snd.prodMk smoothOn_id.snd))
        (fun _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩)
    refine (((hx.clm pack.toContinuousLinearMap).clm BoundaryFiber.tanL).sub
      ((ht.comp_smoothOn smoothOn_id.fst).clm flatReference)).congr ?_
    intro x _
    rw [BoundaryFiber.tanL_apply]
    rfl
  have hk' : (1 : ℕ∞) + k ≤ 5 := by exact_mod_cast (by omega : 1+k ≤ 5)
  exact (smoothOn_covIter i ((ht.of_le hk').smoothOn) (hv.of_le hk')).comp
    ((smoothOn_id.fst.prodMk smoothOn_id.snd.fst).prodMk smoothOn_id.snd.snd)
    (fun _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)

end

/-- Test values are C¹ in space if fields are C⁵. -/
private theorem smoothOn_sample {z : Configuration Cyl} (hz : SmoothOn 5 z (slab side))
    (θ : TorusAngles) (i : Fin 3) {k : ℕ} (hk : k ≤ 4) :
    SmoothOn 1 (fun x : Cyl => covIter θ i k (wave θ z x.1) x.2) (slab side) := by
  have h := smoothOn_test (θ := fun _ : ℝ => θ) (z := fun _ => z) smooth_const
    (hz.comp smoothOn_id.snd (fun _ hp => hp.2)) i hk
  exact h.comp (f := fun x => (0,x)) (smoothOn_const.prodMk smoothOn_id) (fun _ hx => ⟨mem_univ _,hx⟩)

public theorem smooth_covIter_wave {z : Configuration Cyl} (hz : SmoothOn 5 z (slab side))
    (θ : TorusAngles) (i : Fin 3) {k : ℕ} (hk : k ≤ 4)
    {s : ℝ} (hs : s ∈ times side) :
    Smooth 1 (covIter θ i k (wave θ z s)) :=
  smoothOn_univ.mp ((smoothOn_sample hz θ i hk).comp (smoothOn_const.prodMk smoothOn_id) (fun _ hy => ⟨hs, hy⟩))

/-! ## Amplitude -/

@[expose] public def amplitude (side : Side) (θ : TorusAngles) (z : Configuration Cyl) : ℝ :=
  ⨆ p : (Fin 3 × Fin 5) × slab side,
    ‖covIter θ p.1.1 (p.1.2 : ℕ) (wave θ z p.2.val.1) p.2.val.2‖

public theorem size_eq {z : Configuration Cyl}
    (hz : (1 : Bundle Cyl SpinGaugeGroup).SmoothConfigOn 6 z (slab side))
    (θ : TorusAngles) :
    size side θ z = amplitude side θ (temp side z) :=
  ite_eq_left hz

public theorem le_amplitude {z : Configuration Cyl} (hz : SmoothOn 5 z (slab side))
    (θ : TorusAngles) (i : Fin 3) {k : ℕ} (hk : k ≤ 4)
    {x : Cyl} (hx : x ∈ slab side) :
    ‖covIter θ i k (wave θ z x.1) x.2‖ ≤ amplitude side θ z := by
  have := isCompact_iff_compactSpace.mp (isCompactness_slab side)
  have h : Continuous (fun p : (Fin 3 × Fin 5) × slab side =>
      ‖covIter θ p.1.1 (p.1.2 : ℕ) (wave θ z p.2.val.1) p.2.val.2‖) := by
    refine continuous_prod_of_discrete_left.mpr fun a => ?_
    exact (smoothOn_sample hz θ a.1 (k := a.2) (by omega)).continuousOn.domRestrict.norm
  exact le_ciSup (isCompact_range h).bddAbove ((i, ⟨k,by omega⟩),⟨x,hx⟩)

public theorem continuous_amplitude {P : Type} [TopologicalSpace P] [Space P]
    {θ : P → TorusAngles} {z : P → Configuration Cyl}
    (hθ : Smooth 5 θ)
    (hz : SmoothOn 5 (Function.uncurry z) (univ ×ˢ slab side)) :
    Continuous (fun p => amplitude side (θ p) (z p)) := by
  have := isCompact_iff_compactSpace.mp (isCompactness_slab side)
  let f (p : P) (q : (Fin 3 × Fin 5) × slab side) :=
    ‖covIter (θ p) q.1.1 (q.1.2 : ℕ) (wave (θ p) (z p) q.2.val.1) q.2.val.2‖
  have hf : Continuous (fun q : (Fin 3 × Fin 5) × P × slab side =>
      f q.2.1 (q.1,q.2.2)) := by
    refine continuous_prod_of_discrete_left.mpr fun a => ?_
    exact ((smoothOn_test hθ hz a.1 (k := a.2) (by omega)).continuousOn.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun q => ⟨mem_univ _,q.2.property⟩)).norm
  have hg : Continuous (Function.uncurry f) :=
    hf.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))
  have h := isCompact_univ.continuous_sSup (f := f) hg
  simp_rw [image_univ] at h
  exact h

private theorem covIter_zero (θ : TorusAngles) (i : Fin 3) (k : ℕ) :
    covIter θ i k (fun _ => 0) = fun _ => 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [covIter_succ, ih]
    funext y
    simp [nablaTangentialFiber, sliceDerivative, diff_const]

public theorem amplitude_zero {θ : TorusAngles} {z : Configuration Cyl}
    (h : ∀ x ∈ slab side, (pack (z x)).tan = flatReference θ) :
    amplitude side θ z = 0 := by
  have w (x : slab side) : wave θ z x.val.1 = fun _ => 0 :=
    funext fun _ => sub_eq_zero.mpr (h _ ⟨x.property.1, mem_univ _⟩)
  have : Nonempty (slab side) := ⟨⟨_,seam_mem_slab side 0⟩⟩
  simp only [amplitude, w, covIter_zero, norm_zero, ciSup_const]

end Yamabe.TorusCap.Boundary.TemporalGauge.Construction

end

end OAI
