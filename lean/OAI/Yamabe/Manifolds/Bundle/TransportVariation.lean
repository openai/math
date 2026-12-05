module
public import OAI.Yamabe.Manifolds.Bundle.StripConnection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OAI

/-! Variation of parallel transport. -/

public section

noncomputable section
set_option maxSynthPendingDepth 8

open Set Filter Topology
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Bundle

open Function

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

variable [RegularModel X 3]
  {T F : Type*} [TopologicalSpace T] [Space T] [Model T F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel T 2]
  {P : Bundle X G} {A : Connection X G} {γ : T → ℝ → X}
  {s : Set X} {S : Set T} {I : Set ℝ} {x : T} {a t : ℝ}

theorem SmoothConnectionOn.continuousOn_forcedTransport
    (hA : P.SmoothConnectionOn 2 A s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn 3 s)
    (hγ : SmoothOn 3 (uncurry γ) (S ×ˢ I)) (hm : MapsTo (uncurry γ) (S ×ˢ I) s)
    (hS : UniqueDiffOnLeaves S) (hc : Convex ℝ I) (hI : UniqueDiffOnLeaves I) (ha : a ∈ I)
    (hx : x ∈ S) (v : F) :
    ContinuousOn (P.forcedTransport A s γ S I a x v) I := by
  have h t (ht : t ∈ I) := hA.sliceParallelTransport_deriv hs hP hγ hm hS hc hI ha hx ht v
  have hb : SmoothOn 1 (fun t => P.sliceParallelTransport A γ S a t x v) I := fun t ht => (h t ht).1
  have hu := uniqueDiffOnLeaves_selfModel.mp hI
  exact ((hb.contDiffOn.continuousOn_fderivWithin hu (by simp)).clm_apply
    (continuousOn_const (c := 1))).congr fun t ht => ((h t ht).2.derivWithin (hu t ht)).symm

theorem SmoothConnectionOn.variation_seg
    (hA : P.SmoothConnectionOn 2 A s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn 3 s)
    (hγ : SmoothOn 3 (uncurry γ) (S ×ˢ I)) (hm : MapsTo (uncurry γ) (S ×ˢ I) s)
    (hS : UniqueDiffOnLeaves S) (hc : Convex ℝ I) (hI : UniqueDiffOnLeaves I) (ha : a ∈ I)
    (hx : x ∈ S) (ht : t ∈ I) (v : F) :
    P.sliceParallelTransport A γ S a t x v - Connection.pullWithin (fun p => γ p a) S A x v =
      ∫ r in a..t, P.forcedTransport A s γ S I a x v r := by
  have h r (hr : r ∈ I) := hA.sliceParallelTransport_deriv hs hP hγ hm hS hc hI ha hx hr v
  have hi := hc.ordConnected.uIcc_subset ha ht
  rw [← sliceParallelTransport_self (P := P)]
  refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (f := fun r => P.sliceParallelTransport A γ S a r x v)
    (fun r hr => (h r (hi hr)).1.continuousWithinAt.mono hi) ?_
    ((hA.continuousOn_forcedTransport hs hP hγ hm hS hc hI ha hx v).mono hi).intervalIntegrable).symm
  intro r hr
  exact (((h r (hi (Ioo_subset_Icc_self hr))).2.mono hi).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)).hasDerivWithinAt

/-- Variation of transport. Let `u` be parallelTransport along paths `γ x`, regarded as a
gauge from the initial to the final endpoint pullback bundle. The difference
between connections (compared via `u`) is the time integral of the curvature
transported to the starting fiber (`forcedTransport`). -/
theorem SmoothConnectionOn.variation
    (hA : P.SmoothConnectionOn 2 A s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn 3 s)
    (hγ : SmoothOn 3 (uncurry γ) (S ×ˢ Icc 0 1)) (hm : MapsTo (uncurry γ) (S ×ˢ Icc 0 1) s)
    (hS : UniqueDiffOnLeaves S) (hx : x ∈ S) (v : F) :
    (P.pull (fun p => γ p 1)).gaugeWithin (P.pull (fun p => γ p 0))
        (fun p => P.parallelTransport A (γ p))⁻¹ (Connection.pullWithin (fun p => γ p 1) S A) S x v -
      Connection.pullWithin (fun p => γ p 0) S A x v =
      ∫ t in (0:ℝ)..1, P.forcedTransport A s γ S (Icc 0 1) 0 x v t :=
  hA.variation_seg hs hP hγ hm hS (convex_Icc ..)
    (uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_Icc zero_lt_one))
    (left_mem_Icc.mpr zero_le_one) hx (right_mem_Icc.mpr zero_le_one) v

theorem SmoothConnectionOn.parallelTransport_variation_zero
    (hA : P.SmoothConnectionOn 2 A s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn 3 s)
    (hγ : SmoothOn 3 (uncurry γ) (S ×ˢ Icc 0 1)) (hm : MapsTo (uncurry γ) (S ×ˢ Icc 0 1) s)
    (hS : UniqueDiffOnLeaves S) (hx : x ∈ S) (v : F)
    (hz : ∀ t ∈ Icc (0:ℝ) 1,
        let D := diffWithin (uncurry γ) (S ×ˢ Icc 0 1) (x,t)
        P.curvatureWithin A s (γ x t) ![D (0,1), D (v,0)] = 0) :
    (P.pull (fun p => γ p 1)).gaugeWithin (P.pull (fun p => γ p 0))
      (fun p => P.parallelTransport A (γ p))⁻¹ (Connection.pullWithin (fun p => γ p 1) S A) S x v =
    Connection.pullWithin (fun p => γ p 0) S A x v := by
  rw [← sub_eq_zero, hA.variation hs hP hγ hm hS hx,
      intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have h := hz t ht
  dsimp only at h
  simp [forcedTransport, h]

/-- Variation with fixed start gives the potential in the parallelTransport frame. -/
theorem SmoothConnectionOn.potentialWithin_parallelTransport
    (hA : P.SmoothConnectionOn 2 A s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn 3 s)
    (hγ : SmoothOn 3 (uncurry γ) (S ×ˢ Icc 0 1)) (hm : MapsTo (uncurry γ) (S ×ˢ Icc 0 1) s)
    (hS : UniqueDiffOnLeaves S) (hx : x ∈ S)
    {c : X} (h0 : ∀ p ∈ S, γ p 0 = c) (v : F) :
    (P.pull (fun p => γ p 1)).potentialWithin (fun p => P.parallelTransport A (γ p))
      (Connection.pullWithin (fun p => γ p 1) S A) S x v =
      ∫ t in (0:ℝ)..1, P.forcedTransport A s γ S (Icc 0 1) 0 x v t := by
  have hr : P.frame (γ x 0) (γ x 0) = 1 :=
    (hP _ (@hm (x,0) ⟨hx,left_mem_Icc.mpr zero_le_one⟩)).self
  have hf : Connection.pullWithin (fun p => γ p 0) S A x = 0 := by
    rw [Connection.pullWithin_apply, diffWithin_congr_on hx h0, diffWithin_const]
    exact ContinuousLinearMap.comp_zero _
  rw [← hA.variation hs hP hγ hm hS hx, hf, zero_apply, sub_zero,
      ← potentialWithin_gaugeWithin_at (Q := P.pull (fun p => γ p 0)) hr]
  refine DFunLike.congr_fun (potentialWithin_congr hx ?_ rfl) v
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [Pi.mul_apply, frame_pull, h0 p hp, ← h0 x hx, hr, mul_one]

end Yamabe.Manifolds.Bundle

end

end

end OAI
