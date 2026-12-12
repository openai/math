module

public import OAI.Yamabe.Localization.CoreSweeps
public import OAI.Yamabe.Localization.HolonomyDef
import OAI.Yamabe.Localization.Holonomy
import OAI.Yamabe.Manifolds.Bundle.TransportLaws
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Holonomy of coordinate loops on the core torus

A smooth homotopy changes a diagonal loop to a concatenation of the two
coordinate loops with the prescribed winding numbers. The transport along
this concatenation is a product of powers in reverse traversal order.
Compactness bounds the cost of the homotopy for sufficiently small curvature.
-/

namespace OAI

set_option maxSynthPendingDepth 8

public noncomputable section

namespace Yamabe.Localization.Holonomy.CoreEstimates

open Set
open Real (smoothTransition)
open Manifolds TorusCap Monopole
open scoped Yamabe.NormedInstances

-- The first and second loops occupy consecutive halves of the time interval.
private def halfIntervalTime (b t : ℝ) : ℝ :=
  smoothTransition (2 * t - b)

private def interpolatedWinding (n : ℕ) (b : ℝ) (u : ℝ × ℝ) : ℝ :=
  n * ((1 - u.1) * u.2 + u.1 * halfIntervalTime b u.2)

/-- A smooth homotopy from the diagonal loop to the concatenation. -/
def coreLoopHomotopy (p : Slope) (u : ℝ × ℝ) : DiskBundle :=
  DiskBundle.core ((interpolatedWinding p.multiplicity 0 u : UnitAddCircle),
    (interpolatedWinding p.index 1 u : UnitAddCircle))

/-- Follow the two coordinate circles in order, omitting the second when its winding is zero. -/
@[expose] def concatenatedCoreLoop (p : Slope) : ℝ → DiskBundle :=
  if p.index = 0 then target p 1 0 else fun t => coreLoopHomotopy p (1, t)

theorem smooth_coreLoopHomotopy (p : Slope) {n} : Smooth n (coreLoopHomotopy p) :=
  let h (k : ℕ) (b : ℝ) : Smooth n (interpolatedWinding k b) :=
    smooth_iff.mpr (by unfold interpolatedWinding halfIntervalTime; fun_prop)
  DiskBundle.smooth_core.comp
    ((smooth_coe_circle.comp (h _ _)).prodMk (smooth_coe_circle.comp (h _ _)))

private theorem halfIntervalTime_second_eq_zero {t : ℝ} (ht : t ≤ 1 / 2) :
    halfIntervalTime 1 t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem halfIntervalTime_first_eq_one {t : ℝ} (ht : 1 / 2 ≤ t) : halfIntervalTime 0 t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem halfIntervalTime_first_zero : halfIntervalTime 0 0 = 0 := by simp [halfIntervalTime]
private theorem halfIntervalTime_second_one : halfIntervalTime 1 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

private theorem natCast_addCircle_eq_zero (m : ℕ) : ((m : ℝ) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨m, by simp⟩

theorem coreLoopHomotopy_closed (p : Slope) (s : ℝ) :
    coreLoopHomotopy p (s, 1) = coreLoopHomotopy p (s, 0) := by
  simp [coreLoopHomotopy, interpolatedWinding,
    halfIntervalTime_second_eq_zero (show (0 : ℝ) ≤ _ by norm_num),
    halfIntervalTime_first_eq_one (show _ ≤ (1 : ℝ) by norm_num),
    halfIntervalTime_first_zero, halfIntervalTime_second_one, natCast_addCircle_eq_zero]

theorem coreLoopHomotopy_zero (p : Slope) :
    (fun t => coreLoopHomotopy p (0, t)) = target p 1 0 := by
  funext t
  simp [coreLoopHomotopy, interpolatedWinding, target]

@[expose] def CoreHomotopyBound (p : Slope) (θ : Solder DiskBundle E4)
    (d : DiskBundle → ℝ) (η : ℝ) : Prop :=
  p.index ≠ 0 → StripCostBound (coreLoopHomotopy p) θ d η

theorem exists_coreHomotopy_threshold (p : Slope) (θ : Solder DiskBundle E4)
    (hc : ContinuousOn (θ.pullWithin (coreLoopHomotopy p) square) square) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (d : DiskBundle → ℝ), (∀ x, d x ≤ δ) → CoreHomotopyBound p θ d η := by
  let speed := θ.pullWithin (coreLoopHomotopy p) square
  have f : ContinuousOn (fun x => ‖speed x (1, 0)‖ * ‖speed x (0, 1)‖) square :=
    (hc.clm_apply continuousOn_const).norm.mul (hc.clm_apply continuousOn_const).norm
  have hk : IsCompact square := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn f
  have hp : 0 < max C 1 := by positivity
  refine ⟨η / max C 1, div_pos hη hp, fun d hd _ x hx => ?_⟩
  have hs : ‖speed x (1, 0)‖ * ‖speed x (0, 1)‖ ≤ max C 1 :=
    (le_trans (Real.le_norm_self _) (hC x hx)).trans (le_max_left ..)
  rw [mul_assoc]
  exact (mul_le_mul (hd _) hs (by positivity) (div_pos hη hp).le).trans_eq
    (div_mul_cancel₀ _ hp.ne')

/-!
## Holonomy along the concatenation
-/

variable {A : DiskBundle → TangentFiber DiskBundle →L[ℝ] GaugeAlgebra}

private lemma transportAlong_smooth
    (hA : (1 : Bundle DiskBundle AdjointGaugeGroup).SmoothConnectionOn 0 A univ)
    {γ : ℝ → DiskBundle} (hγ : Smooth 1 γ) :
    (1 : Bundle DiskBundle GaugeGroup).AdmissiblePath A γ univ :=
  ((co_gau uniqueDiffOnLeaves_univ _).mpr hA).admissiblePath
    uniqueDiffOnLeaves_univ Bundle.regularOn_one hγ.smoothOn (mapsTo_univ ..)

/-- Read transport as a power by reparametrization of an iterated loop. -/
private lemma transport_of_reparametrized_iterate
    (hA : (1 : Bundle DiskBundle AdjointGaugeGroup).SmoothConnectionOn 0 A univ)
    {γ : ℝ → DiskBundle} (hγ : Smooth 1 γ) (hp : Function.Periodic γ 1) (m : ℕ)
    {a b : ℝ} (hab : a ≤ b) {r : ℝ → ℝ} (hr : Smooth 1 r)
    (ha : r a = 0) (hb : r b = 1)
    {β : ℝ → DiskBundle} (he : ∀ t ∈ Icc a b, β t = γ (m * r t)) :
    (1 : Bundle DiskBundle GaugeGroup).parallelTransportAlong A β a b = holonomy A γ ^ m := by
  let δ := γ ∘ (fun t => (m : ℝ) * t)
  have hd : Smooth 1 δ := hγ.comp (smooth_iff.mpr (by fun_prop))
  have eq : EqOn β (δ ∘ r) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun t ht => he t ht
  rw [Bundle.parallelTransportAlong_congr (G := GaugeGroup) (A := A) (B := A) eq (fun _ _ => rfl),
    (transportAlong_smooth hA hd).parallelTransportAlong_comp convex_univ hr.smoothOn
      (mapsTo_univ ..), ha, hb]
  change holonomy A δ = _
  simpa only [δ, Function.comp_def, Int.cast_natCast, zpow_natCast] using
    holonomy_repeat uniqueDiffOnLeaves_univ hA hγ (fun _ => mem_univ _) hp m

theorem holonomy_concatenatedCoreLoop
    (hA : (1 : Bundle DiskBundle AdjointGaugeGroup).SmoothConnectionOn 0 A univ) (p : Slope) :
    holonomy A (concatenatedCoreLoop p) =
      holonomy A (DiskBundle.core ∘ CoreTorus.loopB) ^ p.index *
        holonomy A (DiskBundle.core ∘ CoreTorus.loopA) ^ p.multiplicity := by
  have ha : Function.Periodic (DiskBundle.core ∘ CoreTorus.loopA) 1 :=
    fun t => by simp [CoreTorus.loopA]
  have hb : Function.Periodic (DiskBundle.core ∘ CoreTorus.loopB) 1 :=
    fun t => by simp [CoreTorus.loopB]
  by_cases h : p.index = 0
  · rw [concatenatedCoreLoop, ite_eq_left h, h, pow_zero, one_mul]
    exact transport_of_reparametrized_iterate hA
      (DiskBundle.smooth_core.comp CoreTorus.smooth_loopA) ha p.multiplicity
      zero_le_one smooth_id rfl rfl (fun t _ => by simp [target, h, CoreTorus.loopA])
  rw [concatenatedCoreLoop, ite_eq_right h]
  have hend : Smooth 1 (fun t => coreLoopHomotopy p (1, t)) :=
    (smooth_coreLoopHomotopy p).comp (smooth_const.prodMk smooth_id)
  have hc (i) : Smooth 1 (halfIntervalTime i) :=
    smooth_iff.mpr (by unfold halfIntervalTime; fun_prop)
  refine ((transportAlong_smooth hA hend).parallelTransportAlong_trans convex_univ
    (mem_univ 0) (mem_univ (1 / 2)) (mem_univ 1)).symm.trans (congrArg₂ (· * ·) ?_ ?_)
  · apply transport_of_reparametrized_iterate hA
      (DiskBundle.smooth_core.comp CoreTorus.smooth_loopB) hb p.index
      (by norm_num) (hc 1) (halfIntervalTime_second_eq_zero le_rfl) halfIntervalTime_second_one
    intro t ht
    simp [coreLoopHomotopy, interpolatedWinding, halfIntervalTime_first_eq_one ht.1,
      CoreTorus.loopB, natCast_addCircle_eq_zero]
  · apply transport_of_reparametrized_iterate hA
      (DiskBundle.smooth_core.comp CoreTorus.smooth_loopA) ha p.multiplicity
      (by norm_num) (hc 0) halfIntervalTime_first_zero (halfIntervalTime_first_eq_one le_rfl)
    intro t ht
    simp [coreLoopHomotopy, interpolatedWinding, halfIntervalTime_second_eq_zero ht.2,
      CoreTorus.loopA]

end Yamabe.Localization.Holonomy.CoreEstimates

end

end OAI
