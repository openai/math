module
public import OAI.Yamabe.TorusCap.BoundaryHolonomyLoop
public import OAI.Yamabe.Manifolds.TorusCharts
import OAI.Yamabe.Manifolds.Space.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace OAI

/-! # Straight loop derivative -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public noncomputable section
namespace Yamabe.TorusCap
open Filter Topology Manifolds

variable {n : ℕ∞}

theorem periodic_yLoop (v : Fin 3 → ℤ) (o : Tor3) :
    Function.Periodic (yLoop v o) 1 := by
  intro x
  funext i
  simp [yLoop_apply, add_mul]

theorem smooth_yLoop (v : Fin 3 → ℤ) (o : Tor3) :
    Smooth n (yLoop v o) := by
  rw [smooth_pi]
  intro i
  let f : ℝ → ℝ := fun t => circleLog (o i) + t * v i
  have hf : Smooth n f := smooth_iff.2 <| contDiff_const.add (contDiff_id.mul contDiff_const)
  have eq : (fun t => yLoop v o t i) = (fun x : ℝ => (x : UnitAddCircle)) ∘ f := by
    funext t
    rw [yLoop_apply, Function.comp_apply]
    dsimp only [f]
    rw [AddCircle.coe_add, coe_circleLog]
  rw [eq]
  exact smooth_coe_circle.comp hf

theorem diff_yLoop (v : Fin 3 → ℤ) (o : Tor3) (t r : ℝ) :
    Manifolds.diff (yLoop v o) t r = r • (fun i => (v i : ℝ)) := by
  have h : leafTargetOn t Set.univ = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    exact ⟨x, ⟨⟨rfl, rfl⟩, trivial⟩, rfl⟩
  let v' : Fin 3 → ℝ := fun i => v i
  have eq : coord (yLoop v o t) ∘ yLoop v o =ᶠ[𝓝 t] fun x => (x - t) • v' := by
    have hc : ContinuousAt (fun x => ‖(x - t) • v'‖) t :=
      ((continuous_id.sub continuous_const).smul continuous_const).norm.continuousAt

    filter_upwards [hc.eventually (gt_mem_nhds (a := 1/2) (by simp))] with x hx
    rw [Function.comp_apply, coord_torus, yLoop, yLoop, add_sub_add_left_eq_sub,
        ← torusQuotient_sub, ← sub_smul]
    exact torusLog_torusQuotient hx
  unfold Manifolds.diff diffWithin
  rw [h, fderivWithin_univ]
  change fderiv ℝ (coord (yLoop v o t) ∘ yLoop v o) t r = r • v'
  rw [eq.fderiv_eq]
  have hd : HasDerivAt (fun x => (x - t) • v') v' t := by
    simpa using ((hasDerivAt_id' t).sub_const t).smul_const v'
  rw [hd.hasFDerivAt.fderiv]
  rfl

end Yamabe.TorusCap

end

end OAI
