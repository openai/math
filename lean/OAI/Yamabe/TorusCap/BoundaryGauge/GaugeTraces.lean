module
public import OAI.Yamabe.TorusCap.BoundaryGauge.Representation
public import OAI.Yamabe.TorusCap.BoundaryGauge.TraceOps
public import OAI.Yamabe.Gauge.BoundaryGroup
import OAI.Yamabe.Boundary.TraceRegular

namespace OAI

/-! Convenience lemmas on boundary gauge traces. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
noncomputable section
namespace Yamabe.TorusCap.BoundaryGauge

open Yamabe Manifolds Monopole Gauge
open scoped Yamabe.NormedInstances

local notation "TG'" => GaugeTrace (gaugeOrder + 2)

theorem smooth_gauge (g : TG') : Smooth 1 (g : Tor3 → GaugeGroup) := g.smooth_one

theorem eval_mat (g : TG') : g.matrix.eval = rep ∘ g :=
  funext fun _ => GaugeTrace.eval_mat _ _

theorem eval_mat_inv (g : TG') : (g⁻¹).matrix.eval = fun y => rep ((g y)⁻¹) :=
  eval_mat g⁻¹

theorem smooth_hi (ξ : GaugeOrderTrace GaugeAlgebra) : Smooth 1 ξ.eval := by
  have h : 1+2 < gaugeOrder+2 := by norm_num [gaugeOrder, baseOrder_eq]
  simpa using! (Boundary.Trace.smooth_eval_joint (E := GaugeAlgebra) h).comp
    ((smooth_const (y := ξ)).prodMk (smooth_id (X := Tor3)))

@[expose] def path (ξ : GaugeOrderTrace GaugeAlgebra) (s : ℝ) : TG' := Lie.exp TG' (s • ξ)

theorem smooth_path (ξ : GaugeOrderTrace GaugeAlgebra) : Smooth ⊤ (path ξ) :=
  (Lie.smooth_exp TG').comp (smooth_iff.mpr (contDiff_id.smul contDiff_const))

theorem path_zero (ξ : GaugeOrderTrace GaugeAlgebra) : path ξ 0 = 1 := by simp [path]

theorem path_eval (ξ : GaugeOrderTrace GaugeAlgebra) (s : ℝ) (y : Tor3) :
    path ξ s y = Lie.exp GaugeGroup (s • ξ.eval y) := by
  rw [path, GaugeTrace.exp_apply, Sobolev.Modes.eval_smul, Pi.smul_apply]
  norm_num [gaugeOrder, baseOrder_eq]

theorem path_rep_deriv (ξ : GaugeOrderTrace GaugeAlgebra) (y : Tor3) :
    HasDerivAt (fun s : ℝ => rep (path ξ s y)) (Spinor.act (ξ.eval y)) 0 := by
  simp only [path_eval]
  exact rep_deriv _

end Yamabe.TorusCap.BoundaryGauge

end

end

end OAI
