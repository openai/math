module
public import OAI.Yamabe.Monopole.TorusCentralizers
public import OAI.Yamabe.Monopole.TorusLieCoord
public import OAI.Yamabe.Monopole.GaugeGroupLie
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential

namespace OAI

/-!
Exponential coordinates on centralizers.
-/
public section
namespace Yamabe.Monopole
open Manifolds
open scoped Real Topology

theorem Sp1.exp_mem_diag (v : ImaginaryQuaternion) (hv : ‖v‖ < π) :
    Sp1.exp v ∈ Sp1.diag.range ↔ ∀ h, h ≠ 0 → v h = 0 := by
  rw [Sp1.mem_diag_iff]
  by_cases e : v = 0
  · simp [e]
  have hn := norm_pos_iff.mpr e
  have hs := (Real.sin_pos_of_pos_of_lt_pi hn hv).ne'
  rw [Complex.ext_iff, Sp1.b_re, Sp1.b_im, Sp1.coe_exp,
    Quaternion.exp_of_re_eq_zero _ (ImaginaryQuaternion.quat_re _)]
  simp [hs, e, Fin.forall_fin_succ, and_comm]

theorem exp_mem_CenLift (s) (x : GaugeAlgebra) (hx : ‖x‖ < π) :
    Lie.exp CoveringGaugeGroup x ∈ LiftedCentralizer s ↔ x ∈ CentralizerAlgebra s := by
  rw [mem_CenLift, mem_CenLie]
  apply forall_congr'; intro i
  apply forall_congr'; intro _
  rw [CoveringGaugeGroup.pr_exp]
  exact Sp1.exp_mem_diag (GaugeAlgebra.pr i x) ((GaugeAlgebra.norm_pr_le i x).trans_lt hx)

theorem exp_mem_Cen (s) (x : GaugeAlgebra) (hx : ‖x‖ < π) :
    Lie.exp GaugeGroup x ∈ Centralizer s ↔ x ∈ CentralizerAlgebra s :=
  (Centralizer.proj_mem s (Lie.exp CoveringGaugeGroup x)).trans (exp_mem_CenLift s x hx)

theorem eventually_exp_mem_Cen (s) :
    ∀ᶠ x : GaugeAlgebra in 𝓝 0, Lie.exp GaugeGroup x ∈ Centralizer s ↔ x ∈ CentralizerAlgebra s :=
  (Metric.eventually_nhds_iff).mpr
    ⟨π, Real.pi_pos, fun x h => exp_mem_Cen s x (by simpa using h)⟩

theorem exp_lift_lie (t : TorusAngles) :
    Lie.exp CoveringGaugeGroup (TorusAngles.lie t) = DiagonalTorus.lift (fun i => Circle.exp (t i)) := by
  apply CoveringGaugeGroup.ext
  · intro i
    rw [CoveringGaugeGroup.pr_exp, TorusAngles.pr_lie]
    exact (Sp1.diag_exp (t i.castSucc)).symm
  · rw [CoveringGaugeGroup.last_exp, TorusAngles.last_lie]; rfl

theorem TorusAngles.exp_lift (t : TorusAngles) :
    Lie.exp CoveringGaugeGroup ((2*π) • TorusAngles.lie t) = DiagonalTorus.lift t.diag := by
  rw [← map_smul, exp_lift_lie]
  rfl

theorem TorusAngles.exp_lie (t : TorusAngles) :
    Lie.exp GaugeGroup ((2*π) • TorusAngles.lie t) = DiagonalTorus.gauge t.diag :=
  congrArg GaugeGroup.proj0 t.exp_lift

end Yamabe.Monopole

end

end OAI
