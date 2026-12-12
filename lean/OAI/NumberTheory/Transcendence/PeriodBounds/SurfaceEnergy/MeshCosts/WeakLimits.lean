module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.WeakConvergence
import all OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PoissonExtension
import Mathlib.MeasureTheory.Function.L2Space


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open Metric Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace

public theorem Peak.of_prerequisites : Peak where
  weak {_ _ _ μ} _ l {u} hu {C} h := by
    have k : MemLp (fun _ => C) 2 μ := memLp_const C
    have mem i : MemLp (u i) 2 μ := k.mono' (hu i).aestronglyMeasurable (h i)
    let x i := (mem i).toLp (u i)
    have bound i : ‖x i‖ ≤ ‖k.toLp _‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [h i, (mem i).coeFn_toLp, k.coeFn_toLp] with a h hx hk
      dsimp only [x]
      rw [hx,hk]
      exact h.trans (le_abs_self C)
    obtain ⟨b,_,hb⟩ := ThetaGates.weak_hilbert l (.of_forall bound)
    refine ⟨b,hu,(Lp.memLp b).integrable (by norm_num),fun {s} hs => ?_⟩
    rw [← L2.inner_indicatorConstLp_one hs (measure_ne_top _ _) b, real_inner_comm]
    refine (hb _).congr fun i => ?_
    rw [real_inner_comm, L2.inner_indicatorConstLp_one]
    exact integral_congr_ae (ae_restrict_of_ae (mem i).coeFn_toLp)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
