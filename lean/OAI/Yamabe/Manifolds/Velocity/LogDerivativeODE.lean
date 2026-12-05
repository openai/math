module

public import OAI.Yamabe.Manifolds.Velocity.VelocityRescaling
public import OAI.Yamabe.Manifolds.Lie.Model
public import OAI.Yamabe.Manifolds.ChartCalculus

namespace OAI

/-!
Local solution of the logarithmic derivative equation. We retain the
smoothness of the solution operator (mapping small continuous data
on the unit interval to the endpoint of the solution). Formulating
this also for segments of arbitrary length, with data small when
scaled by the segment length, lets us directly apply the lemma in
patches.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff unitInterval Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Velocity

open scoped LieCharts
open Lie

variable (G : Type*) [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

structure Solver where
  velocities : Set C(I, Lie G)
  mem_nhds_zero : velocities ∈ 𝓝 0
  endpoint : C(I, Lie G) → G
  smoothAt : SmoothAt ⊤ endpoint 0
  solve (v : ℝ → Lie G) (a b : ℝ) (hv : ContinuousOn v (uIcc a b))
      (hm : stretch v a b ∈ velocities) :
    ∃ g : ℝ → G, Smooth 1 g ∧ g a = 1 ∧
      (a ≠ b → g b = endpoint (stretch v a b)) ∧
      ∀ t ∈ uIcc a b, logDerivative g t 1 = v t

private theorem exp_diff :
    diff (exp G) =
      fun x => fderiv ℝ (fun y => log G ((exp G x)⁻¹ * exp G y)) x := by
  funext x
  rw [diff, diffWithin, leafTargetOn_selfModel, fderivWithin_univ]
  rfl

private theorem origin :
    diff (exp G) 0 = ContinuousLinearMap.id ℝ (Lie G) := by
  rw [exp_diff]
  simp only [exp_zero, inv_one, one_mul]
  have h : (fun x => log G (exp G x)) =ᶠ[𝓝 0] id := log_exp_ee G
  rw [h.fderiv_eq, fderiv_id]

theorem smooth_exp_diff : ContDiff ℝ ∞ (diff (exp G)) := by
  rw [exp_diff]
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have log_ok : SmoothAt ⊤ (log G) ((exp G x)⁻¹ * exp G x) := by
    rw [inv_mul_cancel]
    exact smoothAt_log G
  have hh : Smooth ⊤ (fun p : Lie G × Lie G => (exp G p.1)⁻¹ * exp G p.2) :=
    ((smooth_exp G).comp smooth_fst).ginv.gmul ((smooth_exp G).comp smooth_snd)
  have hc : SmoothAt ⊤ (fun p : Lie G × Lie G => log G ((exp G p.1)⁻¹ * exp G p.2)) (x,x) :=
    SmoothAt.comp log_ok (hh (x,x))
  exact ContDiffAt.fderiv (f := fun x y => log G ((exp G x)⁻¹ * exp G y)) (g := id)
    hc.contDiffAt contDiffAt_id (by simp)

theorem solver_exists : Nonempty (Solver G) := by
  obtain ⟨k, V, hV, hk, hs⟩ := solve_segment (smooth_exp_diff G) (origin G)
  have hk' : SmoothAt ⊤ k 0 :=
    SmoothAt.of_eventually_contDiffAt (mem_of_superset hV (fun z hz => hk z hz))
  refine ⟨⟨V, hV, exp G ∘ k, (smooth_exp G _).comp hk', ?_⟩⟩
  intro v a b hv hm
  obtain ⟨y,hy,hy0,hy1,hdy⟩ := hs v a b hv hm
  have hy' : Smooth 1 y := Smooth.of_contDiff hy
  have he : Smooth 1 (exp G) := (smooth_exp G).of_le le_top
  refine ⟨exp G ∘ y, he.comp hy', by simp [hy0],
    fun h => congrArg (exp G) (hy1 h), ?_⟩
  intro t ht
  rw [logDerivative, diff_comp (he _) (hy' t), diff_selfModel]
  exact hdy t ht

end Yamabe.Manifolds.Velocity

end

end

end OAI
