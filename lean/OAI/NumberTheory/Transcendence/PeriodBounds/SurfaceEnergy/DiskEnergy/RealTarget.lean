module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.ScalarReciprocity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.PureTargets
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Busemann

/-!
# Real line

From parallelism (PeriodRelations), the boundary fees also exist (with
the full package of properties) for the real target. It suffices
to have one pure target with an embedded line.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

theorem wMap_line {X : Type*} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
    (l : Line X) : WMap l.path where
  continuous := l.continuous
  map t v h := by
    rw [l.shift_wCenter (u := .const _ (l 0)) (fun _ => l.mem_parallel _) t.continuous
      (fun z => by simp [← h])]
    simp [real_wCenter]

theorem Fresh.of_prerequisites [MeromorphicJets.ImmersionExistence] [WeakCalculus.ScalarEnergyLaws] [WeakCalculus.Scalar]
    [Spring.{0,1}] (h : JetCost.IsometricLine) : Fresh where
  pure := by
    obtain ⟨X,_,_,_,_,_,_,f,hf⟩ := h
    have w : WMap f := wMap_line (X := X) ⟨f,1,by simp [hf.dist_eq]⟩
    exact Spring.pure w zero_lt_one (by simp [hf.dist_eq])
  scalar hp := hp.wheel

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
