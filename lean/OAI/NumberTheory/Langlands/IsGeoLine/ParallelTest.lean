module

public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.CAT0Line
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp

/-! # Recognizing parallels by distances alone -/

public section
namespace OAI.NumberTheory.Langlands.IsGeoLine

open _root_.Filter Topology

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X]
    {f : ℝ → X} (hf : IsGeoLine f)
include hf

theorem parallel_test (x : X) :
    GeoParallel f x ↔
      ∀ t, dist x (f t) ^ 2 + dist x (f (-t)) ^ 2 =
        2 * dist x (f 0) ^ 2 + 2 * t ^ 2 * dist (f 1) (f 0) ^ 2 := by
  constructor
  · intro hx t
    have h (u) := hf.dist_slide_sq (hf.parallel 0) hx u
    simp only [hf.slide_line, zero_add, dist_comm _ x] at h
    rw [h t, h (-t)]
    ring
  · intro h
    have ht : Tendsto (fun t => dist x (f 0)^2 / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_nhds_unique ((Tits.tendsto_Q ..).add (Tits.tendsto_Q ..)) (ht.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Tits.Q,Tits.Q,hf.end_ray 0 ht.le,hf.back_ray 0 ht.le,zero_add,zero_sub,
      hf.end_speed,hf.back_speed]
    field_simp
    linarith [h t]

end OAI.NumberTheory.Langlands.IsGeoLine
