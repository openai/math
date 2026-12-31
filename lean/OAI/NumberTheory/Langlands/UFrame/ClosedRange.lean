module

public import OAI.NumberTheory.Langlands.UFrame.Diagonal
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Cauchy

import Mathlib.Topology.Sequences

/-! # Closedness for images realizing ultralimit distances -/

public section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter Topology

theorem closed_range {I : Type*} (U : UFrame I) [U.CI] {X : I → Type*}
    {Y : Type*} [MetricSpace Y] (f : (∀ i, X i) → Y)
    (d : ∀ i, X i → X i → ℝ)
    (lim : ∀ a b, Tendsto (fun i => d i (a i) (b i)) U.f (𝓝 (dist (f a) (f b)))) :
    IsClosed (Set.range f) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hz
  have hc := ht.cauchySeq
  choose x hx using hu
  obtain ⟨y,hy⟩ := U.cauchy_diagonal zero_lt_one d x <| by
    intro ε he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc ε he
    refine ⟨N,fun m hm n hn => (lim _ _).eventually <| gt_mem_nhds ?_⟩
    rw [hx, hx]
    exact hN m hm n hn
  refine ⟨y,tendsto_nhds_unique (Metric.tendsto_atTop.mpr fun ε he => ?_) ht⟩
  obtain ⟨N,hN⟩ := hy _ (half_pos he)
  refine ⟨N,fun m hm => lt_of_le_of_lt ?_ (half_lt_self he)⟩
  rw [← hx]
  exact le_of_tendsto (lim _ _) ((hN m hm).mono fun _ hi => hi.le)

end OAI.NumberTheory.Langlands.UFrame
