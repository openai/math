module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Joint continuity with monotonicity in a real argument. -/

public section

namespace OAI.Topology.Langlands

open Filter _root_.Topology

theorem continuous_prod_real_mono {X : Type*} [TopologicalSpace X]
    (f : X → ℝ → ℝ)
    (hl : ∀ t, Continuous fun x => f x t)
    (hr : ∀ x, Continuous (f x))
    (hm : ∀ x, Monotone (f x)) :
    Continuous (fun p : X × ℝ => f p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x,t⟩
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨s, hst, hs⟩ := ((eventually_mem_nhdsWithin (a := t) (s := Set.Iio t)).and
      (((hr x).tendsto t).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds hb))).exists
    filter_upwards [(((hl s).comp continuous_fst).tendsto (x,t)).eventually (lt_mem_nhds hs),
      (continuous_snd.tendsto (x,t)).eventually (lt_mem_nhds hst)] with p hp hps
    exact lt_of_lt_of_le hp (hm _ hps.le)
  · obtain ⟨s, hst, hs⟩ := ((eventually_mem_nhdsWithin (a := t) (s := Set.Ioi t)).and
      (((hr x).tendsto t).mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hb))).exists
    filter_upwards [(((hl s).comp continuous_fst).tendsto (x,t)).eventually (gt_mem_nhds hs),
      (continuous_snd.tendsto (x,t)).eventually (gt_mem_nhds hst)] with p hp hps
    exact lt_of_le_of_lt (hm _ hps.le) hp

end OAI.Topology.Langlands
