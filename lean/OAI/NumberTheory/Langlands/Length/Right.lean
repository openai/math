module

public import OAI.NumberTheory.Langlands.Length.Sec
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Right limits

Right derivative through secants; right continuity. Also see the module
on integration for derivative and integral versions.
-/

public section

namespace OAI.NumberTheory.Langlands.Length
open Filter Topology

variable {C : Ac} [Abel C] [Depths C] (ℓ : Length C ℝ) [ℓ.DepthBounded]
variable {s t : ℝ}

theorem tendsto_sec (X : C) (hs : 0 ≤ s) :
    Tendsto (ℓ.sec X s) (𝓝[>] s) (𝓝 (ℓ.profile X s)) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨u, hu, h⟩ := ℓ.exists_sec_gt hs hc
    filter_upwards [Ioc_mem_nhdsGT hu] with t ht
    exact h.trans_le (ℓ.sec_anti_right X hs ht.1 ht.2)
  · intro c hc
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ℓ.sec_le_profile X hs ht).trans_lt hc

theorem tendsto_sec_add (X : C) (hs : 0 ≤ s) :
    Tendsto (fun t => ℓ.sec X s (s + t)) (𝓝[>] 0) (𝓝 (ℓ.profile X s)) := by
  refine (ℓ.tendsto_sec X hs).comp (show Tendsto (fun t => s + t) (𝓝[>] 0) (𝓝[>] s) from ?_)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    have h : Continuous (fun t => s + t) := continuous_const.add continuous_id
    simpa using h.tendsto 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact lt_add_of_pos_right s (show 0 < t from ht)

theorem continuous_h (X : C) : Continuous (ℓ.h X) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have hu : Tendsto (fun t => ℓ.profile X 0 * |t - s|) (𝓝 s) (𝓝 0) := by
    have h : Continuous (fun t => ℓ.profile X 0 * |t - s|) :=
      continuous_const.mul (continuous_id.sub continuous_const).abs
    simpa using h.tendsto s
  have hl := hu.neg
  rw [neg_zero] at hl
  unfold ContinuousAt
  rw [← tendsto_sub_nhds_zero_iff]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun t => (abs_le.mp (ℓ.abs_diff_h_le X t s)).1)
    (fun t => (abs_le.mp (ℓ.abs_diff_h_le X t s)).2)

theorem continuousWithinAt_profile (X : C) (s : ℝ) :
    ContinuousWithinAt (ℓ.profile X) (Set.Ici s) s := by
  apply tendsto_order.2
  constructor
  · intro c hc
    rcases lt_or_ge s 0 with hs|hs
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with t ht
      rwa [ℓ.profile_nonpos_arg X (le_of_lt ht), ← ℓ.profile_nonpos_arg X hs.le]
    obtain ⟨u, hu, h⟩ := ℓ.exists_sec_gt hs hc
    have cont : ContinuousAt (fun t => ℓ.sec X t u) s :=
      (continuousAt_const.sub (ℓ.continuous_h X).continuousAt).div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hu.ne')
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu),
      mem_nhdsWithin_of_mem_nhds (cont (lt_mem_nhds h))] with t ht htu hct
    exact lt_of_lt_of_le hct (ℓ.sec_le_profile X (hs.trans ht) htu)
  · intro c hc
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ℓ.profile_anti X ht).trans_lt hc

end OAI.NumberTheory.Langlands.Length
