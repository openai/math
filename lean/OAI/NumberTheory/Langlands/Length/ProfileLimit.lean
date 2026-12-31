module

public import OAI.NumberTheory.Langlands.Length.Right
public import Mathlib.Order.Filter.Curry

/-!
# Profiles of pointwise limits

When prefix lengths converge pointwise, profiles converge after taking
the right limit outside the original limiting filter.
-/

public section

namespace OAI.NumberTheory.Langlands.Length
open Filter Topology

variable {I : Type*} {C : I → Ac} [∀ i, Abel (C i)] [∀ i, Depths (C i)]
  {D : Ac} [Abel D] [Depths D]

theorem profile_limit {ℓ : ∀ i, Length (C i) ℝ} {L : Length D ℝ}
    [∀ i, (ℓ i).DepthBounded] [L.DepthBounded]
    {F : Filter I} {X : ∀ i, C i} {Y : D}
    (h : ∀ t, Tendsto (fun i => (ℓ i).h (X i) t) F (𝓝 (L.h Y t)))
    {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun p => (ℓ p.2).profile (X p.2) p.1)
      ((𝓝[>] s).curry F) (𝓝 (L.profile Y s)) := by
  have a (t u : ℝ) : Tendsto (fun i => (ℓ i).sec (X i) t u) F (𝓝 (L.sec Y t u)) :=
    ((h u).sub (h t)).div_const _
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨u, hu, hcu⟩ := L.exists_sec_gt hs hc
    have cont : ContinuousAt (fun t => L.sec Y t u) s :=
      (continuousAt_const.sub (L.continuous_h Y).continuousAt).div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hu.ne')
    rw [eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu),
      mem_nhdsWithin_of_mem_nhds (cont (lt_mem_nhds hcu))] with t ht htu hct
    filter_upwards [a t u (lt_mem_nhds hct)] with i hi
    exact lt_of_lt_of_le hi ((ℓ i).sec_le_profile (X i) (hs.trans (le_of_lt ht)) htu)
  · intro c hc
    rw [eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htc := (L.sec_le_profile Y hs ht).trans_lt hc
    filter_upwards [a s t (gt_mem_nhds htc)] with i hi
    exact ((ℓ i).profile_le_sec (X i) hs ht).trans_lt hi

/-- product NeBot. -/
theorem neBot_curry {A B : Type*} (l : Filter A) (m : Filter B) [l.NeBot] [m.NeBot] :
    (l.curry m).NeBot := by
  refine ⟨fun h => ?_⟩
  have w : ∀ᶠ _ in l.curry m, False := by simp [h]
  rw [eventually_curry_iff] at w
  exact w.exists.choose_spec.exists.choose_spec

theorem profile_limit_min {ℓ : ∀ i, Length (C i) ℝ} {L : Length D ℝ}
    [∀ i, (ℓ i).DepthBounded] [L.DepthBounded]
    {F : Filter I} [F.NeBot] {x y : ∀ i, C i} {X Y : D} {r : I → ℝ} {a : ℝ}
    (hx : ∀ t, Tendsto (fun i => (ℓ i).h (x i) t) F (𝓝 (L.h X t)))
    (hy : ∀ t, Tendsto (fun i => (ℓ i).h (y i) t) F (𝓝 (L.h Y t)))
    (hr : Tendsto r F (𝓝 a))
    (e : ∀ᶠ i in F, ∀ t, (ℓ i).profile (x i) t =
      min ((ℓ i).profile (y i) t) (r i))
    (t : ℝ) :
    L.profile X t = min (L.profile Y t) a := by
  have ht : 0 ≤ max t 0 := le_max_right ..
  have proj : Tendsto Prod.snd ((𝓝[>] max t 0).curry F) F := by
    rw [tendsto_def]
    intro s h
    change ∀ᶠ p in (𝓝[>] max t 0).curry F, p.2 ∈ s
    rw [eventually_curry_iff]
    exact .of_forall fun _ => h
  have := neBot_curry (𝓝[>] max t 0) F
  rw [← L.profile_clamp X, ← L.profile_clamp Y]
  apply tendsto_nhds_unique (profile_limit hx ht)
  refine ((profile_limit hy ht).min (hr.comp proj)).congr' ?_
  filter_upwards [proj.eventually e] with p hp using (hp _).symm

end OAI.NumberTheory.Langlands.Length
