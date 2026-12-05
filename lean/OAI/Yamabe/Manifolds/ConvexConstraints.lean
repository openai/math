module

public import OAI.Yamabe.Manifolds.PartitionOfUnity
public import Mathlib.Analysis.Convex.PartitionOfUnity

namespace OAI

/-!
# Locally finite sums, localization and convex constraints
-/

public section

open Filter Set Topology

namespace Yamabe.Manifolds

variable {X E ι : Type*} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ∞} {s : Set X} {x : X}

section
variable {f : ι → X → E}

lemma SmoothWithin.finsum (h : ∀ i, SmoothWithin n (f i) s x)
    (hl : LocallyFinite (fun i => Function.support (f i))) :
    SmoothWithin n (fun y => ∑ᶠ i, f i y) s x := by
  obtain ⟨t, ht⟩ := hl.exists_finset_support x
  have he : (fun y => ∑ᶠ i, f i y) =ᶠ[𝓝 x] fun y => ∑ i ∈ t, f i y :=
    ht.mono fun _ hy => finsum_eq_sum_of_support_subset _ hy
  exact (SmoothWithin.sum (fun i _ => h i)).congr_of_eventuallyEq
    (he.filter_mono nhdsWithin_le_nhds) he.self_of_nhds

lemma SmoothAt.finsum (h : ∀ i, SmoothAt n (f i) x)
    (hl : LocallyFinite (fun i => Function.support (f i))) :
    SmoothAt n (fun y => ∑ᶠ i, f i y) x :=
  SmoothWithin.finsum h hl

lemma SmoothOn.finsum (h : ∀ i, SmoothOn n (f i) s)
    (hl : LocallyFinite (fun i => Function.support (f i))) :
    SmoothOn n (fun y => ∑ᶠ i, f i y) s :=
  fun y hy => SmoothWithin.finsum (fun i => h i y hy) hl

lemma Smooth.finsum (h : ∀ i, Smooth n (f i))
    (hl : LocallyFinite (fun i => Function.support (f i))) :
    Smooth n (fun y => ∑ᶠ i, f i y) :=
  fun y => SmoothAt.finsum (fun i => h i y) hl

end

lemma Smooth.smul_of_tsupport {a : X → ℝ} {f : X → E}
    (ha : Smooth n a) (hf : ∀ x ∈ tsupport a, SmoothAt n f x) :
    Smooth n (fun x => a x • f x) := by
  intro x
  by_cases hx : x ∈ tsupport a
  · exact (ha x).smul (hf x hx)
  · have hz : (fun y => a y • f y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      rw [hy, Pi.zero_apply, zero_smul]
    exact smoothAt_const.congr_of_eventuallyEq hz

lemma smooth_finsum_partitionOfUnity_smul {f : ι → X → E} {p : PartitionOfUnity ι X s}
    (hp : ∀ i, Smooth n (p i))
    (hf : ∀ i x, x ∈ tsupport (p i) → SmoothAt n (f i) x) :
    Smooth n (fun x => ∑ᶠ i, p i x • f i x) :=
  Smooth.finsum (fun i => (hp i).smul_of_tsupport (hf i))
    (p.locallyFinite.subset (fun _ => Function.support_smul_subset_left _ _))

variable [HasSmoothBumps n X]

lemma SmoothAt.cutoff_extension {f : X → E} (hf : SmoothAt n f x) :
    ∃ g, Smooth n g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨a, ha, has, hax, -⟩ := HasSmoothBumps.bump (n := n) hf.eventually
  refine ⟨_, ha.smul_of_tsupport (f := f) (fun _ hy => has hy), ?_⟩
  filter_upwards [hax] with y hy
  rw [hy, one_smul]

variable [LindelofSpace X]

lemma exists_smooth_mem_convex {c : X → Set E} (hc : ∀ x, Convex ℝ (c x))
    (h : ∀ x, ∃ f, SmoothAt n f x ∧ ∀ᶠ y in 𝓝 x, f y ∈ c y) :
    ∃ f, Smooth n f ∧ ∀ y, f y ∈ c y := by
  choose f hf hm using h
  obtain ⟨p, hp, hsub⟩ := partitionOfUnity n
    (fun x => {y | SmoothAt n (f x) y ∧ f x y ∈ c y})
    (fun x => ⟨x, (hf x).eventually.and (hm x)⟩)
  refine ⟨_, smooth_finsum_partitionOfUnity_smul (f := f) hp (fun i _ hx => (hsub i hx).1), ?_⟩
  intro y
  exact p.finsum_smul_mem_convex (mem_univ y)
    (fun i hi => (hsub i (subset_closure hi)).2) (hc y)

lemma exists_smooth_mem_convex_on {c : X → Set E} (hs : IsClosed s)
    (hc : ∀ x ∈ s, Convex ℝ (c x))
    (h : ∀ x ∈ s, ∃ f, SmoothAt n f x ∧ ∀ᶠ y in 𝓝[s] x, f y ∈ c y) :
    ∃ f, Smooth n f ∧ ∀ y ∈ s, f y ∈ c y := by
  apply exists_smooth_mem_convex (c := fun y => {z | y ∈ s → z ∈ c y})
  · intro y
    by_cases hy : y ∈ s
    · simpa [hy] using hc y hy
    · simpa [hy] using (convex_univ : Convex ℝ (univ : Set E))
  · intro x
    by_cases hx : x ∈ s
    · obtain ⟨f, hf, he⟩ := h x hx
      exact ⟨f, hf, eventually_nhdsWithin_iff.mp he⟩
    · exact ⟨fun _ => 0, smoothAt_const, mem_of_superset (hs.isOpen_compl.mem_nhds hx)
        (fun _ hy hy' => (hy hy').elim)⟩

lemma extend_smooth_of_local {f : X → E} (hs : IsClosed s)
    (h : ∀ x ∈ s, ∃ g, SmoothAt n g x ∧ g =ᶠ[𝓝[s] x] f) :
    ∃ g, Smooth n g ∧ EqOn g f s := by
  obtain ⟨g, hg, he⟩ := exists_smooth_mem_convex_on hs
    (c := fun y => {f y}) (fun _ _ => convex_singleton _) h
  exact ⟨g, hg, fun y hy => he y hy⟩

variable (n)

/-- Approximate a continuous map on a closed set by a smooth map there
(and on the whole space). Control by a graph neighborhood. -/
lemma approx_smooth_vector {f : X → E} (hs : IsClosed s) (hf : ContinuousOn f s)
    {R : Set (X × E)} (hR : ∀ x ∈ s, R ∈ 𝓝 (x, f x)) :
    ∃ g, Smooth n g ∧ ∀ x ∈ s, ∀ z ∈ segment ℝ (f x) (g x), (x, z) ∈ R := by
  let c (x : X) := {e | ∀ z : E, dist z (f x) ≤ dist e (f x) → (x, z) ∈ R}
  have hc (x : X) : Convex ℝ (c x) := by
    intro a ha b hb t u ht hu htu z hz
    rcases le_total (dist a (f x)) (dist b (f x)) with h|h
    · apply hb z
      apply hz.trans
      exact (convex_closedBall (f x) (dist b (f x)))
        (Metric.mem_closedBall.mpr h) (Metric.mem_closedBall.mpr le_rfl) ht hu htu
    · apply ha z
      apply hz.trans
      exact (convex_closedBall (f x) (dist a (f x)))
        (Metric.mem_closedBall.mpr le_rfl) (Metric.mem_closedBall.mpr h) ht hu htu
  have loc (x : X) (hx : x ∈ s) : ∀ᶠ y in 𝓝[s] x, f x ∈ c y := by
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp (hR x hx)
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hv
    filter_upwards [mem_nhdsWithin_of_mem_nhds hu,
      hf x hx (Metric.ball_mem_nhds _ (half_pos hr))] with y hy hy'
    intro z hz
    apply huv
    refine ⟨hy, hr' ?_⟩
    change dist (f y) (f x) < r / 2 at hy'
    exact Metric.mem_ball.mpr <| calc
      dist z (f x) ≤ dist z (f y) + dist (f y) (f x) := dist_triangle ..
      _ < r := by linarith [dist_comm (f x) (f y)]
  obtain ⟨g, hg, hm⟩ := exists_smooth_mem_convex_on (n := n) hs (fun x _ => hc x)
    (fun x hx => ⟨fun _ => f x, smoothAt_const, loc x hx⟩)
  refine ⟨g, hg, ?_⟩
  intro x hx z hz
  exact hm x hx z (show z ∈ Metric.closedBall (f x) (dist (g x) (f x)) from
    (convex_closedBall _ _).segment_subset
      (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr le_rfl) hz)

end Yamabe.Manifolds

end

end OAI
