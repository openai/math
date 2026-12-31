module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Metric
public import OAI.NumberTheory.Langlands.Tensor.Branching.Page

/-!
# Metric rigidity for branching

Suppose a map from a book into CAT(0) is isometric on
each page, the two copies of boundary points agree,
and axis distances at the center are exact (at equal radius,
on different pages). Then:

* The last condition propagates to axis distances over
  any point of the base, by midpoint comparison.
* Thus all distances are exact: the lower bound follows
  from CAT applied at a midpoint on an axis; the upper
  from quad on a boundary-crossing configuration.
-/

namespace OAI.NumberTheory.Langlands.Tensor.Branching

variable {Z : Type} [MetricSpace Z] [CAT Z]

private theorem midpoint {a a' b b' m n : Z}
    (ha : Between a a' m (1/2)) (hb : Between b b' n (1/2)) :
    dist m n ^ 2 ≤ (dist a b ^ 2 + dist a' b' ^ 2)/2 := by
  have k := CAT.quad a a' b' b
  have h := CAT.sq hb m
  rw [dist_comm n,dist_comm b m,dist_comm b' m] at h
  rw [dist_comm b' b] at k
  linear_combination h + (CAT.sq ha b)/2 + (CAT.sq ha b')/2 +
    k/4 + sq_nonneg (dist a a' - dist b b')/4

variable {X : Type} [PseudoMetricSpace X] (f : X → Bool → ℝ → Z)
    (same : ∀ x y b u v, dist (f x b u) (f y b v) ^ 2 = dist x y ^ 2 + (u-v)^2)
    (boundary : ∀ x b c, f x b 0 = f x c 0)

include same

omit [CAT Z] in
private theorem to_boundary (x b u) : dist (f x b u) (f x b 0) = |u| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  simp [same]

omit [CAT Z] in
private theorem level (x y b u) : dist (f x b u) (f y b u) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [same]

include boundary

private theorem upper (x y b c u v) :
    dist (f x b u) (f y c v) ^ 2 ≤ dist x y ^ 2 + (|u| + |v|)^2 := by
  have h := CAT.quad (f x b u) (f x b 0) (f y c v) (f y c 0)
  have e : dist (f x b 0) (f y c 0) = dist x y := by
    rw [boundary _ b c, level f same]
  rw [e,to_boundary f same,to_boundary f same,
    boundary y c b,boundary x b c,same,same] at h
  linear_combination h - sq_abs u - sq_abs v

variable [Zero X] [MulAction ℝ X]
    (fr : Frame X)
    (axis : ∀ (u v : ℝ), |v| = |u| → dist (f 0 false u) (f 0 true v) = 2*|u|)

include fr axis

private theorem transfer (x : X) (u v : ℝ) (h : |v| = |u|) :
    dist (f x false u) (f x true v) = 2*|u| := by
  let y := (-1:ℝ) • x
  have r : dist x y = 2 * dist x 0 := by
    simpa [y,show (1:ℝ) - -1 = 2 by norm_num] using fr.ray 1 (-1) x
  have l (b t) : Between (f x b t) (f y b t) (f 0 b t) (1/2) := by
    refine ⟨⟨by norm_num,by norm_num⟩,?_,?_⟩
    · rw [level f same,level f same,r]; ring
    · rw [level f same,level f same,r,dist_comm 0,fr.center]
      norm_num; ring
  have m := midpoint (l false u) (l true v)
  rw [axis _ _ h] at m
  have k (x) := upper f same boundary x x false true u v
  simp only [h,dist_self] at k
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  linarith [k x,k y]

private theorem lower (x y : X) (u v : ℝ) :
    dist x y ^ 2 + (|u| + |v|)^2 ≤ dist (f x false u) (f y true v) ^ 2 := by
  obtain ⟨w,hw,ew⟩ : ∃ w : ℝ, |w| = |u| ∧ (w-v)^2 = (|u|-|v|)^2 := by
    rcases le_total 0 v with hv|hv
    · exact ⟨|u|, abs_abs u, by rw [abs_of_nonneg hv]⟩
    · exact ⟨-|u|, by simp, by rw [abs_of_nonpos hv]; ring⟩
  have k := transfer f same boundary fr axis x u w hw
  have b : Between (f x false u) (f x true w) (f x true 0) (1/2) := by
    refine ⟨⟨by norm_num,by norm_num⟩,?_,?_⟩
    · rw [k,boundary x true false,to_boundary f same]; ring
    · rw [k,dist_comm,to_boundary f same,hw]; ring
  have h := CAT.sq b (f y true v)
  rw [same,k,same,ew] at h
  linear_combination 2*h + 2*sq_abs v

public theorem rigidity (x y b c u v) :
    dist (f x b u) (f y c v) = dist (point x b u) (point y c v) := by
  have e (x y u v) :
      dist (f x false u) (f y true v) ^ 2 = dist x y ^ 2 + (|u| + |v|)^2 :=
    (upper f same boundary ..).antisymm (lower f same boundary fr axis ..)
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [box_sq]
  change _ = dist x y ^ 2 + dist (Page.mk b u) (Page.mk c v) ^ 2
  cases b <;> cases c
  · simp [same,Page.dist_eq]
  · simp [e,Page.dist_eq]
  · rw [dist_comm (f _ true _), dist_comm x]
    simp [e,Page.dist_eq, add_comm |u|]
  · simp [same,Page.dist_eq]

end OAI.NumberTheory.Langlands.Tensor.Branching
