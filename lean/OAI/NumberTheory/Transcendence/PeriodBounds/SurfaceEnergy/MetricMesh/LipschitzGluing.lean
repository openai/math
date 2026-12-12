module

public import Mathlib.Analysis.Normed.Affine.Convex
import OAI.NumberTheory.Transcendence.Arcs.Surface.GeometryPaths

/-!
## Patching Lipschitz bounds

Using the interval lemma of Arcs.Surface.Geometry.Paths,
along line segments (cf. also Geometry.Saddle `lip_of_local`).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology
open scoped unitInterval NNReal

variable {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [PseudoMetricSpace Y] {f : E → Y} {s : Set E} {K : ℝ≥0}

lemma lipschitzOnWith_of_pointwise (hs : Convex ℝ s)
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, dist (f x) (f y) ≤ K * dist x y) :
    LipschitzOnWith K f s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  let p : I → E := fun t => AffineMap.lineMap x y (t:ℝ)
  have hp (t) : p t ∈ s := hs.lineMap_mem hx hy t.property
  have local_bound (t) : ∀ᶠ u in 𝓝 t,
      dist (f (p t)) (f (p u)) ≤ K * dist x y * dist t u := by
    have c : Tendsto p (𝓝 t) (𝓝[s] p t) :=
      tendsto_nhdsWithin_iff.mpr ⟨(show Continuous p by unfold p; fun_prop).tendsto _, .of_forall hp⟩
    filter_upwards [c.eventually (h _ (hp t))] with u hu
    refine hu.trans ?_
    rw [show dist (p t) (p u) = dist t u * dist x y from dist_lineMap_lineMap ..,
      mul_comm (dist t u), mul_assoc]
  have both := Arcs.Surface.GeometryProof.patch (f ∘ p) _ local_bound 0 1
  simpa [p,Subtype.dist_eq] using both

lemma lipschitzOnWith_of_pieces {ι : Type*} [Finite ι] (hs : Convex ℝ s)
    (P : ι → Set E) (hP : ∀ i, IsClosed (P i)) (cover : ∀ x ∈ s, ∃ i, x ∈ P i)
    (h : ∀ i, LipschitzOnWith K f (s ∩ P i)) :
    LipschitzOnWith K f s := by
  refine lipschitzOnWith_of_pointwise hs fun x hx => ?_
  have e : ∀ᶠ y in 𝓝[s] x, ∀ i, y ∈ P i → x ∈ P i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hx' : x ∈ P i
    · exact .of_forall fun _ _ => hx'
    · filter_upwards [mem_nhdsWithin_of_mem_nhds ((hP i).isOpen_compl.mem_nhds hx')]
        using fun _ hy hy' => (hy hy').elim
  filter_upwards [e,self_mem_nhdsWithin] with y g hy
  obtain ⟨i,hi⟩ := cover y hy
  exact (h i).dist_le_mul x ⟨hx,g i hi⟩ y ⟨hy,hi⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
