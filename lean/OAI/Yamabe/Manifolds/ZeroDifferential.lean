module
public import OAI.Yamabe.Manifolds.SmoothPaths
import OAI.Yamabe.Manifolds.Constancy
import OAI.Yamabe.Manifolds.ChartCalculus

namespace OAI

/-!
# Maps with zero differential

On half-manifolds a C¹ map with zero differential
is constant on any connected open domain.

On arbitrary domains we only claim constancy along smooth paths.
-/

public section

namespace Yamabe.Manifolds

open Filter Topology Set
open scoped Yamabe.NormedInstances

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X 1]
variable {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel Y 1]

theorem SmoothOn.eq_of_path_of_diffWithin_eq_zero {s : Set X} {f : X → Y}
    (hf : SmoothOn 1 f s)
    (hd : ∀ x ∈ s, diffWithin f s x = 0)
    {γ : ℝ → X} (hγ : Smooth 1 γ) (hm : ∀ t, γ t ∈ s) :
    f (γ 0) = f (γ 1) := by
  have hmaps : MapsTo γ univ s := fun t _ => hm t
  change (f ∘ γ) 0 = (f ∘ γ) 1
  refine diffWithin_zero_const convex_univ (Subset.refl univ) uniqueDiffOnLeaves_univ
    (fun t _ => (hf _ (hm t)).comp (hγ t) hmaps) ?_ trivial trivial
  intro t _
  rw [diffWithin_comp (mem_univ t) uniqueDiffOnLeaves_univ (hf _ (hm t)) (hγ t) hmaps,
    hd _ (hm t), ContinuousLinearMap.zero_comp]

theorem SmoothOn.is_const_of_diffWithin_eq_zero [HasBoundaryCharts X 1]
    {s : Set X} {f : X → Y}
    (hf : SmoothOn 1 f s) (hs : IsOpen s) (hc : IsPreconnected s)
    (hd : ∀ x ∈ s, diffWithin f s x = 0)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  obtain ⟨γ, hγ, rfl, rfl, hm⟩ := exists_smooth_path_in 1 hs hc (fun _ _ => HasBoundaryCharts.chart _) hx hy
  exact hf.eq_of_path_of_diffWithin_eq_zero hd hγ hm

theorem Smooth.is_const_of_diff_eq_zero [HasBoundaryCharts X 1] [PreconnectedSpace X]
    {f : X → Y} (hf : Smooth 1 f) (hd : ∀ x, diff f x = 0)
    (x y : X) : f x = f y :=
  (hf.smoothOn).is_const_of_diffWithin_eq_zero isOpen_univ isPreconnected_univ
    (fun z _ => hd z) trivial trivial

end Yamabe.Manifolds

end

end OAI
