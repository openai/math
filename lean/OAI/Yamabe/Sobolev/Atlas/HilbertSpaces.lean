module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import OAI.Yamabe.Sobolev.HilbertSections
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

namespace OAI

/-!
Lemmas on compact operators and Hilbert spaces used in the global Sobolev construction.
-/

public section
open Set Filter Topology TopologicalSpace
namespace Yamabe.Sobolev.Atlas

open Yamabe.Sobolev

lemma compact_pointwise {ι : Type*} [Finite ι] {E F : Type*}
    [TopologicalSpace E] [Zero E] [TopologicalSpace F] {f : E → F}
    (h : IsCompactOperator f) :
    IsCompactOperator (fun e : ι → E => fun i => f (e i)) := by
  obtain ⟨K, hK, hn⟩ := h
  refine ⟨_, isCompact_pi_infinite (fun _ => hK), ?_⟩
  change ∀ᶠ e : ι → E in 𝓝 0, ∀ i, f (e i) ∈ K
  refine eventually_all.mpr fun i => ?_
  have ht : Tendsto (fun e : ι → E => e i) (𝓝 0) (𝓝 0) :=
    (continuous_apply i).tendsto 0
  exact ht.eventually (show ∀ᶠ x in 𝓝 0, f x ∈ K from hn)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma compact_of_surjective {Z : Type*} [TopologicalSpace Z] [CompleteSpace E] [CompleteSpace F]
    (s : E →L[ℝ] F) (hs : Function.Surjective s) {f : F → Z}
    (h : IsCompactOperator (f ∘ s)) : IsCompactOperator f := by
  obtain ⟨K, hK, hn⟩ := h
  refine ⟨K, hK, ?_⟩
  rw [← s.map_zero]
  exact (s.isOpenMap hs).nhds_le 0 hn

lemma secondCountableTopology_of_compact_denseRange
    (f : E →L[ℝ] F) (hc : IsCompactOperator f) (hd : DenseRange f) :
    SecondCountableTopology F := by
  suffices SeparableSpace F from UniformSpace.secondCountable_of_separable F
  refine (show Dense (range f) from hd).isSeparable_iff.mp ?_
  rw [← image_univ, ← Metric.iUnion_ball_nat (0 : E), image_iUnion]
  exact isSeparable_iUnion.mpr fun n =>
    (hc.isCompact_closure_image_ball n).isSeparable.mono subset_closure

/-- If the action of Hom on sections is continuous linear for fixed Hom,
it is continuous linear into the operator norm as well. -/
lemma hom_continuous {X : Type*} {p : (X → E) → Prop} {q : (X → F) → Prop}
    {r : (X → E →L[ℝ] F) → Prop} [HasHilbertTopology p] [HasHilbertTopology q] [HasHilbertTopology r]
    (M : HilbertSections r → HilbertSections p →L[ℝ] HilbertSections q)
    (h : ∀ m u x, M m u x = m x (u x)) :
    ∃ L : HilbertSections r →L[ℝ] HilbertSections p →L[ℝ] HilbertSections q, ∀ m, L m = M m := by
  let f : HilbertSections r →ₗ[ℝ] HilbertSections p →L[ℝ] HilbertSections q := {
    toFun := M
    map_add' := fun m n => ContinuousLinearMap.ext fun u => HilbertSections.ext fun x =>
      by simp [h]
    map_smul' := fun c m => ContinuousLinearMap.ext fun u => HilbertSections.ext fun x =>
      by simp [h]
  }
  refine ⟨⟨f, ?_⟩, fun _ => rfl⟩
  apply f.continuous_of_isClosed_graph
  let test (u : HilbertSections p) (x : X) :
      Set (HilbertSections r × (HilbertSections p →L[ℝ] HilbertSections q)) := {z | z.2 u x = z.1 x (u x)}
  have eq : (f.graph : Set _) = ⋂ u, ⋂ x, test u x := by
    ext z
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter,
      test, mem_ofPred_eq]
    change z.2 = M z.1 ↔ _
    constructor
    · intro he u x
      rw [he, h]
    · intro he
      exact ContinuousLinearMap.ext fun u => HilbertSections.ext fun x => (he u x).trans (h _ _ _).symm
  rw [eq]
  refine isClosed_iInter fun u => isClosed_iInter fun x => isClosed_eq ?_ ?_
  · exact (HilbertSections.eval x).continuous.comp (continuous_snd.clm_apply continuous_const)
  · exact ((HilbertSections.eval x).continuous.comp continuous_fst).clm_apply continuous_const

end Yamabe.Sobolev.Atlas

end

end OAI
