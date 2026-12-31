module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Recovering a linear functional observed on a subset
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open Filter Topology

variable {I Z W : Type*} {F : Filter I} [F.NeBot]
variable [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

lemma save_span (p : W →ₗ[ℝ] (Z → ℝ)) (x : I → W)
    (h : ∀ z, ∃ a, Tendsto (fun i => p (x i) z) F (𝓝 a)) :
    ∃ y : I → W, (∀ i, p (x i) = p (y i)) ∧ ∃ w, Tendsto y F (𝓝 w) := by
  choose a ha using h
  have l : Tendsto (fun i => p (x i)) F (𝓝 a) := tendsto_pi_nhds.mpr ha
  have b := p.range.closed_of_finiteDimensional.mem_of_tendsto l
    (Eventually.of_forall fun i => ⟨_,rfl⟩)
  obtain ⟨g,hg⟩ := p.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩))
  refine ⟨fun i => g (p.rangeRestrict (x i)),fun i => ?_,g ⟨a,b⟩,
    (g.continuous_of_finiteDimensional.tendsto _).comp (tendsto_subtype_rng.mpr l)⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hg (p.rangeRestrict (x i))).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
