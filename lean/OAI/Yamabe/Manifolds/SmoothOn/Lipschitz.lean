module

public import OAI.Yamabe.Manifolds.Space.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace OAI

/-! # Local Lipschitz regularity of smooth functions -/

namespace Yamabe.Manifolds

open Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}

/-- Unlike for plain `ContDiffWithinAt`, no convexity assumption is needed. -/
public theorem SmoothWithin.exists_lipschitzOnWith {x : E} (hf : SmoothWithin 1 f s x) :
    ∃ K, ∃ t ∈ 𝓝[insert x s] x, LipschitzOnWith K f t := by
  obtain ⟨g, hg, he⟩ := hf.extend (k := 1) le_rfl
  obtain ⟨K, t, ht, hK⟩ := hg.contDiffAt.exists_lipschitzOnWith
  refine ⟨K, t ∩ {y | f y = g y}, inter_mem (mem_nhdsWithin_of_mem_nhds ht) he, ?_⟩
  intro y hy z hz
  rw [show f y = g y from hy.2, show f z = g z from hz.2]
  exact hK hy.1 hz.1

public theorem SmoothOn.locallyLipschitzOn (hf : SmoothOn 1 f s) : LocallyLipschitzOn s f := by
  intro x hx
  obtain ⟨K, t, ht, hK⟩ := (hf x hx).exists_lipschitzOnWith
  rw [insert_eq_of_mem hx] at ht
  exact ⟨K, t, ht, hK⟩

end Yamabe.Manifolds

end OAI
