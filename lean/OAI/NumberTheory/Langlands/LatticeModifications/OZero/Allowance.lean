module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Tolerance adjustment across equivalent normalizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open Filter Topology

variable {I : Type*} {u v : I → ℝ} {l : Filter I}

/-- At target price ε in literal units v, enough to have worked to
half that price in nominal units u, and vice versa.
More generally transfer upper bounds with any main term c too;
apply also to negative bounds. -/
theorem allowance (rate : Tendsto (fun i => v i / u i) l (𝓝 1))
    (positive : ∀ᶠ i in l, 0 < u i) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, (c + ε/2) * u i ≤ (c + ε) * v i ∧
      (c + ε/2) * v i ≤ (c + ε) * u i := by
  filter_upwards [positive,
    (rate.const_mul (c + ε)).eventually (lt_mem_nhds (show c + ε/2 < _ by linarith)),
    (rate.const_mul (c + ε/2)).eventually (gt_mem_nhds (show _ < c + ε by linarith))]
    with i hi a b
  change c + ε/2 < (c + ε) * _ at a
  change (c + ε/2) * _ < c + ε at b
  rw [← mul_div_assoc] at a b
  exact ⟨((lt_div_iff₀ hi).mp a).le, ((div_lt_iff₀ hi).mp b).le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
