module

public import OAI.NumberTheory.Langlands.PTensor.Map
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Strong convergence on projective tensor products
-/

public section

open Filter Topology

namespace OAI.NumberTheory.Langlands

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Under an eventual norm bound, the set on which a family of continuous linear maps converges
to a continuous linear map is closed. -/
lemma isClosed_setOf_tendsto_clm {ι : Type*} {l : Filter ι}
    {f : ι → E →L[𝕜] F} (hf : ∃ C, ∀ᶠ i in l, ‖f i‖ ≤ C) (g : E →L[𝕜] F) :
    IsClosed {x | Tendsto (fun i => f i x) l (𝓝 (g x))} := by
  classical
  obtain ⟨C, hC⟩ := hf
  let h i := if ‖f i‖ ≤ C then f i else 0
  have he : Equicontinuous fun i x => h i x := by
    apply ((NormedSpace.equicontinuous_TFAE h).out 6 2).mp
    refine ⟨max C 0, fun i => ?_⟩
    by_cases hi : ‖f i‖ ≤ C
    · simp [h, hi]
    · simp [h, hi]
  have ha (x) : (fun i => f i x) =ᶠ[l] fun i => h i x :=
    hC.mono fun i hi => by simp [h, hi]
  simp_rw [tendsto_congr' (ha _)]
  exact he.isClosed_setOfPred_tendsto g.continuous

namespace PTensor

variable
  {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type*} [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]

lemma tendsto_map {ι : Type*} {l : Filter ι}
    {f : ι → E →L[𝕜] G} {g : ι → F →L[𝕜] H}
    {f₀ : E →L[𝕜] G} {g₀ : F →L[𝕜] H}
    (hf : ∀ x, Tendsto (fun i => f i x) l (𝓝 (f₀ x)))
    (hg : ∀ y, Tendsto (fun i => g i y) l (𝓝 (g₀ y)))
    (hfb : ∃ C, ∀ᶠ i in l, ‖f i‖ ≤ C) (hgb : ∃ D, ∀ᶠ i in l, ‖g i‖ ≤ D)
    (t : E ⊗π[𝕜] F) :
    Tendsto (fun i => map (f i) (g i) t) l (𝓝 (map f₀ g₀ t)) := by
  induction t with
  | closed =>
    apply isClosed_setOf_tendsto_clm
    obtain ⟨C, hC⟩ := hfb
    obtain ⟨D, hD⟩ := hgb
    refine ⟨C * D, (hC.and hD).mono fun i hi => (norm_map_le _ _).trans ?_⟩
    exact mul_le_mul hi.1 hi.2 (norm_nonneg (g i)) ((norm_nonneg (f i)).trans hi.1)
  | tmul x y =>
    simp only [map_tmul]
    have h : Continuous fun p : G × H => p.1 ⊗πₜ[𝕜] p.2 := by fun_prop
    exact h.continuousAt.tendsto.comp ((hf x).prodMk_nhds (hg y))
  | add s t hs ht => simpa only [map_add] using hs.add ht

end PTensor
end OAI.NumberTheory.Langlands
