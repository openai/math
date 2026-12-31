module

public import OAI.NumberTheory.Langlands.HilbRep.FlowLaw
public import Mathlib.Analysis.Distribution.TestFunction

import OAI.Analysis.Langlands.TestSchwartz
import OAI.Analysis.Langlands.SchwartzComplete
import Mathlib.Analysis.LocallyConvex.Barrelled

/-!
# Trace distribution

Continuity clause of P3 prop:smooth. The trace of a flow with summable
Laplace formula (`SmoothLaw`) defines a distribution. Follows from the
uniform boundedness principle.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open Analysis.Langlands

open Filter Topology TopologicalSpace _root_.MeasureTheory
open scoped Distributions SchwartzMap


/-- The smooth space on fixed compact support is Baire,
via its closed embedding into Schwartz space. -/
private lemma test_baire (K : Compacts ℝ) : BaireSpace 𝓓_{K}(ℝ, ℂ) := by
  have : (uniformity 𝓢(ℝ, ℂ)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  have : IsClosedEmbedding (ContDiffMapSupportedIn.toSchwartzMap :
      𝓓_{K}(ℝ, ℂ) → 𝓢(ℝ, ℂ)) := by
    refine ⟨ContDiffMapSupportedIn.isEmbedding_toSchwartzMap, ?_⟩
    have : IsClosed (⋂ x ∈ (K : Set ℝ)ᶜ, { f : 𝓢(ℝ, ℂ) | f x = 0 }) :=
      isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_eq (continuous_eval_const x) continuous_const
    convert this using 1
    ext f
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g,rfl⟩ x hx; exact g.zero_on_compl' hx
    · intro h; exact ⟨⟨f, f.smooth ⊤, fun x => h x⟩, rfl⟩
  have := this.IsCompletelyMetrizableSpace
  infer_instance

local notation "D" => 𝓓((⊤ : Opens ℝ), ℂ)

private def transform (z : ℂ) : D →L[ℂ] ℂ :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ).flip volume
    (fun x => Complex.exp (z * x))

private lemma transform_apply (z : ℂ) (h : D) :
    transform z h = laplace h z := by
  unfold transform
  rw [TestFunction.integralAgainstBilinCLM_eq_integral]
  · rfl
  exact (Continuous.locallyIntegrable (by fun_prop)).locallyIntegrableOn _


/-- A pointwise sum of distributions is again a distribution. -/
private lemma sum_distribution {ι : Type} (L : ι → D →L[ℂ] ℂ) (T : D → ℂ)
    (h : ∀ f, HasSum (fun i => L i f) (T f)) :
    ∃ M : D →L[ℂ] ℂ, ∀ f, M f = T f := by
  refine ⟨TestFunction.mkCLM ℂ T ?_ ?_ ?_, fun _ => rfl⟩
  · intro f g
    apply (h _).unique
    simp only [map_add]
    exact (h f).add (h g)
  · intro c f
    apply (h _).unique
    simp only [map_smul]
    exact (h f).const_smul c
  intro K hK
  have := test_baire K
  let I : 𝓓_{K}(ℝ, ℂ) →L[ℂ] D := TestFunction.ofSupportedInCLM ℂ hK
  let S (s : Finset ι) := ∑ i ∈ s, (L i).comp I
  have hlim : Tendsto (DFunLike.coe ∘ S) atTop (𝓝 (T ∘ I)) := by
    refine tendsto_pi_nhds.mpr fun f => ?_
    simp only [Function.comp_apply, S, sum_apply,
      ContinuousLinearMap.comp_apply]
    exact h (I f)
  refine hlim.continuous_of_equicontinuous (PolynormableSpace.banach_steinhaus ?_).equicontinuous
  intro f
  rw [NormedSpace.isVonNBounded_iff, isBounded_iff_forall_norm_le]
  refine ⟨∑' i, ‖L i (I f)‖, ?_⟩
  rintro _ ⟨s,rfl⟩
  simp only [S, sum_apply]
  exact (norm_sum_le _ _).trans <|
    (h (I f)).summable.norm.sum_le_tsum s (fun _ _ => norm_nonneg _)


/-- The smooth trace defines a distribution, in each grade. Thus also its
alternating sum (a finite linear combination of distributions). -/
public theorem SmoothLaw.trace_distribution {V : HilbRep (Multiplicative ℝ)}
    {w : ℝ} (hl : V.SmoothLaw w) :
    ∃ T : 𝓓((⊤ : Opens ℝ), ℂ) →L[ℂ] ℂ, ∀ h, T h = Schatten.trace (V.integrate h) := by
  refine sum_distribution
    (fun t => (V.lineDim w t : ℂ) • transform (w - 1/2 + Complex.I * t)) _ ?_
  intro h
  simp only [smul_apply, transform_apply, smul_eq_mul]
  exact hl.trace h.contDiff h.hasCompactSupport

end OAI.NumberTheory.Langlands.HilbRep

