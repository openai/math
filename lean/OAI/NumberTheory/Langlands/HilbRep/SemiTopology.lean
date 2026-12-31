module

public import OAI.NumberTheory.Langlands.HilbRep.SemiBasic
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Seminorm descriptions of the smooth vector topology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] (π : HilbRep G)

lemma smooth_tendsto_iff {α : Type*} {l : Filter α} {f : α → π.Smooth} {v : π.Smooth} :
    Tendsto f l (𝓝 v) ↔
    ∀ xs, Tendsto (fun t => (π.dρs xs (f t) : π)) l (𝓝 (π.dρs xs v : π)) := by
  rw [(Smooth.isUniformEmbedding_jetTable π).isEmbedding.isInducing.tendsto_nhds_iff,
    tendsto_pi_nhds]
  rfl

lemma smooth_tendsto_zero_iff {α : Type*} {l : Filter α} {f : α → π.Smooth} :
    Tendsto f l (𝓝 0) ↔
    ∀ xs, Tendsto (fun t => (π.dρs xs (f t) : π)) l (𝓝 0) := by
  simp only [smooth_tendsto_iff, map_zero, Smooth.val_zero]

lemma smooth_withSeminorms {ι : Type*} (p : ι → Seminorm ℂ π.Smooth)
    (hc : ∀ i, Continuous (p i))
    (hb : ∀ xs, ∃ (C : ℝ) (i : ι), ∀ v, ‖(π.dρs xs v : π)‖ ≤ C * p i v) :
    WithSeminorms p := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  apply le_antisymm
  · refine le_iInf fun i => tendsto_iff_comap.mp ?_
    simpa only [map_zero] using (hc i).tendsto 0
  · rw [← tendsto_id', π.smooth_tendsto_zero_iff]
    intro xs
    obtain ⟨C, i, hi⟩ := hb xs
    refine squeeze_zero_norm hi ?_
    have h : Tendsto (p i) (⨅ j, comap (p j) (𝓝 0)) (𝓝 0) :=
      tendsto_iff_comap.mpr (iInf_le _ i)
    simpa only [mul_zero] using h.const_mul C

lemma withSeminorms_semi : WithSeminorms π.semi :=
  π.smooth_withSeminorms _ π.continuous_semi fun xs => ⟨_, _, π.norm_dρs_le xs⟩

def jetSemi (xs : List (LieAlg G)) : Seminorm ℂ π.Smooth :=
  (normSeminorm ℂ π).comp (π.sVal.comp (π.dρs xs)).toLinearMap

lemma jetSemi_apply (xs : List (LieAlg G)) (v : π.Smooth) :
    π.jetSemi xs v = ‖(π.dρs xs v : π)‖ := rfl

lemma withSeminorms_jetSemi : WithSeminorms π.jetSemi :=
  π.smooth_withSeminorms _ (fun xs => (π.sVal.continuous.comp (π.dρs xs).continuous).norm)
    (fun xs => ⟨1, xs, by simp [jetSemi_apply]⟩)

instance : FirstCountableTopology π.Smooth :=
  π.withSeminorms_semi.firstCountableTopology

instance : PolynormableSpace ℂ π.Smooth :=
  π.withSeminorms_semi.toPolynormableSpace

instance : LocallyConvexSpace ℝ π.Smooth :=
  π.withSeminorms_semi.toLocallyConvexSpace

lemma exists_le_semi (p : Seminorm ℂ π.Smooth) (hp : Continuous p) :
    ∃ (n : ℕ) (C : ℝ), 0 < C ∧ ∀ v, p v ≤ C * π.semi n v := by
  obtain ⟨s, C, hC, h⟩ := Seminorm.bound_of_continuous π.withSeminorms_semi p hp
  have hsup : s.sup π.semi ≤ π.semi (s.sup id) :=
    Finset.sup_le fun _ hi => π.semi_mono (Finset.le_sup (f := id) hi)
  exact ⟨_, C, NNReal.coe_pos.mpr (pos_of_ne_zero hC), fun v =>
    (h v).trans (mul_le_mul_of_nonneg_left (hsup v) C.coe_nonneg)⟩

lemma exists_norm_le_semi {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (T : π.Smooth →L[ℂ] E) :
    ∃ (n : ℕ) (C : ℝ), 0 < C ∧ ∀ v, ‖T v‖ ≤ C * π.semi n v :=
  π.exists_le_semi ((normSeminorm ℂ E).comp T.toLinearMap) T.continuous.norm

end OAI.NumberTheory.Langlands.HilbRep
