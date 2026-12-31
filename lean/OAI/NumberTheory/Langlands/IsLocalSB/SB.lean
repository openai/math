module

public import OAI.NumberTheory.Langlands.LocalSB
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Local SB: basic operations and integrability
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped SchwartzMap NNReal ENNReal

namespace OAI.NumberTheory.Langlands

namespace IsLocalSB

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] {f g : G → ℂ}

protected theorem zero : IsLocalSB (0 : G → ℂ) :=
  Or.inl ⟨.const _, HasCompactSupport.zero⟩

private theorem add_aux (hg : IsLocalSB g) {n : ℕ} (e : G ≃ₜ+ (Fin n → ℝ))
    (φ : 𝓢(Fin n → ℝ, ℂ)) : IsLocalSB (φ ∘ e + g) := by
  apply (comp_iff e.symm).mp
  obtain ⟨ψ, hψ⟩ := isLocalSB_iff_of_real.mp (hg.comp e.symm)
  refine isLocalSB_iff_of_real.mpr ⟨φ + ψ, ?_⟩
  ext x
  simp [hψ]

theorem add (hf : IsLocalSB f) (hg : IsLocalSB g) : IsLocalSB (f + g) := by
  rcases hf with hf | ⟨_, e, φ, rfl⟩
  · rcases hg with hg | ⟨_, e, φ, rfl⟩
    · exact .inl ⟨hf.1.add hg.1, hf.2.add hg.2⟩
    · rw [add_comm]; exact add_aux (.inl hf) e φ
  · exact add_aux hg e φ

theorem smul (hf : IsLocalSB f) (c : ℂ) : IsLocalSB (c • f) := by
  rcases hf with hf | ⟨n, e, φ, rfl⟩
  · exact .inl ⟨(IsLocallyConstant.const c).mul hf.1,
      hf.2.mul_left (f := fun _ => c)⟩
  · exact .inr ⟨n, e, c • φ, rfl⟩

theorem neg (hf : IsLocalSB f) : IsLocalSB (-f) := by
  simpa using hf.smul (-1)

theorem sub (hf : IsLocalSB f) (hg : IsLocalSB g) : IsLocalSB (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sum {ι : Type*} {p : ι → G → ℂ} {s : Finset ι}
    (hp : ∀ i ∈ s, IsLocalSB (p i)) : IsLocalSB (∑ i ∈ s, p i) :=
  Finset.sum_induction _ _ (fun _ _ => add) IsLocalSB.zero hp

variable [IsTopologicalAddGroup G]

theorem comp_sub (hf : IsLocalSB f) (y : G) : IsLocalSB (fun x => f (x - y)) := by
  rcases hf with hf | ⟨n, e, φ, rfl⟩
  · exact .inl ⟨hf.1.comp_continuous (continuous_id.sub continuous_const),
      hf.2.comp_homeomorph (Homeomorph.subRight y)⟩
  · exact .inr ⟨n, e, SchwartzMap.compSubConstCLM ℝ (e y) φ, funext fun x => by
      dsimp; rw [map_sub]⟩

theorem integrable [MeasurableSpace G] [BorelSpace G] (hf : IsLocalSB f)
    {μ : Measure G} [μ.IsAddHaarMeasure] : Integrable f μ := by
  rcases hf with hf | ⟨n, e, φ, rfl⟩
  · exact hf.1.continuous.integrable_of_hasCompactSupport hf.2
  · have : (μ.map e).IsAddHaarMeasure :=
      Measure.isAddHaarMeasure_map μ e.toAddEquiv.toAddMonoidHom e.continuous e.surjective
        e.toHomeomorph.map_cocompact.le
    exact (integrable_map_measure φ.continuous.aestronglyMeasurable
      e.continuous.aemeasurable).mp φ.integrable

end IsLocalSB
end OAI.NumberTheory.Langlands
