module

public import OAI.NumberTheory.Langlands.PLBasic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Lipschitz bound for PL functions -/

public section

namespace OAI.NumberTheory.Langlands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ}

theorem IsAffSup.exists_lipschitz (hf : IsAffSup f) : ∃ K, LipschitzWith K f :=
  hf.induction (P := fun g => ∃ K, LipschitzWith K g)
    (fun a => a.lipschitzWith_of_finiteDimensional)
    (fun _ _ ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.max h'⟩)

theorem IsAffSup.continuous (hf : IsAffSup f) : Continuous f :=
  let ⟨_, h⟩ := hf.exists_lipschitz
  h.continuous

theorem IsPL.exists_lipschitz (hf : IsPL f) : ∃ K, LipschitzWith K f := by
  obtain ⟨g, h, hg, hh, rfl⟩ := hf
  obtain ⟨_, Kg⟩ := hg.exists_lipschitz
  obtain ⟨_, Kh⟩ := hh.exists_lipschitz
  exact ⟨_, Kg.sub Kh⟩

theorem IsPL.continuous (hf : IsPL f) : Continuous f :=
  let ⟨_, h⟩ := hf.exists_lipschitz
  h.continuous

end OAI.NumberTheory.Langlands
