module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Defs

/-!
# MZV field and Hoffman statements over a larger field
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Hoffman

/-- Field k(MZV). -/
def mzvField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {z | ∃ s, Admissible s ∧ (mzv s : ℂ) = z}

lemma mzvField_le_iff {F : IntermediateField qbar ℂ} :
    mzvField ≤ F ↔ ∀ s, Admissible s → (mzv s : ℂ) ∈ F := by
  simp [mzvField, IntermediateField.adjoin_le_iff, Set.subset_def]

lemma mzv_mem_field {s} (h : Admissible s) : (mzv s : ℂ) ∈ mzvField :=
  mzvField_le_iff.mp le_rfl s h

lemma mzvField_le_iff_algebra {F : IntermediateField qbar ℂ} :
    mzvField ≤ F ↔ mzvAlgebra qbar ≤ F.toSubalgebra := by
  rw [mzvField, IntermediateField.adjoin_le_iff, mzvAlgebra, Algebra.adjoin_le_iff]
  rfl

/-- `thm:headline`, `thm:mzv-generators`: parts over F when F = F₁. -/
structure MZVOver (F : IntermediateField qbar ℂ) : Prop where
  odd : AlgebraicIndependent F (fun n : ℕ => riemannZeta (2 * n + 3))
  weight (w : ℕ) :
    LinearIndependent F (fun x : {v // Hoffman.weight v = w} => hoffman x.1)
  independent : AlgebraicIndependent F genS
  intersection : mzvField ⊓ F = IntermediateField.adjoin qbar {(Real.pi : ℂ) ^ 2}

end OAI.NumberTheory.Transcendence.MixedTate
