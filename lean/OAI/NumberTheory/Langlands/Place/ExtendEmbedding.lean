module

public import OAI.NumberTheory.Langlands.Place.Map
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
import OAI.Analysis.Langlands.NormedFieldIsometries

/-! Extending embeddings into algebraically closed fields. -/

public section

namespace OAI.NumberTheory.Langlands.Place

open Analysis.Langlands

variable {K L E : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {v : Place K} {w : Place L} [NormedField E] [IsAlgClosed E]

lemma exists_extend_comp
    (f : K →+* L) (h : w.restrict f = v) (σ : v.Comp →+* E) (hσ : Isometry σ) :
    ∃ τ : w.Comp →+* E, Isometry τ ∧ ∀ x, τ (map f h x) = σ x := by
  let := normedAlgebraOfIsometry _ (isometry_map f h)
  let := normedAlgebraOfIsometry _ hσ
  have := LocalFld.finiteDimensional v.Comp w.Comp
  let t : w.Comp →ₐ[v.Comp] E := IsAlgClosed.lift
  exact ⟨t.toRingHom, isometry_of_isAlgebraic t, t.commutes⟩

lemma exists_extend_embedding [CompleteSpace E]
    (f : K →+* L) (h : w.restrict f = v) (σ : K →+* E)
    (hσ : ∀ x, ‖σ x‖ = v.abv x) :
    ∃ τ : L →+* E, (∀ y, ‖τ y‖ = w.abv y) ∧ ∀ x, τ (f x) = σ x := by
  obtain ⟨t, ht, he⟩ := exists_extend_comp f h _ (v.isometry_extend σ hσ)
  exact ⟨t.comp (algebraMap L _), fun y =>
    (ht.norm_map_of_map_zero (map_zero _) _).trans (w.norm_algebraMap y), by
      simpa using fun x => he (algebraMap K _ x)⟩

end OAI.NumberTheory.Langlands.Place
