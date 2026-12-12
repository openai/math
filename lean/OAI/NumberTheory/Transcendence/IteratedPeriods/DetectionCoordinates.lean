module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FieldDifferentials
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-! # Transcendence bounds using coordinates that detect tangent vectors -/

public section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods.FieldDifferentials

open Fields KaehlerDifferential

variable {K A : Type} [Field K] [Algebra K ℂ] [CommRing A] [Algebra K A]
variable {ι κ : Type}

/-- In counting transcendence degree, can use any parameters detecting
all tangents at the point instead of all affine coordinates. -/
lemma trdeg_adjoin_le_of_detects_tangents (halg : ∀ k, algebraMap K ℂ k ∈ qbar)
    (x : AffineComplexPoint K A) (a : ι → A) (b : κ → A)
    (detect : ∀ v : PointTangent x, (∀ j, v (b j) = 0) → ∀ t, v t = 0)
    (extra : Set ℂ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (x ∘ a) ∪ extra)) ≤
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (x ∘ b) ∪ extra)) := by
  -- dual annihilator test as in Fields.Kaehler
  erw [← rank_dSpan, ← rank_dSpan]
  refine Submodule.rank_mono (dSpan_le.mpr ?_)
  rintro _ (⟨i, rfl⟩|h)
  · refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun f hf => ?_
    exact detect (fieldDerivationTangent halg x (f.compDer (D ℚ ℂ)))
      (fun j => (Submodule.mem_dualAnnihilator _).mp hf _ (D_mem_dSpan (.inl ⟨j, rfl⟩))) (a i)
  · exact D_mem_dSpan (.inr h)

lemma ComparisonTheorem.transcendence_parameters {G : ComparisonGenerators} (s : ComparisonTheorem G)
    [Fintype ι] {n : Type} [DecidableEq n] [Fintype n] {X : HodgeSystem n}
    (halg : ∀ k, algebraMap K ℂ k ∈ qbar)
    (x : AffineComplexPoint K A) (a : ι → A) {c} (h : ComparisonGerm G X (x ∘ a) c)
    (b : κ → A) (detect : ∀ v : PointTangent x, (∀ j, v (b j) = 0) → ∀ t, v t = 0) :
    (mumfordTateDimension X : Cardinal) ≤ Algebra.trdeg ℚ (periodField X (x ∘ b)) :=
  (s.periods _ _ _ h).2.transcendence.trans (trdeg_adjoin_le_of_detects_tangents halg x a b detect _)

end OAI.NumberTheory.Transcendence.IteratedPeriods.FieldDifferentials
