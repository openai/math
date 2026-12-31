module

public import OAI.NumberTheory.Langlands.LatticeModifications.Down
public import OAI.Algebra.Langlands.DescEquivSL

/-!
# Alternative models for the step quotient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Algebra.Langlands

variable {R B : Type} [CommRing R] [CommRing B]
variable {V : Type} [AddCommGroup V] [Module R V]
variable {z : R} {π : R →+* B} {n r : ℕ} {L M : Submodule R V}

variable {Q : Type} [AddCommGroup Q] [Module B Q]

/-- Compare the step quotient with any presentation as quotient module. -/
def stepQuotEquiv (H : Leg z π) (f : L →ₛₗ[π] Q)
    (hf : Function.Surjective f) (hk : ∀ x, f x = 0 ↔ (x : V) ∈ M) :
    StepQuot π L M ≃ₗ[B] Q :=
  descEquivSL H.surjective (surjective_stepQuot H) hf (by
    have hs : ∀ ⦃x : V⦄, x ∈ L → z • x ∈ M :=
      fun x hx ↦ (hk (z • (⟨x, hx⟩ : L))).mp (by rw [map_smulₛₗ, H.zero, zero_smul])
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, stepQuot_eq_zero H hs, hk])

@[simp]
lemma stepQuotEquiv_apply (H : Leg z π) (f : L →ₛₗ[π] Q)
    (hf : Function.Surjective f) (hk : ∀ x, f x = 0 ↔ (x : V) ∈ M) (x : L) :
    stepQuotEquiv H f hf hk (stepQuot π L M x) = f x := by
  simp [stepQuotEquiv]

lemma IsModification.of_surjective (H : Leg z π) (hle : M ≤ L) (f : L →ₛₗ[π] Q)
    (hf : Function.Surjective f) (hk : ∀ x, f x = 0 ↔ (x : V) ∈ M) (hq : HasRank B Q r) :
    IsModification z π r L M where
  le := hle
  smul_mem x hx := (hk (z • (⟨x, hx⟩ : L))).mp (by rw [map_smulₛₗ, H.zero, zero_smul])
  hasRank := hq.equiv (stepQuotEquiv H f hf hk).symm

end OAI.NumberTheory.Langlands.LatticeModifications
