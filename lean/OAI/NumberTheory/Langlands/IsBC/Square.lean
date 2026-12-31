module

public import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic

/-!
# A semilinear map over a commuting square
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.IsBC

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {M N P Q : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
  [Module R M] [Module S N] [Module T P] [Module U Q]
variable {σ : R →+* S} {τ : R →+* T} {σ' : T →+* U} {τ' : S →+* U}
variable {f : M →ₛₗ[σ] N} {g : M →ₛₗ[τ] P} {f' : P →ₛₗ[σ'] Q} {g' : N →ₛₗ[τ'] Q}

lemma exists_liftSquare (hf : IsBC f) (τ' : S →+* U) (g : M →ₛₗ[τ] P) (f' : P →ₛₗ[σ'] Q)
    (e : τ'.comp σ = σ'.comp τ) :
    ∃ g' : N →ₛₗ[τ'] Q, ∀ m, g' (f m) = f' (g m) := by
  have : RingHomCompTriple σ τ' (σ'.comp τ) := ⟨e⟩
  have : RingHomCompTriple τ σ' (σ'.comp τ) := ⟨rfl⟩
  exact hf.exists_liftₛₗ τ' (f'.comp g)

/-- Map induced by a commuting square. -/
def liftSquare (hf : IsBC f) (τ' : S →+* U) (g : M →ₛₗ[τ] P) (f' : P →ₛₗ[σ'] Q)
    (e : τ'.comp σ = σ'.comp τ) : N →ₛₗ[τ'] Q :=
  (hf.exists_liftSquare τ' g f' e).choose

@[simp]
lemma liftSquare_apply (hf : IsBC f) (τ' : S →+* U) (g : M →ₛₗ[τ] P) (f' : P →ₛₗ[σ'] Q)
    (e : τ'.comp σ = σ'.comp τ) (m : M) :
    hf.liftSquare τ' g f' e (f m) = f' (g m) :=
  (hf.exists_liftSquare τ' g f' e).choose_spec m

lemma square (hf : IsBC f) (hg : IsBC g) (hf' : IsBC f')
    (e : τ'.comp σ = σ'.comp τ) (comm : ∀ m, g' (f m) = f' (g m)) : IsBC g' := by
  have : RingHomCompTriple σ τ' (σ'.comp τ) := ⟨e⟩
  have : RingHomCompTriple τ σ' (σ'.comp τ) := ⟨rfl⟩
  apply hf.of_comp
  rw [show g'.comp f = f'.comp g from LinearMap.ext comm]
  exact hf'.comp hg

end OAI.NumberTheory.Langlands.IsBC
