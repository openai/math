module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.SplitMeans
public import OAI.NumberTheory.Transcendence.Schanuel.Places.GaloisClasses

/-!
# Tensor spanning with bounds at p-adic places

A tensor power of a nonzero vector lies in the span of a subexponential
number of vectors with bounded archimedean norm and controlled local
representations. Powers of p clear their denominators.

The statement adapts the tensor estimates in `Schanuel.Places.TensorPowers`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Tensor OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places

variable {p : ℕ} [Fact p.Prime]

def CompatibleEmbeddings (t : Coupling.Tags) (σ τ : ProductFormula.PadicAlgEquiv p) : Prop :=
  (σ ∘ t.read) ⬝ᵥ (τ ∘ t.emit) ≠ 0

structure HasBoundedTensorExpansion {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (t : Coupling.Tags) (x : X → ℂ) (f : ProductFormula.PadicAlgEquiv p → ℝ)
    (b ε : ℝ) (y : (I → X) → ℂ) : Prop where
  integral : ∃ n : ℕ, ∀ w, IsIntegral ℤ ((p : ℂ) ^ n * y w)
  arch (σ : Arch) : eu (σ ∘ y) ≤ Real.exp (Fintype.card I * ε)
  rep (σ : ProductFormula.PadicAlgEquiv p) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K),
      Fintype.card K ≤ Real.exp (Fintype.card I * ε) ∧
      ∃ (τ : K → I → ProductFormula.PadicAlgEquiv p) (c : K → ℂ_[p]),
        (∀ k, c k ≠ 0 →
          (∀ i, CompatibleEmbeddings t σ (τ k i)) ∧ ‖c k‖ ≤ Real.exp (∑ i, (b - f (τ k i)))) ∧
        σ ∘ y = ∑ k, c k • tpi (fun i => τ k i ∘ x)

def TensorSpanning : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X] [Nonempty X]
    (μ : ProductFormula.Law p) (t : Coupling.Tags) (x : X → ℂ) (f : ProductFormula.PadicAlgEquiv p → ℝ) (b ε : ℝ),
    x ≠ 0 → 0 < ε → ProductFormula.PadicLogBounded f →
    (∀ σ τ : ProductFormula.PadicAlgEquiv p, (∀ z, ‖σ z‖ = ‖τ z‖) → f σ = f τ) →
    (∀ σ, (ProductFormula.padicPlace σ).lmax x ≤ f σ) →
    μ.paid f + (μ.arch (fun σ => Real.log (eu (σ ∘ x))) +
      μ.unpaid (fun v => (ProductFormula.awayPlace v).lmax x)) < b →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (_ : DecidableEq I)
      (J : Type) (_ : Fintype J) (_ : Nonempty J),
      Fintype.card J ≤ Real.exp (Fintype.card I * ε) ∧
      ∃ (y : J → (I → X) → ℂ) (c : J → ℂ),
        (∀ j, HasBoundedTensorExpansion t x f b ε (y j)) ∧
        tpi (fun _ : I => x) = ∑ j, c j • y j

end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison
