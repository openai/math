module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Statement

/-!
# EP transport: alternative formulation

Direct quantification over parameter algebras over a number field,
left and right ranks, and allowing mixtures of letters taken from
smaller fields of definition. Same proof.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport

open Drive Matrix

variable {F : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]
variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- A letter over K can be used when working over F ≥ K:
use only passage choices respecting F. -/
def Pair.baseChange {K : IntermediateField ℚ ℂ} (X : Pair K p ι) (h : K ≤ F) :
    Pair F p ι where
  left := X.left.baseChange h
  right := X.right.baseChange h
  tr := X.tr
  tt := X.tt

lemma Pair.baseChange_pass {K : IntermediateField ℚ ℂ} (X : Pair K p ι) (h : K ≤ F)
    (ℓ : Nat.Primes) (δ σ : GK F) :
    (X.baseChange h).pass ℓ δ σ =
      X.pass ℓ (Subgroup.inclusion (GK_antitone h) δ) (Subgroup.inclusion (GK_antitone h) σ) :=
  rfl

def MixedPair (X : Pair F p ι) (ρ : qbar →+* ℂ_[p]) : Prop :=
  IsExpression (fun Y =>
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (Z : Pair K p _)
      (h : K ≤ F), (Z.Looped ρ ∨ Z.Peaked ρ) ∧ Y = Z.baseChange h) X

/-- Right columns (as functions on the complex parameters), linearly extended over ℚ. -/
def Pair.family (X : Pair F p ι) (α : ι → F)
    {B : Type} [CommRing B] [Algebra F B] (τ : GL ι B) :
    (ι → ℚ) →ₗ[ℚ] ((B →ₐ[F] ℂ) → ℂ) :=
  LinearMap.pi fun w =>
    row X.right ((F.val ∘ α) ᵥ* ((GeneralLinearGroup.map w.toRingHom τ)⁻¹).val)

/-- Transport for parameters over F. -/
def FamilyTransport : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F]
    (p : ℕ) [Fact p.Prime] (ρ : qbar →+* ℂ_[p])
    (ι : Type) [DecidableEq ι] [Fintype ι] (X : Pair F p ι) (_ : MixedPair X ρ)
    (α : ι → F)
    (B : Type) [CommRing B] [Algebra F B] [Algebra.FiniteType F B]
    (z : B →+* ℂ_[p]) (_ : z.comp (algebraMap F B) = ρ.comp (inclQbar F).toRingHom)
    (τ : GL ι B) (_ : GeneralLinearGroup.map z τ = X.tr),
    let a := row X.left (F.val ∘ α)
    let a' := X.family α τ
    (∀ C : Submodule ℚ (ι → ℚ), Set.InjOn a C → X.CanMove C (LinearMap.ker a')) ∧
      Module.finrank ℚ (LinearMap.range a) ≤
        Module.finrank ℚ
          (Submodule.span ℚ (Set.range fun v : ι → ℤ => a' fun i => v i))

end OAI.NumberTheory.Transcendence.Exponential.Transport
