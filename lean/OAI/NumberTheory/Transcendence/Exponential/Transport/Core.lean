module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Drive

/-!
# Core of the transport argument

An interface for deducing transversality from paired drives. Two inputs about
numerical relations among periods:

* On the left: separation for rational columns with bounded integer coordinates.
* On the right: approximability of the transported p-adic row by algebraic rows
  with a prescribed rational kernel (for a whole block of embeddings).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport
open Filter

variable {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]
variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Fixed-row separation property. -/
def Sep (f : (ι → ℚ) →ₗ[ℚ] ℂ) : Prop :=
  ∃ e : ℕ, ∀ᶠ H : ℕ in atTop, ∀ v : ι → ℤ, (∀ i, (v i).natAbs ≤ H) →
    f (ivec ℚ v) ≠ 0 → ((H : ℝ) ^ e)⁻¹ ≤ ‖f (ivec ℚ v)‖

/-- Approximate the target row by right rows of bounded height, controlling
kernels. Includes the field enlargement `F` for specializing `α`. -/
def ApproxRows (X : Pair K p ι) (ρ : qbar →+* ℂ_[p])
    (α : ι → qbar) (W : Submodule ℚ (ι → ℚ)) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (_ : K ≤ F)
    (_ : ∀ δ : GK F, (δ : GQ) ∘ α = α)
    (h : ℝ),
    ∀ ε : ℝ, 0 < ε →
      ∃ β : ι → qbar,
        Arith.affineHeight β ≤ h ∧ ‖ρ ∘ β - X.rowP ρ α‖ < ε ∧
        ∀ σ : GK F, LinearMap.ker (row X.right (rightEmb σ ∘ β)) = W

/-- Core implication. -/
def Transfer : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (p : ℕ) [Fact p.Prime] (ρ : qbar →+* ℂ_[p])
    (ι : Type) [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (X : Pair K p ι), X.Ready ρ →
    ∀ (α : ι → qbar), Sep (row X.left (qbar.val ∘ α)) →
      ∀ C W : Submodule ℚ (ι → ℚ),
        Set.InjOn (row X.left (qbar.val ∘ α)) C →
        ApproxRows X ρ α W →
        X.CanMove C W

end OAI.NumberTheory.Transcendence.Exponential.Transport
