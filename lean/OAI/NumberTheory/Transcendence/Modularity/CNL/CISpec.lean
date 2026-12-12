module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.Normalization
public import Mathlib.RingTheory.Derivation.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Function IsLocalRing

def DifferentialBound (A : Type) [CommRing A] (d : ℕ) : Prop :=
  ∀ (p : Ideal A) [p.IsPrime],
    ringKrullDim (A ⧸ p) + 2 ≤ d ∨
      Module.rank (FractionRing (A ⧸ p))
        (Derivation ℤ A (FractionRing (A ⧸ p))) ≤ d

class CICriterion : Prop where
  apply {O σ τ : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    [Finite σ] [Finite τ]
    (R : CNL O) (d h : ℕ)
    (f : MvPowerSeries σ O →ₐ[O] R) (hf : Surjective f)
    (hk : (RingHom.ker f).spanFinrank ≤ h)
    (y : τ → R) (hy : ∀ i, y i ∈ maximalIdeal R)
    (hn : Nat.card σ = d + h + Nat.card τ)
    (hd : DifferentialBound (R ⧸ (fiberIdeal O R ⊔ Ideal.span (Set.range y))) d) :
    R.AbsDomain ∧ ringKrullDim R = d + Nat.card τ + 1

end OAI.NumberTheory.Transcendence.Modularity.CNL
