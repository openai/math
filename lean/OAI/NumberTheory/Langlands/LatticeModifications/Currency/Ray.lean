module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubScalar

/-!
# Gallery continuation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac

universe u v

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] {x : Hall.{u} S} {y : Hall.{v} S}
  {M : Type} [GeneralizedBooleanAlgebra M]

/-- Testing on this subset of X atoms suffices for the plotted gallery relation
against every Y-active offer. -/
def Continues (d : Deal y x M) (s : Set x.ix) : Prop :=
  ∀ (ψ : y.cat → ℝ), IsCharge ψ → ∀ (Ω : M) (f : (x.cat → ℝ) →ₗ[ℝ] ℝ),
    (∀ j ∈ s, ∀ t : d.OfferAt j, d.Offered Ω t →
      f (x.atom j).euler = ψ (y.cat.unpack t.tgt)) →
    ∀ j, ∀ t : d.OfferAt j, d.Offered Ω t →
      f (x.atom j).euler = ψ (y.cat.unpack t.tgt)

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
