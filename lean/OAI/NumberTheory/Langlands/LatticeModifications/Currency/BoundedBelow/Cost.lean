module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Objective

/-!
# A lower bound on price mass

One ingredient for detection by a grid: we want its price to dominate a
price in the tube, up to a multiplicative constant.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency
open Emission Supply PIT Pair.Illum
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} [Serre.Available.{0}]
  {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}

def BoundedBelow (O : Objective x U F m) (P : Price O.C) : Prop :=
  ∃ z ∈ O.L.tube, ∃ C : ℝ, ∀ a, (O.venue.P.price z).mass a ≤ C * P.mass a

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
