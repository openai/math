module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Delta

/-! Kernel bridge via assembly and CI -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen

open PIT Cuisine
open scoped Ac

class Hoist : Prop where
  recovered : ∀ {I : Type} {M : Machine I} {U : UFrame I} {p : Lamps M}
    [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
    {r : Recipe U p Z} {x a μ},
    U.CI → Revenue (r.k x a) μ →
      ∀ z, ((collect z (r.k x a)).β z).ker = r.k x a z

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
