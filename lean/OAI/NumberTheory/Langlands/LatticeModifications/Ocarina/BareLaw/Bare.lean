module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Cart.Eligible
public import OAI.NumberTheory.Langlands.LatticeModifications.RegaliaBooth
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age

/-!
# Actor patronage on bare years
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

open Emission Supply DG

class BareLaw (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] : Prop where
  patron
      [Serre.Available.{0}]
      {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} [U.CI] {F : Face} {m : T.Records}
      {k : Bench.Cart x.scenery.bench N}
      (s : k.Sings fun i => (x i).lamp)
      {b j d} (h : x.Age U b j d F m)
      (c : Seal.Mode) :
      ∃ e, (x.stage U).Patron k F m c e

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
