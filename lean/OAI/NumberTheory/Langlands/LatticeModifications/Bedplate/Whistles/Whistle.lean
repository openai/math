module

public import OAI.NumberTheory.Langlands.LatticeModifications.WidenBasic
public import OAI.NumberTheory.Langlands.Price.Factor
public import OAI.NumberTheory.Langlands.DG.Graph.Ride

/-!
# Actors riding the seed syntax with a prescribed price factor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bedplate

open DG

structure Whistles {ι : Type} {L : Lab ι} {G : Graph} (T : Bedplate L G)
    {A : Ac.{0}} [Tensor A] (w : A → ℝ) (k : G.Carriage A)
    (e : Performance T.C A) : Prop where
  factor (a) {z} : z ∈ L.tube →
    (T.price z).Factor (T.price z) (fun x => e.action x a) (w a)
  rides : k.Rides T.gen.trace e.action

end OAI.NumberTheory.Langlands.LatticeModifications.Bedplate
