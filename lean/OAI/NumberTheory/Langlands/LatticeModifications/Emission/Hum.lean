module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Coinage
public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.LatticeModifications.Cart
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Actor portal: admissibility in bare views
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply
variable {K : Ac.{0}} [Tensor K]
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {I J : Type} {S : Theme I} {T : Theme J}

/-- One year hums along. -/
structure Year.Hum {Q : Script} (x : Year K Q) (k : TFun N K) : Prop where
  rank (a) : x.rank (k a) = len N a
  rote : x.lamp.eye.active.Rote (k.seq x.wires)

def Years.Hum (x : Years K S) (k : TFun N K) : Prop :=
  ∀ i, (x i).Hum k

namespace Years.Hum
variable {x : Years K S} {k : TFun N K}

abbrev cart (h : x.Hum k) : Bench.Cart (fun i => (x i).bench) N where
  take i := (k.seq (x i).wires).toAF
  weight i := (h i).rank

end Years.Hum
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
