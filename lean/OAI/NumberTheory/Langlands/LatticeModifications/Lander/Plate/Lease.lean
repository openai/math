module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.LanderPlate
public import OAI.NumberTheory.Langlands.LatticeModifications.WageCore
public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Actor eligibility companion for salary days

The lease covers all wider, paid lamps of the plate when lit.
Compare `Year.Hum` for bare lamps; wires unchanged.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate

open Supply
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

def Lease (P : Plate l E s) (k : TFun N K) : Prop :=
  ∀ d e, (P.win.pay d e).lamp.Lit →
    (P.win.pay d e).lamp.eye.active.Rote (k.seq (P.film.year d).wires)

end OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate
