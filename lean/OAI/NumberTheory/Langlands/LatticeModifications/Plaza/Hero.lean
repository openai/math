module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Serves

/-!
# Core Pair Exchange, Era Numerical theorem

This contract operates at every local
serving station; `Season` then applies universally.

Keeping this apart from the claim about registration of marker
charges: this way it applies even at stations using a thinner
palette and hence different mechanics of registration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [Reamp.{0}] [Serre.Available.{0}] [DG.Db.Law] [VelocityKit.{0}]

def Hero (W : Palace S) (r : Wall.Reservoir) (D : Daylight S) : Prop :=
  ∀ {I : Type} {U : UFrame I} {H : Station W U} {C : Worth.Patch S}
    {c : Seal.Mode}, H.Serves D r C → c.up → H.Season D r c C.area C.Allows

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
