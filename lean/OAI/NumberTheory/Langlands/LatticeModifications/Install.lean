module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumDepot
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Reserve
public import OAI.NumberTheory.Langlands.Landing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Back

/-! # Installation laws at a physical pod -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

structure Warehouse.Fit (W : Warehouse S)
    (a : Place.Podium W.bg)
    (r : a.A.S.Routes)
    (k : a.R.door.Knob a.emb W.M0) : Prop where
  rent : a.Rent
  aligned : a.Aligned W.foundry.rank
  back : a.R.Back
  firm : k.Firm
  serves : k.ρ.Serves W.routes r
  seed : a.seed = r.place seedLane
  test : a.test = r.place testLane

namespace Palace

variable (W : Palace S)

class Installed : Prop where
  fit (p e) : W.Fit (W.venue p e) (W.highway p e) (W.knobAll p e)

theorem fit [W.Installed] (p e) :
    W.Fit (W.venue p e) (W.highway p e) (W.knobAll p e) :=
  Installed.fit (W := W) p e

end Palace
end OAI.NumberTheory.Langlands.LatticeModifications
