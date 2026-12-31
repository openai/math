module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Stairs
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Motion

/-!
# Return policy
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

variable (W)

/-- Gust policy. -/
class Gusts : Prop where
  gust {P : Pulp W} {pol : P.act.Polished} : P.Duty pol → P.Gust pol

variable {W}
variable [Gusts W]

namespace Pulp

variable {P : Pulp W} {pol : P.act.Polished}

lemma Duty.gust (h : P.Duty pol) : P.Gust pol := Gusts.gust h

lemma Stairs.loft {g o a r} (s : P.Stairs pol g o a r)
    (h : P.Duty pol) : P.Loft g o a (P.tariff r) :=
  h.gust.loft s

end Pulp
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
