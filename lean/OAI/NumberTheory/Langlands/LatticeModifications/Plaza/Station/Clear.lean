module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch

/-!
# Clearance of a pulse

Under stationary appointment, this is Moray clearance in one of the
two slots. In the intended application we'll ask for it in the X-slot
at the fan, and in the Y-slot when reading displacements.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable [Reamp.{0}] [Serre.Available.{0}] {I : Type}
variable [VelocityKit.{0}]

namespace Station

variable {U : UFrame I} (H : Station W U)

/-- `true` for X (right); `false` for Y (left). -/
abbrev Clear (D : Daylight S) (r : Wall.Reservoir) (b : Bool) (x : H.Pulse) :=
  H.p.Punch D r H.salon.pantry H.K ((H.θ.site H.t).side b)
    (if b then H.θ.pair.y else H.θ.pair.x) x.v x.o

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
