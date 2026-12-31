module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Basic

/-!
# The part of a stationary appointment independent of terrain

This is a low syntax helper. It lets us state results on a `Pulp` whose
terrain's quake shapes are definitionally constant (or otherwise specified).
For example, given `P : Stay W`, `a` and
`t : Terrain P.l (fun _ => a)`, use `P.pulp t`.

Intended for the Plaza solver (exchange at a fixed pair of slots; Part VII,
§101). At the appointment the two slots will have the same quake shape.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

/-- All but terrain. -/
structure Stay (W : Palace S) extends Donor W where
  seat : Seat W
  turn : seat.sys.Emb toDonor.out.sys
  face : Face
  ask : seat.script.Request
  sched : Schedule S.clock
  offset : S.Leg → ℝ

def Pulp.stay (P : Pulp W) : Stay W := { P with }

namespace Stay

variable (P : Stay W)

/-- Complete to a stationary appointment. -/
def pulp {y : ℕ → S.QuakeShape} (t : Terrain P.l y) : Pulp W :=
  { P with y, t }

/-- As on any completed `P.pulp t`. -/
abbrev vol := S.clock.vol P.offset

end Stay
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
